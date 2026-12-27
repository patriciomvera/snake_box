import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34180 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 70927023841345) (lf 9445723835731228196878) (lf 90117)) (node (lf 8412526040113556504708) (lf 1026927928028200990) (lf 130856782774366) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 8412490003615593103390) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589652128) (lf 12013928496) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 783713206178758790) (lf 3424553) (lf 6051252716781923729434) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 1026919680415924276) (lf 990900775847329862) (lf 8707709976289488437388)) (node (lf 745551) (lf 7084360466799689891884) (lf 745551) (lf 745551)) (node (lf 136904835915977) (lf 5903624713299868942348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1253401) (lf 3424599) (lf 9445471644047699640352) (lf 1253401)) (node (lf 466983) (lf 1144031966183538774) (lf 466983) (lf 466983)) (node (lf 121510330785941) (lf 8265105217603160948794) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753462165680) (lf 130851279847436) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 88521357582479) (lf 3383707) (lf 90165859713060) (lf 88521357582479)) (node (lf 68723839311925) (lf 837764092583575580) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715324264476) (lf 1112467182681440268) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8523849851) (lf 84671925010446) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597579) (lf 17249067201) (lf 8117288049742616723476) (lf 1597579)) (node (lf 1384489) (lf 1008913530189774888) (lf 8560181059691454447664) (lf 1384489)) (node (lf 55531042054213) (lf 8412724190796216795166) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 990890336124108848) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 401421) (lf 3359031) (lf 103364428267546) (lf 401421)) (node (lf 1071961176664227982) (lf 1116994971498381370) (lf 129749620555856) (lf 1071961176664227982)) (node (lf 1794187) (lf 8412616112101741101100) (lf 1794187) (lf 1794187)) (node (lf 16040943843) (lf 6051225687487578062860) (lf 16040943843) (lf 16040943843))) (node (node (lf 50029859676187) (lf 3375457) (lf 8560081971703559094304) (lf 50029859676187)) (node (lf 1564823) (lf 1144039662764933220) (lf 1564823) (lf 1564823)) (node (lf 1108007568553951430) (lf 8412616123096857378880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 76971183210508) (lf 2056371) (lf 2056371))) (node (node (lf 18144022470681) (lf 954870333587488792) (lf 120958090969136) (lf 18144022470681)) (node (lf 106115557138605) (lf 900818886352863260) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 1112497969007476748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 90169483231246) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 129752305074196) (lf 11074117765)) (node (lf 1044936279962468516) (lf 954870334929666092) (lf 8781695110963702595632) (lf 1044936279962468516)) (node (lf 7896134315035445444742) (lf 8264979106917989695528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616135) (lf 135804450734148) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 8560136011600552755226) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 954873085252239432) (lf 1153042459476590680) (lf 11879702697)) (node (lf 129757137707148) (lf 9150611975841031946284) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590573) (lf 6936696424625011425292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129237069837) (lf 3195245) (lf 1062937480238071840) (lf 51129237069837)) (node (lf 12953526453) (lf 9371846792941266337816) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769429) (lf 9150611991234194735176) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980582645) (lf 1044912086343876620) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454623) (lf 102263909990428) (lf 655428) (lf 123708011454623)) (node (lf 8523341883) (lf 1008922871206674460) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051161) (lf 98415820701710) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224719085) (lf 130851414065166) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 106507) (lf 3424537) (lf 891794095449096212) (lf 106507)) (node (lf 90673421238059478307602444) (lf 900827139535339566) (lf 120952453726276) (lf 90673421238059478307602444)) (node (lf 5436416069) (lf 8486511172588747358248) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 1071986465699643500) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230218758660702340) (lf 3342663) (lf 999883785980543002) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 1008922877850550356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632502292552) (lf 7379535397975390371892) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203773452463) (lf 738667310071709708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 3408249) (lf 129753378816036) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1116979577059786780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 9298276022413756923988) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8707863078881247084556) (lf 2023655) (lf 2023655))) (node (node (lf 88255274414894044026257412) (lf 138547794247708) (lf 15570108496) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 1144039658134208540) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010280529) (lf 1112485875721568288) (lf 70925010280529) (lf 70925010280529)) (node (lf 2089087) (lf 990869989521653774) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 70926889590881) (lf 6493947549655459119124) (lf 548883)) (node (lf 6912548903) (lf 1144001176099864606) (lf 846773491532791856) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 7822257243650597011486) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772475619) (lf 1466448) (lf 15772475619) (lf 15772475619))) (node (node (lf 7600842271574514024582) (lf 3457325) (lf 720660608143589402) (lf 7600842271574514024582)) (node (lf 11142112670088899641358) (lf 1135014320561684532) (lf 1071965570347958342) (lf 11142112670088899641358)) (node (lf 1695949) (lf 7822257251347178405932) (lf 1695949) (lf 1695949)) (node (lf 15638241449) (lf 6936642381429482881036) (lf 15638241449) (lf 15638241449))) (node (node (lf 5972959257) (lf 3277145) (lf 108862389141536) (lf 5972959257)) (node (lf 516119) (lf 1117015862219309152) (lf 516119) (lf 516119)) (node (lf 1098999269653364884) (lf 8486511182484352008250) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007699) (lf 792710505600253964) (lf 1007699) (lf 1007699))) (node (node (lf 87421577519247) (lf 3539327) (lf 1071946878650286116) (lf 87421577519247)) (node (lf 33538661785629) (lf 1026915279751708700) (lf 33538661785629) (lf 33538661785629)) (node (lf 1008927827197329612) (lf 1112477078286237708) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8523833403) (lf 693632413309550606) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 141304224751809) (lf 738671707312914452) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1116985075893731368) (lf 990888681219424304) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 9372062969021915398174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681061) (lf 103366106054716) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5436219405) (lf 3506487) (lf 122056126218266) (lf 5436219405)) (node (lf 3288719405) (lf 1144016569262653498) (lf 1044956066809086032) (lf 3288719405)) (node (lf 6241787981) (lf 9371846803936382615596) (lf 6241787981) (lf 6241787981)) (node (lf 68726792429613) (lf 693631312992616460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981871590588432522) (lf 3375461) (lf 8707709967489032486944) (lf 981871590588432522)) (node (lf 2023575) (lf 1135043458626453624) (lf 2023575) (lf 2023575)) (node (lf 9076798001593970114710) (lf 9150539933640156676168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 1062926485121695756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528793625) (lf 1026927927625547800) (lf 130853695766576) (lf 53328528793625)) (node (lf 864795044787683500) (lf 1026922976333217820) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025162911) (lf 1112510063635562508) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419804) (lf 738668409583337486) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 581639) (lf 3260685) (lf 792714903646765076) (lf 581639)) (node (lf 33538393350181) (lf 1026915282369413164) (lf 1044938474622844988) (lf 33538393350181)) (node (lf 44535120453701) (lf 9297996775047603634216) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 135805658841156) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801155093) (lf 3547567) (lf 990876586591420442) (lf 46732801155093)) (node (lf 12953460909) (lf 1026930679290298440) (lf 1062977062656868440) (lf 12953460909)) (node (lf 6375989319) (lf 9298276000423524368428) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 720652912099065868) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521685) (lf 3342701) (lf 1062937480238137376) (lf 51129505521685)) (node (lf 12953526441) (lf 8265105198911463276568) (lf 12953526441) (lf 12953526441)) (node (lf 66526426865689) (lf 9298194951023394340936) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549861) (lf 990868890010189836) (lf 16980549861) (lf 16980549861))) (node (node (lf 123158188531870) (lf 109964249595932) (lf 15570108484) (lf 123158188531870)) (node (lf 12953575611) (lf 1144030862041055260) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018385) (lf 806234503185203220) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304224653501) (lf 792711605648752654) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1171595) (lf 3244315) (lf 999880487445594132) (lf 1171595)) (node (lf 103915728511117) (lf 1026916381881040942) (lf 130849266335812) (lf 103915728511117)) (node (lf 5973352521) (lf 9150611973642008690728) (lf 5973352521) (lf 5973352521)) (node (lf 57731273269289) (lf 5903597691702104670220) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2080579607) (lf 3260747) (lf 8781641055673546145818) (lf 2080579607)) (node (lf 103916265447573) (lf 1117009265149542484) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 9371846808334429126708) (lf 14698602707) (lf 14698602707)) (node (lf 16040960177) (lf 8560027917512914272268) (lf 16040960177) (lf 16040960177))) (node (node (lf 52229017165839) (lf 3506553) (lf 7305703376888051138596) (lf 52229017165839)) (node (lf 35738222026805) (lf 783718697226534940) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 9150612004428334268512) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943320) (lf 8781695091172493295628) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 125906229436579) (lf 878294296917508126) (lf 14764703832) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 1135043453861691420) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 135800424169504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138711704186634616894) (lf 891790796914212878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335429) (lf 14167680482238421467200) (lf 693635711844433940) (lf 1335429)) (node (lf 11342766215) (lf 878300894658461736) (lf 96762929381424) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 9297996769550045495326) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162520133) (lf 16577790056) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5435940877) (lf 3506479) (lf 8707583863400931000346) (lf 5435940877)) (node (lf 131403519221903) (lf 954865384912748602) (lf 1071965570348023878) (lf 131403519221903)) (node (lf 1679499) (lf 9297996777246626889772) (lf 1679499) (lf 1679499)) (node (lf 15638012073) (lf 666609716570521612) (lf 15638012073) (lf 15638012073))) (node (node (lf 828750302635278484) (lf 3277149) (lf 122056528871456) (lf 828750302635278484)) (node (lf 1564857) (lf 1144037463741677664) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 8486529196882861523002) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 8707655913298387664908) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592719) (lf 878288798956634136) (lf 8707854084876131860516) (lf 122608365592719)) (node (lf 95509714830349899919622172) (lf 1144008871808172060) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135030266232471756) (lf 16577036300) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980598971) (lf 9445426598155821203470) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 303109) (lf 17249018081) (lf 8781388850795878055956) (lf 303109)) (node (lf 128104984289447) (lf 878297596391964716) (lf 1071953475720052784) (lf 128104984289447)) (node (lf 56630687899719) (lf 8412490009113151242280) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081079461) (lf 1071960077420576828) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5436219425) (lf 3440955) (lf 7305703371390492999706) (lf 5436219425)) (node (lf 35737416605737) (lf 963877535526600768) (lf 1062971565098647632) (lf 35737416605737)) (node (lf 7315497029) (lf 9298113870836938735660) (lf 7315497029) (lf 7315497029)) (node (lf 13429788191944845393964) (lf 8117261023746805940236) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 18143888236565) (lf 3539301) (lf 999887084515262496) (lf 18143888236565)) (node (lf 3825639465) (lf 7379454317788934766616) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603545) (lf 8486466154184659615816) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131093) (lf 8191246158425383026700) (lf 8121131093) (lf 8121131093))) (node (node (lf 4362346525) (lf 1144021517937393688) (lf 12617187388) (lf 4362346525)) (node (lf 1135012671898681516) (lf 1144016568389681180) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 140202699579551) (lf 1112518859728715788) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852565098911132447113276) (lf 103363622961166) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 8781442893991406600212) (lf 13355901063)) (node (lf 59927477755949) (lf 1116999921515298860) (lf 8707854098070271393852) (lf 59927477755949)) (node (lf 48933703852103) (lf 8265042157312772997160) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 129754385449040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 3260741) (lf 84668301574170) (lf 83418980840616371454885892)) (node (lf 483379) (lf 1135017066589290568) (lf 9445732885811436437596) (lf 483379)) (node (lf 7449731087) (lf 9150422825756193669166) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 8707583855704349605900) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537050976269) (lf 3285391) (lf 9445795903220870905888) (lf 33537050976269)) (node (lf 16711622825) (lf 774706000279355420) (lf 16711622825) (lf 16711622825)) (node (lf 66526426767385) (lf 9372081006510169096264) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443547829) (lf 1071933684510818316) (lf 16443547829) (lf 16443547829))) (node (node (lf 15235063971) (lf 123154631229468) (lf 13288210502) (lf 15235063971)) (node (lf 12819325103) (lf 1026943867054456860) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 135799618699284) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664395965) (lf 8707655914397899292686) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 81000834017453136196747268) (lf 3522845) (lf 1153002877057892372) (lf 81000834017453136196747268)) (node (lf 130304812884133) (lf 1135014320159031342) (lf 140746079010884) (lf 130304812884133)) (node (lf 1646790) (lf 9298194933431208296488) (lf 1646790) (lf 1646790)) (node (lf 66527500509225) (lf 6936615359831718608908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671562903) (lf 3211601) (lf 90170691190816) (lf 10671562903)) (node (lf 134702859460757) (lf 1144030866671910996) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133264076869) (lf 9298059835337991585850) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248919785) (lf 9395798028) (lf 17248919785) (lf 17248919785))) (node (node (lf 86440483642843358226989070) (lf 3375485) (lf 8191147092427720228900) (lf 86440483642843358226989070)) (node (lf 33539064504365) (lf 954855485616750620) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767837) (lf 9298276029010826690656) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445145505848) (lf 5903624714399380570126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125906229469349) (lf 837756401438113822) (lf 15972810840) (lf 125906229469349)) (node (lf 106115691421873) (lf 7822176178857304195102) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490653) (lf 846775147242684452) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 1044913185855504398) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335431) (lf 141304359002305) (lf 6051252713483388846100) (lf 1335431)) (node (lf 11745419399) (lf 954855489308098600) (lf 1071953475719954480) (lf 11745419399)) (node (lf 581699) (lf 8265096195010743402526) (lf 581699) (lf 581699)) (node (lf 59930162274341) (lf 98418102403120) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3288604687) (lf 3424565) (lf 738675006653104154) (lf 3288604687)) (node (lf 1071961176731410598) (lf 1008913531397734458) (lf 8781713137456840015942) (lf 1071961176731410598)) (node (lf 1695883) (lf 9371810775139363586092) (lf 1695883) (lf 1695883)) (node (lf 7449976939) (lf 8707529812508821061644) (lf 7449976939) (lf 7449976939))) (node (node (lf 101165808427158) (lf 3211615) (lf 140748226822176) (lf 101165808427158)) (node (lf 1564851) (lf 1117018065000661092) (lf 1564851) (lf 1564851)) (node (lf 103367511405016791359471638) (lf 9298194943326812946490) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056439) (lf 8117414146134136815628) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843104910) (lf 878300893584719896) (lf 11811717168) (lf 8191210140627843104910)) (node (lf 139101174472891) (lf 1026916379263352860) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 1112492471449255948) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 720654011073822734) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 9932767252) (lf 2483200005)) (node (lf 128105521225897) (lf 878304193461829676) (lf 8191345257408394657840) (lf 128105521225897)) (node (lf 113812943986823) (lf 8412499016312405999656) (lf 113812943986823) (lf 113812943986823)) (node (lf 1099005867797004452) (lf 12013142084) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10403094675) (lf 3326269) (lf 8191147086930162090010) (lf 10403094675)) (node (lf 11215908654132681343016) (lf 1035935129564659776) (lf 1153051255569743952) (lf 11215908654132681343016)) (node (lf 7315496973) (lf 9150593961442522431532) (lf 7315496973) (lf 7315496973)) (node (lf 16980484325) (lf 8781343810401557757964) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944730714125) (lf 3457383) (lf 87966836457504) (lf 15944730714125)) (node (lf 4362543129) (lf 7896107267041817853976) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882121) (lf 9150593976835685220424) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389566517) (lf 9445624755439914237964) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293657) (lf 94567328481308) (lf 129754989428796) (lf 53330676293657)) (node (lf 4362592287) (lf 1035937872303685660) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161129118) (lf 12013649934) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768189) (lf 120955809267726) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 598041) (lf 3293461) (lf 81369229721620) (lf 598041)) (node (lf 59926403915789) (lf 1144021519279570988) (lf 1044943972181000260) (lf 59926403915789)) (node (lf 5973286983) (lf 9298059825442386935848) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266164902) (lf 135805256138840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 3211591) (lf 1062934181703188506) (lf 117110136316053)) (node (lf 1466515) (lf 1144024264971190339) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 8265096203806836424750) (lf 16040845519) (lf 16040845519)) (node (lf 16040911023) (lf 6493992581253686394892) (lf 16040911023) (lf 16040911023))) (node (node (lf 85835946946058649289785356) (lf 3391859) (lf 11006509092) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 963857187447488540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 8486511196778003169364) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8707854071681992327180) (lf 974951) (lf 974951))) (node (node (lf 55528357437477) (lf 126453166161948) (lf 130855172161606) (lf 55528357437477)) (node (lf 17114325167) (lf 1144037459110920220) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800609) (lf 135800021352474) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345000124) (lf 8560136005003482988558) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112161729912970) (lf 3522847) (lf 8560280123490093989908) (lf 112161729912970)) (node (lf 1062952877965025444) (lf 900827139937992756) (lf 1062971565098647620) (lf 1062952877965025444)) (node (lf 1900745) (lf 9372080988917983051816) (lf 1900745) (lf 1900745)) (node (lf 136904835916005) (lf 8117206980551277395980) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642899) (lf 3391829) (lf 738678305724858400) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 1035945575126450262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 8486457139288823463994) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753462198504) (lf 120955675049996) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 88521357615255) (lf 3473789) (lf 891802890871013412) (lf 88521357615255)) (node (lf 68723570860077) (lf 1116985074618007580) (lf 68723570860077) (lf 68723570860077)) (node (lf 105180088500219139439820828) (lf 9298276031209849946212) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153058410315284664) (lf 666610814739972110) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6641602578041397330052) (lf 954870333990141982) (lf 129757136912476) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 7379472335485979164702) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589668572) (lf 98417297195044) (lf 140752589668572) (lf 140752589668572)) (node (lf 9408965512754617893054) (lf 999877188910776334) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 70927023808609) (lf 8707908115977032499214) (lf 155653)) (node (lf 8412526040113757855876) (lf 1035935127282958366) (lf 130857722298476) (lf 8412526040113757855876)) (node (lf 141300197695665) (lf 9150359766565317345310) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 12617932860) (lf 6913040483) (lf 6913040483))) (node (node (lf 927828394254614662) (lf 3457321) (lf 87971265249306) (lf 927828394254614662)) (node (lf 1433647) (lf 1026927929504596020) (lf 999907975236288582) (lf 1433647)) (node (lf 876623) (lf 9297969755648862617644) (lf 876623) (lf 876623)) (node (lf 136904835915945) (lf 6051198665889813790732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214797333) (lf 3473751) (lf 96767761055776) (lf 2214797333)) (node (lf 466967) (lf 1026943869671735392) (lf 466967) (lf 466967)) (node (lf 134705007206549) (lf 9150548933142830039098) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753327947952) (lf 140746884644876) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 105014166282383) (lf 3408255) (lf 990882084149657636) (lf 105014166282383)) (node (lf 35738221912093) (lf 900814488306286620) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218715) (lf 1112470481216372748) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 6493947546356924235790) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335443) (lf 141304358772929) (lf 8707583860102396117012) (lf 1335443)) (node (lf 3288670245) (lf 1026913083346157608) (lf 8781541988576371720240) (lf 3288670245)) (node (lf 55531042086981) (lf 9298167906335885885470) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1112510066051481648) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 663565) (lf 3408183) (lf 10335322138) (lf 663565)) (node (lf 1450033) (lf 1116999922454822970) (lf 130849266401360) (lf 1450033)) (node (lf 1925259) (lf 8486403088396713525292) (lf 1925259) (lf 1925259)) (node (lf 16846282987) (lf 84671790792716) (lf 16846282987) (lf 16846282987))) (node (node (lf 85232590831888008332066826) (lf 3440993) (lf 846764695439769632) (lf 85232590831888008332066826)) (node (lf 2023615) (lf 1117019164512288870) (lf 2023615) (lf 2023615)) (node (lf 1108007568553951382) (lf 9371846814931498893376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 76971720081420) (lf 1859795) (lf 1859795))) (node (node (lf 2214846493) (lf 963877532842246168) (lf 122057602613296) (lf 2214846493)) (node (lf 139101174472885) (lf 900822184887795740) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 98415686582284) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 6493992582353198022670) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 130851816718356) (lf 11074183301)) (node (lf 1044936280432255142) (lf 963877534184423468) (lf 891816085010546748) (lf 1044936280432255142)) (node (lf 8486430125394151096454) (lf 8412553059507934543912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365639) (lf 135804584968260) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1220629) (lf 3473729) (lf 8707709964190497603610) (lf 1220629)) (node (lf 12953460911) (lf 963880284506996808) (lf 1062971565098647640) (lf 12953460911)) (node (lf 5436465223) (lf 9298185928430976794668) (lf 5436465223) (lf 5436465223)) (node (lf 9298226494919463764140) (lf 720652910756888588) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51131384569883) (lf 3244397) (lf 1071944679627030560) (lf 51131384569883)) (node (lf 12416622761) (lf 7896161310237346398232) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332377) (lf 9298185943824139583560) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114405) (lf 1062926485121794060) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454617) (lf 107214866432028) (lf 720964) (lf 123708011454617)) (node (lf 4228243487) (lf 1026937269984591900) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 98415820800014) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 792711604306575374) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 122891) (lf 3490073) (lf 8117459186528457113620) (lf 122891)) (node (lf 103915728511141) (lf 954870335063883822) (lf 122052099571780) (lf 103915728511141)) (node (lf 57730333745221) (lf 9150593959243499175976) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498665) (lf 1112519965682810988) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 954862087049461892) (lf 3162443) (lf 1153006175592841242) (lf 954862087049461892)) (node (lf 93091568007182266614972436) (lf 1026937272601968724) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728595) (lf 7896107282434980642868) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 738667310608580620) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18144022454287) (lf 3424633) (lf 130852890460196) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 1134993975837704220) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846135515) (lf 9372081013107238862932) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8781650055176219508748) (lf 2023639) (lf 2023639))) (node (node (lf 88255274414894044227608580) (lf 138551552344092) (lf 15838576720) (lf 88255274414894044227608580)) (node (lf 70922862469153) (lf 1117019159478976540) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010280481) (lf 1112492472791433248) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023726687) (lf 1044913185855406094) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1106053) (lf 70926889590849) (lf 6936669407425293664276) (lf 1106053)) (node (lf 6912598055) (lf 1144021518340046878) (lf 8191201142220318539824) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 7896044219945569435678) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 2023504) (lf 15504007331) (lf 15504007331))) (node (node (lf 122893) (lf 3359023) (lf 720660608680460314) (lf 122893)) (node (lf 11142328850567662002214) (lf 1144021519816441908) (lf 1153030364848586822) (lf 11142328850567662002214)) (node (lf 1679555) (lf 8264979109117012951084) (lf 1679555) (lf 1679555)) (node (lf 136904835899561) (lf 666609715228344332) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84628054252200188107210772) (lf 3178845) (lf 10738073632) (lf 84628054252200188107210772)) (node (lf 319511) (lf 1117015865977405536) (lf 319511) (lf 319511)) (node (lf 134154714497172) (lf 9150593969139103825978) (lf 134154714497172) (lf 134154714497172)) (node (lf 811091) (lf 792710506137124876) (lf 811091) (lf 811091))) (node (node (lf 105014032031887) (lf 3277185) (lf 990882084149723172) (lf 105014032031887)) (node (lf 68723570810925) (lf 1035922479140667420) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520916) (lf 806234502648332300) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114833147) (lf 693632413846421518) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1089541) (lf 17249050849) (lf 738671708118220820) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 1116999921246863400) (lf 999895880608383024) (lf 89464347826477860678582308)) (node (lf 97926681115941660810297348) (lf 9372080983420424912926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134706081112293) (lf 135802303053884) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 401441) (lf 3522871) (lf 127553684439066) (lf 401441)) (node (lf 35737416622121) (lf 1144021520219095098) (lf 1062970465587003472) (lf 35737416622121)) (node (lf 7315529805) (lf 8265096202707324796972) (lf 7315529805) (lf 7315529805)) (node (lf 13429788191944845590604) (lf 7305604284502109274124) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 981886983952621706) (lf 3391845) (lf 8781496943784004911136) (lf 981886983952621706)) (node (lf 9076653869361316282518) (lf 1144050657881211000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332287348821) (lf 9298113886230101524552) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 891789697402585100) (lf 2007157) (lf 2007157))) (node (node (lf 4362346527) (lf 1035935126880305176) (lf 140749300564016) (lf 4362346527)) (node (lf 1135012671898730676) (lf 1035930175722176540) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202833862815) (lf 999897532962947084) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 8560027918612425900046) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 792714904183635988) (lf 10134610055)) (node (lf 26941055082509) (lf 1026927928967725100) (lf 1153024867290349628) (lf 26941055082509)) (node (lf 48933166964805) (lf 9371783751342576058408) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 108863664291910) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 3178821) (lf 1044919782925172762) (lf 46732801187861)) (node (lf 12953460905) (lf 1035937878545055816) (lf 1071986461069115480) (lf 12953460905)) (node (lf 7449731143) (lf 9372062976718496792620) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 8117288045344570212364) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 33537319477261) (lf 3162479) (lf 8191345248612301635616) (lf 33537319477261)) (node (lf 12953526425) (lf 9150548914451132366872) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769417) (lf 9371981927318366765128) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549845) (lf 999876089399148556) (lf 16980549845) (lf 16980549845))) (node (node (lf 1008911880453079192) (lf 116557561364508) (lf 15838576708) (lf 1008911880453079192)) (node (lf 12953575599) (lf 1008923970718318620) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329689) (lf 1112479277846396948) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304224522429) (lf 8117360104038119899150) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1269899) (lf 3326235) (lf 1044916484390387732) (lf 1269899)) (node (lf 130304812916909) (lf 1026927929101942830) (lf 140746078945348) (lf 130304812916909)) (node (lf 7047094345) (lf 9298185926231953539112) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 6051171644292049518604) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838675991) (lf 3293515) (lf 9445723842328297963546) (lf 5838675991)) (node (lf 101716973625493) (lf 1117009268907638868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 7822320309438543102010) (lf 14430134419) (lf 14430134419)) (node (lf 17248936169) (lf 8707601870102859120652) (lf 17248936169) (lf 17248936169))) (node (node (lf 17044242358287) (lf 3539321) (lf 792723699739787300) (lf 17044242358287)) (node (lf 35738222026797) (lf 810740295393411100) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 9298185957018279116896) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 8781713105571002810380) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99517413531813) (lf 878296495940796446) (lf 14898937944) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 1144050653250650140) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106390194929471084095471648) (lf 1112510064977739808) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304358887647) (lf 891790797451083790) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 693635712381304852) (lf 1597573)) (node (lf 15503532199) (lf 878304193193394216) (lf 990888681219326000) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 9371783745845017919518) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930430971973) (lf 15839158380) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 270351) (lf 3211569) (lf 6493992588950267789338) (lf 270351)) (node (lf 131403384938639) (lf 954870335869190202) (lf 8781641079862801956934) (lf 131403384938639)) (node (lf 1695939) (lf 7379562415175108132908) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 8117234002149041668108) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87971199107220) (lf 3293533) (lf 127554087092256) (lf 87971199107220)) (node (lf 1515687) (lf 1035953267949748324) (lf 1515687) (lf 1515687)) (node (lf 52232775721031) (lf 9150611983537613340730) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 8781442889593360089100) (lf 2007267) (lf 2007267))) (node (node (lf 7010483411371519295630) (lf 878294296514854936) (lf 9445732855025110859812) (lf 7010483411371519295630)) (node (lf 95509714830349899516968988) (lf 837765192095219740) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1826911) (lf 806241099718197260) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 87970459942926) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 565253) (lf 17249018049) (lf 96766955749396) (lf 565253)) (node (lf 101716705222821) (lf 810742500255236140) (lf 990888681219489840) (lf 101716705222821)) (node (lf 98531217821735768226848834) (lf 8486276985408123666472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008067021611234) (lf 108863664209988) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10035389090458612383756) (lf 3506491) (lf 792718202181648410) (lf 10035389090458612383756)) (node (lf 3288703017) (lf 1008913531800387648) (lf 1071978764487606352) (lf 3288703017)) (node (lf 5167947789) (lf 8265105209906579554348) (lf 5167947789) (lf 5167947789)) (node (lf 110016824868412175078228012) (lf 8191048000041778364428) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 18143888236557) (lf 3359079) (lf 1062937480237973536) (lf 18143888236557)) (node (lf 3825639449) (lf 8264898033328603856920) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348809) (lf 9150548940839411433544) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131061) (lf 8560181039900245147660) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830173) (lf 107212987154460) (lf 120958896275516) (lf 6509830173)) (node (lf 1564735) (lf 954873077803057180) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 1112519959240359948) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792886373586534460) (lf 9530015758) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 846758098370002964) (lf 13356032135)) (node (lf 59926672416781) (lf 1135001673426501676) (lf 8781641074365243818044) (lf 59926672416781)) (node (lf 57729796874311) (lf 8412616109902717845544) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 135805524607056) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371656237060) (lf 3293509) (lf 990876586591518746) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 1135017070347386952) (lf 8707908159957497610334) (lf 1482931)) (node (lf 14966972615) (lf 8412616113201252728878) (lf 14966972615) (lf 14966972615)) (node (lf 16040943847) (lf 8781370831999322030092) (lf 16040943847) (lf 16040943847))) (node (node (lf 51129237020685) (lf 3309935) (lf 96768029491236) (lf 51129237020685)) (node (lf 16711622809) (lf 837756396002066460) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 8265105231896812109908) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443416757) (lf 1152998479011446796) (lf 16443416757) (lf 16443416757))) (node (node (lf 1017911383462019235) (lf 123158389325852) (lf 120959567364166) (lf 1017911383462019235)) (node (lf 12819325087) (lf 1035951066443415580) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329633) (lf 1112485875318915098) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104127525053) (lf 846754799835119630) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 94567463469188) (lf 3359007) (lf 990873288056700948) (lf 94567463469188)) (node (lf 130303739076749) (lf 1144021519413788718) (lf 1044956066809086020) (lf 130303739076749)) (node (lf 15570903238) (lf 9371981909726180720680) (lf 15570903238) (lf 15570903238)) (node (lf 13282128667113555558440) (lf 639588117464072204) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268893319) (lf 3244369) (lf 6493992592248802672672) (lf 10268893319)) (node (lf 134702322458773) (lf 1008923977362178134) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 9371846811632964010042) (lf 51133264076821) (lf 51133264076821)) (node (lf 15906709681) (lf 108861046964236) (lf 15906709681) (lf 15906709681))) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 846766894463025188) (lf 86441664369572614550798358)) (node (lf 33539064504349) (lf 1008898681950502940) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 9150621013826612281444) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 81373390077966) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99517413499013) (lf 878304192522305566) (lf 17180917848) (lf 99517413499013)) (node (lf 106115691421857) (lf 8264898036627138740254) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212065) (lf 98417297096740) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106302) (lf 1062927584633421838) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1597575) (lf 17249067257) (lf 6936696429023057936404) (lf 1597575)) (node (lf 15503581351) (lf 954870334661230632) (lf 891809488611885104) (lf 15503581351)) (node (lf 1630403) (lf 9150539910550412492830) (lf 1630403) (lf 1630403)) (node (lf 107598678076773038304280644) (lf 135801497747504) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436088335) (lf 3473717) (lf 738675007189975066) (lf 5436088335)) (node (lf 1071953480082833550) (lf 1026922978950807610) (lf 120952453791824) (lf 1071953480082833550)) (node (lf 1794243) (lf 7822320301741961707564) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 8781316788803793485836) (lf 16040960235) (lf 16040960235))) (node (node (lf 101165808427156) (lf 3277151) (lf 792721499911225376) (lf 101165808427156)) (node (lf 1466535) (lf 1135032459752079460) (lf 1466535) (lf 1466535)) (node (lf 103367511432038939215052822) (lf 9298276008120105762874) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 8560136003903971360780) (lf 2023603) (lf 2023603))) (node (node (lf 8191210140627843072142) (lf 878304192119652376) (lf 108863462883376) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 1116988373152940060) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 98415686483980) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 720654011610693646) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 9932832788) (lf 4630683653)) (node (lf 828759099802173604) (lf 878307491996762156) (lf 8707854091473201627184) (lf 828759099802173604)) (node (lf 127008023060679) (lf 7379508369780556333096) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260004) (lf 16576544836) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14161191059) (lf 3350935) (lf 8781442897289941483546) (lf 14161191059)) (node (lf 106114751783085) (lf 1116999922857476160) (lf 1153052355081388112) (lf 106114751783085)) (node (lf 15906611405) (lf 9298167914032467279916) (lf 15906611405) (lf 15906611405)) (node (lf 15906676909) (lf 6051252709085342334988) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537051025429) (lf 3539303) (lf 990879885126402080) (lf 33537051025429)) (node (lf 8120705081) (lf 8265042148516679974936) (lf 8120705081) (lf 8120705081)) (node (lf 48934106505241) (lf 9298167929425630068808) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852564565) (lf 76971720179724) (lf 7852564565) (lf 7852564565))) (node (node (lf 6510092321) (lf 107213926793244) (lf 130854501072956) (lf 6510092321)) (node (lf 8523358271) (lf 1117002666804314140) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918370892693662) (lf 806241099852414990) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 122055320911886) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 598057) (lf 3326229) (lf 81369766592532) (lf 598057)) (node (lf 59927477723149) (lf 878300895061114926) (lf 1062958370958917700) (lf 59927477723149)) (node (lf 7047028807) (lf 9371846801737359360040) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 135805524607064) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 810731505810817156) (lf 3227975) (lf 1071941381092147226) (lf 810731505810817156)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 9298113871936450363438) (lf 14966972559) (lf 14966972559)) (node (lf 17114718383) (lf 6936714439023520940044) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663781805736280084) (lf 3539315) (lf 11006574628) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 1008893184392282140) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869851) (lf 9150593983432754987092) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 8781641047976964751372) (lf 974935) (lf 974935))) (node (node (lf 55528894308389) (lf 126456924258332) (lf 720976) (lf 55528894308389)) (node (lf 17114325151) (lf 1035953265466703900) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313297) (lf 135800021450778) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513899808129212) (lf 9445579720543152078862) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 918828891447050372) (lf 3309861) (lf 8707854076080038838292) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 954870335466537012) (lf 1071978764487606340) (lf 1062946280693858444)) (node (lf 647245) (lf 8412499018511429255212) (lf 647245) (lf 647245)) (node (lf 16712016103) (lf 8707502790911056789516) (lf 16712016103) (lf 16712016103))) (node (node (lf 14429708439) (lf 3490133) (lf 8117306070738196004896) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 1117010364661170262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 9150539925943575281722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153052362330144944) (lf 122055186694156) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 88521357615247) (lf 3506557) (lf 90165322743844) (lf 88521357615247)) (node (lf 68723570860061) (lf 1134999473395925020) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983196) (lf 9372063007504822370404) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1121531563521933496) (lf 666610815545278478) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526040113757855906) (lf 963877533244899358) (lf 130856648556636) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 7822194193255813709854) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709958095008) (lf 990890335318802468) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105473) (lf 1152999578523074574) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286727) (lf 70927023808577) (lf 5903651739295679725588) (lf 286727)) (node (lf 1368103) (lf 1116999920575774750) (lf 140753327095916) (lf 1368103)) (node (lf 141300197695649) (lf 9297933719155262193694) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 1466436) (lf 7181475939) (lf 7181475939))) (node (node (lf 927837190347636870) (lf 3522857) (lf 6936696432321592819738) (lf 927837190347636870)) (node (lf 26941189316623) (lf 1035935128759353396) (lf 1044943972181082182) (lf 26941189316623)) (node (lf 876635) (lf 7084387488397454164012) (lf 876635) (lf 876635)) (node (lf 16712016101) (lf 81373255860236) (lf 16712016101) (lf 16712016101))) (node (node (lf 48930482233365) (lf 3490135) (lf 103364830920736) (lf 48930482233365)) (node (lf 516147) (lf 1026943873429831776) (lf 516147) (lf 516147)) (node (lf 134155184283858) (lf 9371909862027747311674) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007733) (lf 792710504794947596) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 3441023) (lf 999889283538616356) (lf 122606352326799)) (node (lf 68723839311917) (lf 954857684640038940) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 806229005090111500) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 6936669404126758780942) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 17249050873) (lf 90169885884436) (lf 1597587)) (node (lf 57727649128485) (lf 1026927928699289640) (lf 9445624775231123537968) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 9298185920734395400222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 107598678076773038304034852) (lf 999897535378866224) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3288604685) (lf 3424567) (lf 10335420442) (lf 3288604685)) (node (lf 26941189365801) (lf 1135009370007896122) (lf 140746079010896) (lf 26941189365801)) (node (lf 8634058124478226382986) (lf 9150485875051465343020) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1941613) (lf 6493947545257412608012) (lf 1941613) (lf 1941613))) (node (node (lf 85232590957988797898440714) (lf 3490145) (lf 8117414157129253093408) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 1135033563021803622) (lf 1368215) (lf 1368215)) (node (lf 1108003719927611542) (lf 8265096218100487585864) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 990868890010025996) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749213) (lf 1008913529116033048) (lf 127555160834096) (lf 35736342749213)) (node (lf 139101174472877) (lf 954865381221548060) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424395685918) (lf 135799081926668) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 6936714440123032567822) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1105927) (lf 3326217) (lf 792714902841458708) (lf 1105927)) (node (lf 1044936280432255140) (lf 1008900883859898412) (lf 103359999148092) (lf 1044936280432255140)) (node (lf 8486466157489704943750) (lf 8486340035802906968104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 127555362160708) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004497941) (lf 3506497) (lf 8781496940485470027802) (lf 29139004497941)) (node (lf 106114751766697) (lf 1008916280780783688) (lf 1071978764487606360) (lf 106114751766697)) (node (lf 6376005711) (lf 9371972904725949218860) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 3260781) (lf 1153009474127659040) (lf 18143888187405)) (node (lf 12416622745) (lf 8265096191712208519192) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865737) (lf 9371972920119112007752) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114389) (lf 1071933684510752780) (lf 16712114389) (lf 16712114389))) (node (node (lf 105563922088088) (lf 107215269134364) (lf 14764703812) (lf 105563922088088)) (node (lf 8523341871) (lf 1117009263874179100) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 135799216144398) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 7305703364793423233038) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 221195) (lf 3522841) (lf 81369766690836) (lf 221195)) (node (lf 97318390243469) (lf 963877534318641198) (lf 127550328799300) (lf 97318390243469)) (node (lf 5973286981) (lf 9298167911833444024360) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 5460875833932270125068) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 954862087250813060) (lf 3195211) (lf 8191345245313766752282) (lf 954862087250813060)) (node (lf 93091568025196665124454420) (lf 1026937276360065108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 8412616116499787612212) (lf 5839167571) (lf 5839167571)) (node (lf 16040960233) (lf 8117306059743079727116) (lf 16040960233) (lf 16040960233))) (node (node (lf 52229017165851) (lf 3449251) (lf 140748495257636) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 1144001175226662940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853147) (lf 9150593984532266614870) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 9445732841830971326476) (lf 2039929) (lf 2039929))) (node (node (lf 99517145063587) (lf 139647305891868) (lf 15972810832) (lf 99517145063587)) (node (lf 96716463925156082222497824) (lf 1135033558256893980) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010214945) (lf 98417028759584) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747998) (lf 1062927584633323534) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1138821) (lf 70926889394241) (lf 693635711039127572) (lf 1138821)) (node (lf 11342766243) (lf 878296496611885096) (lf 891809487940780080) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 8264979101420431556638) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8634112179769926238370) (lf 2023512) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214715405) (lf 3408175) (lf 8117288053041151606810) (lf 2214715405)) (node (lf 97318524477583) (lf 878307492936286266) (lf 990900775847395398) (lf 97318524477583)) (node (lf 1794253) (lf 8412553061706957799468) (lf 1794253) (lf 1794253)) (node (lf 16712016073) (lf 7305577262904345001996) (lf 16712016073) (lf 16712016073))) (node (node (lf 88520954929301) (lf 3195229) (lf 10738139168) (lf 88520954929301)) (node (lf 93696104730989123072213014) (lf 1135030260728823904) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364884) (lf 9298167921729048674362) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 8117360102938608271372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218076303) (lf 138551552344075) (lf 999889283538681892) (lf 122606218076303)) (node (lf 68723570810909) (lf 1116987273641295900) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 1112479277309526028) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980599019) (lf 8117261024846317568014) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 106501) (lf 17249050817) (lf 738671708655091732) (lf 106501)) (node (lf 97318121824421) (lf 1135014319756378152) (lf 1044931877553176624) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 7379472340983537303592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307766132901) (lf 990895284127760444) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 663585) (lf 3359035) (lf 129752707727386) (lf 663585)) (node (lf 3288719401) (lf 900827140743299136) (lf 1071977664975962192) (lf 3288719401)) (node (lf 5436448781) (lf 8412670155297269645356) (lf 5436448781) (lf 5436448781)) (node (lf 13429788191944845590572) (lf 693631313797922828) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 981886983751221386) (lf 3424613) (lf 87966299488288) (lf 981886983751221386)) (node (lf 1515577) (lf 1144052856904466556) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 9371900862525073948744) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389599349) (lf 891789697939456012) (lf 8389599349) (lf 8389599349))) (node (node (lf 6509830175) (lf 1116999920173121560) (lf 12617023548) (lf 6509830175)) (node (lf 1135012671898730668) (lf 1116994970222805020) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 122610245099679) (lf 1112511163147206668) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658288700) (lf 8707601871202370748430) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 8117360107336654782484) (lf 11208351879)) (node (lf 59926672416805) (lf 1035935128222482476) (lf 990895278289256508) (lf 59926672416805)) (node (lf 57729259987013) (lf 7379562412976084877352) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 135802974240838) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83417800140907063963435012) (lf 3195205) (lf 1062934181703090202) (lf 83417800140907063963435012)) (node (lf 864788446912544936) (lf 1117002668079775816) (lf 1153051255569743960) (lf 864788446912544936)) (node (lf 7449862223) (lf 9372080991117006307372) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8191075021639542636556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129505521677) (lf 3211631) (lf 9445723845626832846880) (lf 51129505521677)) (node (lf 16711688377) (lf 9150593950447406153752) (lf 16711688377) (lf 16711688377)) (node (lf 53332287234073) (lf 9298276015816687157320) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549813) (lf 1044912086343942156) (lf 16980549813) (lf 16980549813))) (node (node (lf 123158188531864) (lf 116561319460892) (lf 15972810820) (lf 123158188531864)) (node (lf 12953575583) (lf 1117010363385823260) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 846775146168942612) (lf 53332690018337) (lf 53332690018337)) (node (lf 139104664527069) (lf 8191147080333092323342) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155085) (lf 3391773) (lf 1062930883168305172) (lf 1155085)) (node (lf 130304007577741) (lf 1035935128356700206) (lf 127550328864836) (lf 130304007577741)) (node (lf 7047159881) (lf 9371972902526925963304) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 78074720927756) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5838725143) (lf 3342667) (lf 8781713113267584204826) (lf 5838725143)) (node (lf 103915996881045) (lf 1135023663659057236) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 8412616119798322495546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040927409) (lf 96766418878476) (lf 16040927409) (lf 16040927409))) (node (node (lf 52228882915351) (lf 3187075) (lf 792723700276658212) (lf 52228882915351)) (node (lf 35738222026781) (lf 837761893560287260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 9150621011627589025888) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950812216) (lf 9445795892225754628108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125905692598437) (lf 878297595452440606) (lf 15570108504) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 1144052852273938460) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106390194929471083827036192) (lf 1112511164489383968) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304358756543) (lf 78071231807502) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1138823) (lf 17249067261) (lf 8117261028144852451348) (lf 1138823)) (node (lf 11745419427) (lf 878307491728326696) (lf 1044931877553078320) (lf 11745419427)) (node (lf 1597507) (lf 7822320294045380313118) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 16577822828) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 401423) (lf 3375413) (lf 6936714446720102334490) (lf 401423)) (node (lf 131404458745999) (lf 963877535123947578) (lf 8781650087062056714310) (lf 131404458745999)) (node (lf 1794255) (lf 9150449846254446313516) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 8191020978444014092300) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 828750302635278484) (lf 3342685) (lf 129753110380576) (lf 828750302635278484)) (node (lf 1515671) (lf 1035953271707844708) (lf 1515671) (lf 1515671)) (node (lf 52232641470535) (lf 9298185936127558189114) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 846753700323491852) (lf 2007251) (lf 2007251))) (node (node (lf 8191075032088930599054) (lf 878296495538143256) (lf 8781713118765142343716) (lf 8191075032088930599054)) (node (lf 106115557187765) (lf 954858784151683100) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701915) (lf 1112485874379390988) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846250171) (lf 6493974567954688507918) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 141303956119745) (lf 9932668948) (lf 1409392645)) (node (lf 128104984289445) (lf 878300894926897196) (lf 999895880608448560) (lf 128104984289445)) (node (lf 98530627489893313900199942) (lf 9150359772062875484200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 135802974158916) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3522875) (lf 792718202718519322) (lf 1204243)) (node (lf 4362477613) (lf 1026926277485690944) (lf 1153043558988234832) (lf 4362477613)) (node (lf 7315628109) (lf 9371909854331165917228) (lf 7315628109) (lf 7315628109)) (node (lf 13429788191944442740780) (lf 8559982881516640485388) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 33537319477275) (lf 3408231) (lf 1071944679626932256) (lf 33537319477275)) (node (lf 8120639541) (lf 7379472332187444281368) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769431) (lf 9371909869724328706120) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566565) (lf 8707754992490189996044) (lf 8389566565) (lf 8389566565))) (node (node (lf 4362346521) (lf 92368305192988) (lf 122058407919676) (lf 4362346521)) (node (lf 4362592315) (lf 1008916274136809500) (lf 4362592315) (lf 4362592315)) (node (lf 8265145767599913156766) (lf 1153019920293822476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 9530114062) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 891803995751956615) (lf 3227925) (lf 8117414150532183326740) (lf 891803995751956615)) (node (lf 33538124849165) (lf 1135014320024813612) (lf 108857020432452) (lf 33538124849165)) (node (lf 5436416071) (lf 8486403086197690269736) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 135805658841168) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190675) (lf 3342661) (lf 999883785980477466) (lf 99516071190675)) (node (lf 1532083) (lf 1144024264971190283) (lf 8781713150650979549278) (lf 1532083)) (node (lf 16040714439) (lf 9150485876150976970798) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 9445453618654073847820) (lf 16040943791) (lf 16040943791))) (node (node (lf 51131384569877) (lf 3482023) (lf 103365099356196) (lf 51131384569877)) (node (lf 9150449853405299277976) (lf 900806791724777500) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 9150548947436481200212) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 8191345237617185357836) (lf 991351) (lf 991351))) (node (node (lf 1351717) (lf 125353654517788) (lf 122059079008326) (lf 1351717)) (node (lf 17114325179) (lf 1117015860944044060) (lf 17114325179) (lf 17114325179)) (node (lf 53332555800657) (lf 1112492472388780058) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345131228) (lf 7305757407988951777294) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 112159649513604) (lf 3440927) (lf 1062930883168370708) (lf 112159649513604)) (node (lf 130304812884109) (lf 878304193998700596) (lf 1062970465587003460) (lf 130304812884109)) (node (lf 15570903238) (lf 9298275998224501112872) (lf 15570903238) (lf 15570903238)) (node (lf 13282196222757233557544) (lf 639588118269378572) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14429659287) (lf 3260753) (lf 6936714450018637217824) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 1026938372113596502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 8265096210403906191418) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248919729) (lf 9395896332) (lf 17248919729) (lf 17248919729))) (node (node (lf 86441664369572614550798350) (lf 3416479) (lf 846766895268331556) (lf 86441664369572614550798350)) (node (lf 68723570860085) (lf 1026913080728420380) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 9298194966416557129828) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 6493920524759159963662) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125906229502117) (lf 878307491057238046) (lf 122060555403356) (lf 125906229502117)) (node (lf 106115691323553) (lf 9150341752166807830558) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 135800692441124) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099733975230) (lf 1152999578523009038) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204363) (lf 141304358969537) (lf 720657308803399700) (lf 1204363)) (node (lf 15503515783) (lf 963877533915988008) (lf 891809489148756016) (lf 15503515783)) (node (lf 1728707) (lf 9298113863140357341214) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304280612) (lf 98418102501424) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219407) (lf 3506485) (lf 9445471640749164757018) (lf 5436219407)) (node (lf 1071961176731410574) (lf 1026927929907249210) (lf 122052099637328) (lf 1071961176731410574)) (node (lf 1925315) (lf 7896107278036934131756) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 9445399575458545303564) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269787) (lf 3318163) (lf 792721500716531744) (lf 1269787)) (node (lf 1466519) (lf 1135032463510175844) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 9372062984415078187066) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 8781496932788888633356) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140077751713934) (lf 878307490654584856) (lf 11811815472) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 1135002771930857500) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 135799081828364) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 8117288046444081840142) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 122055723565076) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 900827139401121836) (lf 8781641067768174051376) (lf 8560118009301034123428)) (node (lf 118210990497927) (lf 7379535391378320605224) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008067021611172) (lf 12013207620) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10403111059) (lf 3375425) (lf 846761396904886298) (lf 10403111059)) (node (lf 11879702701) (lf 1135014321366990912) (lf 999920069864292440) (lf 11879702701)) (node (lf 14832738445) (lf 9371954890327439704108) (lf 14832738445) (lf 14832738445)) (node (lf 16980484269) (lf 87970325725196) (lf 16980484269) (lf 16980484269))) (node (node (lf 51129237069845) (lf 3309929) (lf 999887084515360800) (lf 51129237069845)) (node (lf 8120639529) (lf 8486403077401597247512) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882073) (lf 9371954905720602493000) (lf 66526426882073) (lf 66526426882073)) (node (lf 7852564533) (lf 990868890010124300) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677910169) (lf 107214061027356) (lf 140750105870396) (lf 106113677910169)) (node (lf 4228341807) (lf 1135017065582231580) (lf 4228341807) (lf 4228341807)) (node (lf 9371950412022486253726) (lf 1112485874513608718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180221) (lf 127552879132686) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4899282969) (lf 3375385) (lf 990873288056537108) (lf 4899282969)) (node (lf 11068316686594672459788) (lf 878304193596047406) (lf 1071965570347876420) (lf 11068316686594672459788)) (node (lf 48933703852101) (lf 8265096200508301541416) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1112511168515915868) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 3260743) (lf 1153006175592775706) (lf 954846693886673028)) (node (lf 33538661720085) (lf 963886881576763476) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714383) (lf 9298167915131978907694) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 738667309266403340) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663781805736280076) (lf 3252619) (lf 120957285662756) (lf 85837127663781805736280076)) (node (lf 855787295844221082) (lf 1026907583170199580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376087579) (lf 9298167936022699835476) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 9445723834631716569100) (lf 2040055) (lf 2040055))) (node (node (lf 55528894341157) (lf 136348770959388) (lf 14764703824) (lf 55528894341157)) (node (lf 1581121) (lf 1117018059967332380) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 1112510064575086618) (lf 53332555735073) (lf 53332555735073)) (node (lf 9335178535360133824700) (lf 891790796243107854) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171471) (lf 3375401) (lf 8707863083279293595668) (lf 1171471)) (node (lf 1062952877965025420) (lf 963877534721294388) (lf 1071986461069115460) (lf 1062952877965025420)) (node (lf 745549) (lf 9150368781461153497132) (lf 745549) (lf 745549)) (node (lf 15638257865) (lf 9445372553860781031436) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429642887) (lf 3359063) (lf 8191093047033168429088) (lf 14429642887)) (node (lf 9002857884217955877012) (lf 1117010368419266646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 9298113878533520130106) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 130857723297968) (lf 127552744914956) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 105014166282395) (lf 3539325) (lf 990882084149559332) (lf 105014166282395)) (node (lf 35738221977645) (lf 1144006672784883740) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121531399715726917660) (lf 9298276032309361573990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410315186360) (lf 8117234003248553295886) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8412490009117514285188) (lf 1008913529518686238) (lf 127558247841886) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 7895981169550786134046) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 1071955128611618852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841401) (lf 8191345238716696985614) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 286739) (lf 70927023611969) (lf 84672327663636) (lf 286739)) (node (lf 3154452519) (lf 1135014319085289502) (lf 140753461313646) (lf 3154452519)) (node (lf 141300197630113) (lf 9371720695450234617886) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 2023492) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354310794) (lf 3440941) (lf 720660607338283034) (lf 927837191354310794)) (node (lf 61026184060943) (lf 1116999922052169780) (lf 1062958370958999622) (lf 61026184060943)) (node (lf 99740291233317385855844362) (lf 7379535393577343860780) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 15638241481) (lf 6493920523659648335884) (lf 15638241481) (lf 15638241481))) (node (node (lf 5972893717) (lf 3211609) (lf 10737975328) (lf 5972893717)) (node (lf 516135) (lf 1035951072684589152) (lf 516135) (lf 516135)) (node (lf 120960574963860) (lf 8412724206189379584058) (lf 120960574963860) (lf 120960574963860)) (node (lf 958563) (lf 7305703363693911605260) (lf 958563) (lf 958563))) (node (node (lf 122608365609119) (lf 3506559) (lf 1044925280483409956) (lf 122608365609119)) (node (lf 68723839311901) (lf 1008900880973791260) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344076) (lf 1112473779751305228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833435) (lf 693632412504244238) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1597603) (lf 141304224751841) (lf 6493992585651732906004) (lf 1597603)) (node (lf 7046766629) (lf 1035935127954047016) (lf 96762929479728) (lf 7046766629)) (node (lf 97926090784102505085681668) (lf 9298275992726942973982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132963) (lf 1112511165563125808) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 5436088333) (lf 3473719) (lf 120956614574106) (lf 5436088333)) (node (lf 35737416622125) (lf 1135014320964337722) (lf 999920069864292432) (lf 35737416622125)) (node (lf 5436448837) (lf 9298059827641410191404) (lf 5436448837) (lf 5436448837)) (node (lf 68726792478821) (lf 6936669403027247153164) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 837756402512576650) (lf 3514795) (lf 8560136014899087638560) (lf 837756402512576650)) (node (lf 2023591) (lf 1144040762276560998) (lf 2023591) (lf 2023591)) (node (lf 1108007568553853078) (lf 8412670170690432434248) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 1044912086343778316) (lf 1728691) (lf 1728691))) (node (node (lf 35736342749209) (lf 1026904287253135384) (lf 129754184122416) (lf 35736342749209)) (node (lf 139100905971885) (lf 1008908577555300380) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862871) (lf 135799081992204) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 738668408778031118) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 122887) (lf 3195149) (lf 7305703368091958116372) (lf 122887)) (node (lf 1417261) (lf 1008913530458210348) (lf 990895278289092668) (lf 1417261)) (node (lf 1646665) (lf 9150422822457658785832) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 135805256138820) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46731190542357) (lf 3522881) (lf 84667764604954) (lf 46731190542357)) (node (lf 11879686313) (lf 1026930675532202056) (lf 1153043558988234840) (lf 11879686313)) (node (lf 7449747535) (lf 9150620983040286703660) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 720652911562194956) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 33537319477269) (lf 3309933) (lf 999887084515426336) (lf 33537319477269)) (node (lf 16711622837) (lf 9150539907251877609496) (lf 16711622837) (lf 16711622837)) (node (lf 48933972287513) (lf 9150620998433449492552) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712114357) (lf 1152998479011381260) (lf 16712114357) (lf 16712114357))) (node (node (lf 123156108132504) (lf 109960491499548) (lf 14898937924) (lf 123156108132504)) (node (lf 8523341855) (lf 1135023662652096540) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 1112510063769780238) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 792711605111881742) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1155211) (lf 3162395) (lf 990873288056635412) (lf 1155211)) (node (lf 130304007577765) (lf 1008913530592428078) (lf 129749620490308) (lf 130304007577765)) (node (lf 7047028805) (lf 8486529186987256873000) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 5682236762817187397644) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3244363) (lf 8707854079378573721626) (lf 1237015)) (node (lf 103916265447589) (lf 1035944475614822484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 9298059832039456702516) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 8191093036038052151308) (lf 17248936173) (lf 17248936173))) (node (node (lf 18144022421519) (lf 3473785) (lf 792723698934480932) (lf 18144022421519)) (node (lf 1548349) (lf 774711497837576220) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 9298167937122211463254) (lf 14967070875) (lf 14967070875)) (node (lf 70926621024345) (lf 8707908114877520871436) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 99517413499043) (lf 139651063988252) (lf 17180917840) (lf 99517413499043)) (node (lf 96718788228421268288241712) (lf 1144040757645852700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106390194929471084095537232) (lf 135800424103968) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138711704186634747966) (lf 1071934784022282254) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1204357) (lf 70926620958785) (lf 7305604288900155785236) (lf 1204357)) (node (lf 11745435815) (lf 878297596123529256) (lf 96762392510512) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 9150422816960100646942) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 16577708126) (lf 1876069) (lf 1876069))) (node (node (lf 3288457229) (lf 3440943) (lf 8560009910810986151962) (lf 3288457229)) (node (lf 105015240155279) (lf 900827140340645946) (lf 1044943972181147718) (lf 105015240155279)) (node (lf 1925325) (lf 9150422824656682041388) (lf 1925325) (lf 1925325)) (node (lf 16712016041) (lf 666609716033650700) (lf 16712016041) (lf 16712016041))) (node (node (lf 101715631349909) (lf 3244381) (lf 120957017227296) (lf 101715631349909)) (node (lf 1515699) (lf 1135030264486920288) (lf 1515699) (lf 1515699)) (node (lf 134155184283796) (lf 9371954898024021098554) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023669) (lf 8560081960708442816524) (lf 2023669) (lf 2023669))) (node (node (lf 122606218043535) (lf 107212584484888) (lf 1071946878650351652) (lf 122606218043535)) (node (lf 68723570745373) (lf 1135001672419213340) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616763703500) (lf 12013633548) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980599003) (lf 8559982882616152113166) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 172037) (lf 141304224555201) (lf 8117306064141126238228) (lf 172037)) (node (lf 128104447402149) (lf 1144021519011135528) (lf 1062946276331094064) (lf 128104447402149)) (node (lf 1630279) (lf 8264916056523206393896) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1112510066856788028) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 663601) (lf 3391803) (lf 130852219371546) (lf 663601)) (node (lf 4362477615) (lf 954870336271843392) (lf 1153042459476590672) (lf 4362477615)) (node (lf 6241755205) (lf 9150539918246993887276) (lf 6241755205) (lf 6241755205)) (node (lf 13429720636300764741676) (lf 693631314334793740) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 8043618172539877081226) (lf 3457381) (lf 990879885126303776) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 900803493189877784) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882133) (lf 8265105225299742343240) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 8117459182130410602508) (lf 8121131109) (lf 8121131109))) (node (node (lf 35736342732825) (lf 1135014318682636312) (lf 12617121852) (lf 35736342732825)) (node (lf 1135011022429913260) (lf 1135009369000722460) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122609976598687) (lf 1044933529236733964) (lf 122609976598687) (lf 122609976598687)) (node (lf 114852675792889672121417788) (lf 96766553096206) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 8191147083631627206676) (lf 13355835527)) (node (lf 33538393350157) (lf 1116987274916986924) (lf 8560280145480326545468) (lf 33538393350157)) (node (lf 4899528773) (lf 7822320299542938452008) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 127555362160720) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 891797393983979546) (lf 83418980732527781374738436)) (node (lf 434227) (lf 1117002671837872200) (lf 8781650099156684619868) (lf 434227)) (node (lf 6375989263) (lf 8264979110216524578862) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 8560009903114404757516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51131384602653) (lf 3260783) (lf 9445732852826087604256) (lf 51131384602653)) (node (lf 12416524441) (lf 756691601501437980) (lf 12416524441) (lf 12416524441)) (node (lf 66526963769369) (lf 9372062992111659581512) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443547861) (lf 1062926485121859596) (lf 16443547861) (lf 16443547861))) (node (node (lf 11208532131) (lf 117660831105052) (lf 17180917828) (lf 11208532131)) (node (lf 17114341567) (lf 1144031961552699420) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 98416223354900) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 8560081961807954444302) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 3020136461) (lf 3490077) (lf 1071938082557263892) (lf 3020136461)) (node (lf 103915460010125) (lf 1116999921649516590) (lf 129749620555844) (lf 103915460010125)) (node (lf 15570903238) (lf 9150620980841263448104) (lf 15570903238) (lf 15570903238)) (node (lf 57731139051561) (lf 6493893502061884063756) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893331) (lf 3178833) (lf 9445795899922336022554) (lf 10268893331)) (node (lf 134702859460773) (lf 1135023667417153620) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8486403096093294919738) (lf 1744981) (lf 1744981)) (node (lf 17248936113) (lf 103363488743436) (lf 17248936113) (lf 17248936113))) (node (node (lf 52228882915343) (lf 3219847) (lf 8117360116132747804708) (lf 52228882915343)) (node (lf 68723839311931) (lf 900812289282998300) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 9298194964217533874272) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643491687329514818043960) (lf 5682263785514463297550) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99517145063557) (lf 878300893987373086) (lf 15838576728) (lf 99517145063557)) (node (lf 96718788228420168508112928) (lf 6862945487022662680606) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 106390194929469984315408416) (lf 12013830180) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 140204578824415) (lf 990869989521752078) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 8559982885914686996500) (lf 1204359)) (node (lf 15503515811) (lf 900827139132686376) (lf 1062946276330995760) (lf 15503515811)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 57731139018789) (lf 15973376110) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 663567) (lf 3391797) (lf 7305649328194964455450) (lf 663567)) (node (lf 855780697969049742) (lf 1008908580441292858) (lf 8707908146763358076998) (lf 855780697969049742)) (node (lf 1925327) (lf 9298023798844391161900) (lf 1925327) (lf 1925327)) (node (lf 1925227) (lf 8559955859918876213260) (lf 1925227) (lf 1925227))) (node (node (lf 101165338640532) (lf 3162463) (lf 130852622024736) (lf 101165338640532)) (node (lf 2023609) (lf 1117018061242564708) (lf 2023609) (lf 2023609)) (node (lf 103367511432038939215151126) (lf 9371972912422530613306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 846753701665669132) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843104918) (lf 878297595049787416) (lf 103365904662576) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 1008901980485435420) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 846775145632071692) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 6936696425724523053070) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630618117) (lf 17248821441) (lf 108861583835156) (lf 4630618117)) (node (lf 128105521160357) (lf 837764098019508268) (lf 1071953475720118320) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 7379481348182792060968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040484) (lf 5369266227) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1812111379) (lf 3277117) (lf 8117360110635189665818) (lf 1812111379)) (node (lf 4362477609) (lf 1026927930309902400) (lf 1062977062656868432) (lf 4362477609)) (node (lf 6241755149) (lf 8412724198492798189612) (lf 6241755149) (lf 6241755149)) (node (lf 16980484331) (lf 8707556834106585333772) (lf 16980484331) (lf 16980484331))) (node (node (lf 51129505521691) (lf 3424615) (lf 891800692518862880) (lf 51129505521691)) (node (lf 4362543145) (lf 7822320290746845429784) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348761) (lf 8486511190180933402696) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566549) (lf 8781541968785162420236) (lf 8389566549) (lf 8389566549))) (node (node (lf 6509830169) (lf 107213658325020) (lf 127555966140476) (lf 6509830169)) (node (lf 4362592303) (lf 1026930672914726940) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194654) (lf 806234502782550030) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 9530179598) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 335897) (lf 3277077) (lf 8560136008302017871892) (lf 335897)) (node (lf 59927477723173) (lf 1144008872681259052) (lf 108857557303364) (lf 59927477723173)) (node (lf 57730333745223) (lf 9150485872852442087464) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076843046387410583718) (lf 135804584968280) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190661) (lf 3162439) (lf 1044919782925271066) (lf 99516071190661)) (node (lf 1466531) (lf 1144024265844047944) (lf 9445795937305731367006) (lf 1466531)) (node (lf 13893165199) (lf 9371846805035894243374) (lf 13893165199) (lf 13893165199)) (node (lf 17114718439) (lf 90169349013516) (lf 17114718439) (lf 17114718439))) (node (node (lf 51131384569869) (lf 3359091) (lf 11006410788) (lf 51131384569869)) (node (lf 11585104751533025091634) (lf 954849988058529820) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 8412724220483030745172) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8560280119092047478796) (lf 1040503) (lf 1040503))) (node (node (lf 29140078370853) (lf 125357412614172) (lf 129755660517446) (lf 29140078370853)) (node (lf 12819226783) (lf 1135030259721961500) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313305) (lf 98416626008090) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445872513900345131196) (lf 8117414147233648443406) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 918828891447050372) (lf 3490079) (lf 1153002877057957908) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 878307492533633076) (lf 1044957166320730180) (lf 846773498580074636)) (node (lf 15570903238) (lf 9372062974519473537064) (lf 15570903238) (lf 15570903238)) (node (lf 15638257893) (lf 639588118806249484) (lf 15638257893) (lf 15638257893))) (node (node (lf 10671546515) (lf 3293521) (lf 738678304382681120) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 1026938375871692886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 8412670162993851039802) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248886961) (lf 9395961868) (lf 17248886961) (lf 17248886961))) (node (node (lf 86441664369572614550765582) (lf 3441021) (lf 8117414159328276348964) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 1035920280117379100) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726983244) (lf 9371981942711529554020) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445854497302812360888) (lf 6936642382528994508814) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125906229436549) (lf 900827138461597726) (lf 127558113624156) (lf 125906229436549)) (node (lf 141300197744817) (lf 9297915704756752678942) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474209) (lf 891811143516471332) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881518900173848766) (lf 990869989521817614) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335435) (lf 17249067233) (lf 720657309608706068) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1008898684836642856) (lf 8117459201921619902512) (lf 8486285992611741450374)) (node (lf 1859779) (lf 9298122870339612098590) (lf 1859779) (lf 1859779)) (node (lf 107598382910851810972958756) (lf 135801497845808) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 270349) (lf 3522869) (lf 96767358402586) (lf 270349)) (node (lf 8781505959783715618958) (lf 1035935129162006586) (lf 127550328864848) (lf 8781505959783715618958)) (node (lf 1925339) (lf 8265042159511796252716) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 5903651734897633214476) (lf 16846266603) (lf 16846266603))) (node (node (lf 32437673631771) (lf 3342687) (lf 8117360113933724549152) (lf 32437673631771)) (node (lf 1564839) (lf 1144039659006836836) (lf 1564839) (lf 1564839)) (node (lf 118211661586583) (lf 7822320312737077985344) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 9445579719443640451084) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 900827138058944536) (lf 11811881008) (lf 1318945)) (node (lf 139100906021037) (lf 1144009971319816220) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664186958) (lf 891811141905858572) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889558109) (lf 8560009904213916385294) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 127553281785876) (lf 10000375941)) (node (lf 1044931881915957412) (lf 954857688331354156) (lf 8781650074967428808752) (lf 1044931881915957412)) (node (lf 127007083520135) (lf 7822257249148155150376) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 16576610372) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3408193) (lf 8117414153830718210074) (lf 14161240211)) (node (lf 106114751783081) (lf 1144021520621748288) (lf 1062970465587003480) (lf 106114751783081)) (node (lf 15906480269) (lf 8486529189186280128556) (lf 15906480269) (lf 15906480269)) (node (lf 15906480301) (lf 6493974566855176880140) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537051025421) (lf 3178861) (lf 1044923081460154400) (lf 33537051025421)) (node (lf 8120639513) (lf 9150485864056349065240) (lf 8120639513) (lf 8120639513)) (node (lf 53332287332425) (lf 8486529204579442917448) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852433461) (lf 999876089399083020) (lf 7852433461) (lf 7852433461))) (node (node (lf 123705863954585) (lf 107214463729692) (lf 13288128580) (lf 123705863954585)) (node (lf 4228341791) (lf 1144024264971190300) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 1112492471583473678) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 129751902421006) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740205152083657146372) (lf 3408153) (lf 999880487445495828) (lf 9740205152083657146372)) (node (lf 11068532865974057410572) (lf 878307492130979886) (lf 5906235460) (lf 11068532865974057410572)) (node (lf 57729796874309) (lf 9298113868637915480104) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 1112518865097424988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954862087250813074) (lf 3293511) (lf 990876586591584282) (lf 954862087250813074)) (node (lf 93091568025198314593337380) (lf 1008922874092453972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 9150611976940543574062) (lf 6510223433) (lf 6510223433)) (node (lf 131407411994799) (lf 7305649320498383061004) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85837127663781805736230924) (lf 3375481) (lf 127554355527716) (lf 85837127663781805736230924)) (node (lf 1126004373065261234) (lf 1035914782559158300) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967087323) (lf 9298185950421209350228) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8560289126291302236172) (lf 2089207) (lf 2089207))) (node (node (lf 88255274378863047984037892) (lf 136352529055772) (lf 14898937936) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 1135032458745249820) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313249) (lf 12013797408) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872510601273245884) (lf 78070694838286) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 3154370575) (lf 3408169) (lf 8781713109969049321492) (lf 3154370575)) (node (lf 1062952877763625100) (lf 1008913530995081268) (lf 108857557385286) (lf 1062952877763625100)) (node (lf 876621) (lf 6862999537914772619308) (lf 876621) (lf 876621)) (node (lf 15638257833) (lf 5682263784414951669772) (lf 15638257833) (lf 15638257833))) (node (node (lf 7895918115861830975622) (lf 3408215) (lf 8707601881097975398432) (lf 7895918115861830975622)) (node (lf 516153) (lf 1135024766928781398) (lf 516153) (lf 516153)) (node (lf 102762974726246480931749908) (lf 9371900854828492554298) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753462198448) (lf 129751768203276) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 122606352326811) (lf 3359103) (lf 8781541981979301953572) (lf 122606352326811)) (node (lf 35738221977629) (lf 783720896249823260) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121517887267174711324) (lf 806222408020246540) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056315) (lf 5903651735997144842254) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 1026907585788018718) (lf 129757271130206) (lf 8412526037914533249156)) (node (lf 141300197728417) (lf 8264916051025648255006) (lf 141300197728417) (lf 141300197728417)) (node (lf 140752589668512) (lf 1153019921904435236) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023841377) (lf 8560280120191559106574) (lf 70927023841377) (lf 70927023841377)))))))
set_option maxRecDepth 524288 in
private def p34180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24f421453ed8fd616e23dcc7b90f8a1ca29f5c2630599244e4a38912a7d30fe4202832aa7cf0b6416b80289097212c35845b5830a16d29f2d3e527ce17242ea92d0a7cf4f9495785c125694f962e585e10bae4a9a03dc01d001e12fc03d53e38302060c19553e184124b624a3c91d128d16ee1a781188b6f16ec24a85b6a7bf03e429153518ebe0f549a847f58ebe1fd29eec3510485447e75f8141223d4f6e38f87110a154f6618a831103394f5e2f9858c91db23b424353d5919a23c29e9c3cf08151de63ae8778a7a301a49cf53178eba4c5a51bc75d0d1a4c6a3bec75d0ef9270603f8fae937328dc4e08379137128de1bd838f146d4e0603380691f5e3bb4048919c9f8f3f1c0348f9500ce3afc048911c92ff4e044bf53cf92de250297dc75d25f54f361a992faa797165c91a53c18d1e4f029e4c3cf104210421acc2d1023e0d629e3c2d106b128260358069062a0c440c949f1876a0eec4f8889f14114f1645e93c3930225fa7e3c06700d24f0c73780a71f8d4f0e046809b1e114f063ae83510eed4efe2ae816f02454ef61908410919b25bc46653178d264c5a9ddc0fb2773139c292484d909a22ec46a48c7918e23244be489992ca22629dbc0c905c122b64c088aca76b050480653b39e4e4ec67f1809124c94ebe33f93aaa75b01ac1ce930ca44348b4910844924294eae1098656a75322fc1f2539f87964e7a9d3c32102214e9680e8e8b02664032313c6270e514e8e9b282e0a00b1d741a89004a74303144abc95705c14d169a291c1089e47429cfc20f057e0a5a9cec75d0d161dda9cdc75d20094e661548eeca72f1d2435c87d4a6cf1d5419a9366a72b0f6436d820f05414e4e3ae83510e821a3c3bb53918d1e4d629b6c74926d94e3e1a483cf0596102a9c6c0d90b1123f63aa873125d61dbc9c088fca7170edc1f252f5861a4bd443e537f82aa3ac244fc3d526fd20fe41f889e85c30b3c17053898ebe1e2c3f8538792ea23e29c2cf3d012e39e29adc0c300d6019c9ad806b00ce051409881491d614e0e16983a306821d3417c53819302257a441c95511054dfe035937d85aa1e4c1b2537b9d7a3be409b8ea2a6f31af43ed53779182258e4b28962a6d30df49b4537583fe09fa9b9c83d12d10bf616982fca6e31b6c14d435d80d60b541ae536f910625544b3536b86da4daa9b6c6b90fad4dae08f9084a6d30cf43aa82cf0e66075c9b3c76f05be4d9644b8960833303c41e68192832b06541908198a6b74d6c0a99363827a3a7a9b0c7490d7218cc38e87d4a017402c0a09054a6bf1d343ec535d907e231a9adc06b00ce3b2c8108139211921864b2886086bb0f241ae493992aa24e29acc75d0e8e0d1c3bb4957a6ae042a42fc97510bd210642089570e194d5e44b885ea6ab181c32b4fa9861a3ea41f25353917e225e4ba8896a6a31e4c3fa48a190822284186534f918222064b288809267260449950058e821dda554c06900ce3b1c0458f9894af053480249e580d627945048a571552047c1bb90a0a69b1c84195534b8ea20bea9a4c06900ce4c92431c1410266408241ec83d10c54d1e16a875f0f261ca29a2c46108aa46fa519ca3303b2075c5404a339492076c51942f785a60bda17dc2d305f54d0e90b87a124254d06033933fa2a6469c12c8eeca67b096c8cb533b8f0a4bb21abc2d106ad4ce613d83a103fd4c96992808b012e0254784463d8c7a022c04b8ee0a66f260447e429d8f161fca14dc29b063e0a7299ad331019d4cce0e7821ea663234442bc95110ad4cbe273850a8fbf159409442f585a60bd23edc7df0e221f6a986c2d50f220d8a985c76301ea139c2914e758eba1d0c9854e6985aa0d72514c75d265d287e50f809f015a39d250fce6901463e6250cca1f1452150450c4fa9a5ea22f231ece6b01463ea231bc75d261914263b082170c161952209c7110e3e142208dc6370e2618f2089c11b062a044a207c4130622103a997c3510e8a1dea996c74f0c65208e41183cf0fe94cae1a78242a653045c98ec06726394c9e1a58403837a04621fbc40307ee0caa49ec8d30ce620ee41d893ca64b4c9405780a31cdd4c967e380a11ce94c8e0338273097e010403b49439286233e4ae88cea6430c7c205451b8eb6146a98fc4bd263b00fc03a531b869a1df2599cc630eba2cca483c8cd12de241a599cb33261e318a221c41b08854c663ae931786a21df2287c349069e072a283c5070e2a143a98ac7110e3e1412989c26500ed09161098658847f08fc1898244a6170d443bd4b47a6162d1c5a5852b16994c4606c850aa61f0d4c3be530d86a61dea985cb43169214bc5a24b438a6a15045a1530980d20212983c21b0c0e1952982c4170962184c0198428a6070d0420653018afa212642492ff92a2244297ec4170962186401e842883c300f420b842903c221ee469891d10f54bee3a08778a5f325d44ac48d792da235a97bc30d112a4bd64c088a0a5d30f6c3c592e8a5e725b4433484b928e247442552f186060c241f452ef8ade1cdc3d64925924e2492976c3b505a20dac1ab52eb89ca145a974c75f0b56205c3fa52e78ec2084c19552e587aa1e4c1b052e3869e4b8607a81168dc31d7c37092df8436196a96ec32f059e07741be82de847303d42914231847208c419552db876a0edc66852d98c06191a3b4c7550ed1) (ReplayFast.packedGroup 6 0x235c21b54718b42246c46e5461a8c251b2a37c04104ca01ca3f5c7eb0b6551b605b813d024551ae05b812282fb05f4096835f125a1c7ca34c71128cf142c2c75465897a01e2a31c03f00e55186a0f9418a8bf232c2ad88a8a8bb17042bc545b85060202a2cc71f0a49515e24a8797282e0a3c1af545589e2109aa29c1cf0051514645a8988806b054c01a807092eb159c4ba541989ee10b2a07c6070c69500e02194508d9b24743664009a5e6156c0918009115104962ad80b702494ffe3208436a7db1b3448e88dea7c302e409453bf8fc214442db536785224c22989c1cd26230434087832aa5d70a4496cc4dd282d4a5626b804f01112d0e32584429317135c0278082927b105c49e408789ba021a4c0c73326cd23f629788fc92eb13649f6497389ba50624b7c065277d25b63ac93e090c704e443149658ea64c424aec0672625256e2a78b4292b31d6496c46498eb21922323c7590c8d109e20b84268857105c215442d882e10b2212c417084910a620b84288a2f1d6c28b49558eb64baa3b6c7550ed91dc63aa87708ed71d543b5476f8eaa1dba28cc75b0a311fa63ab87e88fcb1d5c3f247e78eae1f9a092c065024910ce20c8432886f106421b412380ca048a172c2cf05c90b7e16782de85c70b3c1714435883210d2038c06100e124b616a940e91f323e494a492789b6500a47cc4c311f1232626c93fe916b232445a48859192221243cc8c910f121c6464887090cb232443248a592ca229245dc965125922e645d88b890d722ec435485b9176216a472c96f11c92416493890491f7249c47d486f924e21ba427c927109d24be4aa892e91132554444495192ea25624a5c97512e524ae4ba892a915f25d4457486d92ea21b2445c981111521ce4c08872922f25444c5490992a2242246dc95d11b522a64b688a891d725b44a548e992da245a386c95b0e19121e474848691cf239c24348e591ca121a471c8eb090d22a64718486861b22a418648a7914e0c32452c8a50619228e451830ca7df105c233861300664be625892f8a7bf01d42468128a79b1d749e64a37906628da9d5c76127554ebe3b093aea73b13ac9ef429d8ebe0a729c9c35127394d563b09354a71f20849c748238ebe208a3efc06b0fbd4c6e3ae931aa60f1d8498342458ec20912095c06b0255049e0358126825b01ac096412f80d604ba982c4672609111620d8444810301a4040408980d202223f8c75f0fe10d9616a836486c70b541b147f98ebe1fe23f9c75f0fe504a6035812889db1074276407980ce01e2039c06700e51dee3ae877a8eef1d743bb47758eba1dd23fbc75f0fed030616c80c085f30b4c17c46578ec2195a96fc76125bd196e3b0865a8ca71d8432952dd8e7a4b7232ac7610ca919663b086588883106c220460d883e18320e9c2d703a5020e034808280ef019c03b407580ce01d211cc763047114863b185208a531d8c29445238ec6148a293c7630a4d021626e80848e371c6c9f74e75904a4e4a4f8c3b913e11a2e3458e749237254448d54518656043c17580daa89f1354252543f8ac650fa9fcc06927f1513624484950b11512e034817b0fbe072400b80bd07ea10040408953851a0caa48ec91d12a551263f186ce8b6b136c2af85f30b69511e02181fca88b019c25e8074a8871a6436752f9885221164a186ae852722ec42242378f4e15f2101c30d0e1a4be445141fb846e0caa008c203002207ea042c069009a0a4c042544186820d2c06d418983120caaa1fc5610e514a5694a84c909964acaa1ec0ab221522ae18688c911554226a1e8143029e4222a1ed13b026a434aa01c0690ace0634a01543ba8723b0475381371e3150e6a1c8133029a42faa1cd12502824212a1bc2531ddd211e4b788469c5b38b4717832aa86b07b411f524b883a1292923d2470f42492aa19d433028605547b754339efa04ec7c653f780d64fda972c2d525c950a65598abf10062aea488c91112a22342a01d429025143968728f5502863aca872c13f02ae43929fcc17b27f14c3e3d386b098f331d4632880318f1021e034808686c30b541e983609d3f3a7c0a58135029e3ac274fd30f02ae050c74f530f9d9604fc846447b8906120423d87a728051b563ae930e810f020c043801b0da90d7e16a835ea8371ca4a0d841f0949219e43380cf12da2142292c7630a4924de4b28936a86307240e3834b0815500ea0186b092b32564386542f81e20f5c0c9542d8f4e4772a15c01903f950a600b808290ef249c43b531f80ce4c7aa13c5d90af1509648688f0928325044b788f09087210c429c96f10a54c9e0789326a847083c14c53bb8ec64eeaa10c76301f6149242ac95d10a9248e4b18922a83f219c4b688caa83b0c4c14c490192ca24029dcc7632771506e35186a10e5150660c293eca82f01a404353d78abe4f5aa0ac1ff05d60caa94ac8f92512133494148f9898e131494a485f90be23e2a09c0b70199504601284a4a7db17d49f646d58daa1292a07c79106bd503620f8728a8170d2c20454098b8a15f2a03c3d9053122de4a888b6921b25bc486540580d24fd40058082a807251497f857ca803157c2dc53ff8abe1fac2f885b8a7fb1d2c3eb53fb80d64fe605c87dea7ef02e42b38128a7eb12f40348074a7e71d8c3af85bca7e31d8c3af85b2a7df0c6c3928654927b)) (q (ReplayFast.packedGroup 6 0x1dbaaccc4e509f5565eacb92a108c249baacbc46508d2499aa27c41b289d080e3018202ab2b013c26b8440ab270d2c206559181ea1492ac7c32106220462a08d41102594e9e9d3840cab1b4d94171558b8d2208fa801c0a325713f963e987d10c653f8e2a487310ed93eb62c2874b0fa93eae2d583db0fed3e9e7f18fa71f56184c7d64fe39fc6185c30c90029fc73f9430a8fe289a714942698522ab131d5419f80e91149561e348847692b7148c4ad558581163e22640c25b1901560e25884a71e855606751825b215955fe70080af1c113216127933d234d320e12c9154990309548b04c7f98fe325c6418369192131fe63f8c8506ea320263fc36f070231faabec44f08aa497a47fc59911fd23f607688fcaaf703c40ce4b4981b22d226e2c46508b2496235ac431251d03be07980ef00511ab6356847f0d6936066e28d81013a36926e2c08f015237126ddc0af012e36ea7d2cedb01223e92774c8ad06ad3596790809d1ce521ee21481e390f6078a5a6c0f900512d2e3b0875f0dc52d263a982fa967f3ba430c8f669677025c0578fc296731e04a9a87ad1296260a299c53316722d2459d8535167d2d2629e85371a712ce62998d2f1672153c69945338a662d345a4854b16952d362a8854d1ac914ce29985390a762d32490d3c3124155e630a8c5299e30e341b98cf0aaef023c7ef5575898a172427055738076553aa74c73329d155c64568970a4ff354c62a4d558086036a6a9c45b08d611b493f4b478c2618546f9495b968e256c6a985370a62356a6a9cd550a8635924adc54912b614f46a9556f8d32131c454556d82c214442d2556b8aae13144724591911621f22c5c58b091a1642ab4d2ff0b01559e2b280750b1a003cab2c12d2a3204a2ab1c7e30b4555861348078909712e44258070824b049406883750afd557e3d3857ea8db156ca36555d89e65172aadc9110afd24564358914aab3043c20081ccaaaf109c4888578aaab1f8c5ec55538626045aaa8c4bf263905f60be8128aa9f129c213554d809210d2aa5c03308ca522aa6ec4bf29b955260fc81fd2a8f1a149ac47f18fee1fc418887110ef155163978768aa871b6410d865490471e2c2d38822a7cf159c095534f80524f9c10a832a8f1f4d3c1f6478d8f1a1e3c25247e7878a1f9aaa0c65f12b154fe005801904010a5614a8183282d54f625e8588902f1e2c40b87d4aa771ccc3b755398f124f1aa9bd2af012e4002a47c04f291d54d63c087e6aa671cdc19c8381276d54c640a83d90db60a72a97c80107760fa2a96c7110e2a169c29183210fe954ae36b87f6aa530ee41f455138a5e25526a3c7310a922014a89876c9a8315043b64c578192042a62acd4118ae315432f8c529a83350433686671a7d35066a386631a81549e405833b0eda4ddc1f455258f161fd2a04c5572811548e2af84d90949237e2e184e08ce719cc41d88deaa43176c270551f8b1216442aa879b2a3b22a449f86b092bb01044ae551b9106226aa8bc22b2a2e1872a8cc3d31259545e495887eaa2b127c2c45513a6ee0f9aa88c5f10fd5543e01f8076aa1b159409647eb89b21faa243c48725fe15daa85c17f27c1542612c91b8aa0f136c0c28082aa0b06140e45503820e033aa80c8a911dd53fe47784e0a9fb1f1c2c354fb91b623caa7cd367009a53aaa7bc55b11c951ee05b947aa9eb061497554f391e61382a75d2eb05224f8c20082330599134e26984428337159c0cd53f7831a4fda471c75129d51b3636688e283bf21ec0ef418f831e020aa78c4db010553be01e8619085953b646d88e6a9d707d417b5479895e13dca43891128f153a619a876aa5f3184c97c54b9816e00eca5c94d110a211f49798122a9cf12c421354e591d2242aa71c58d0b121d2c3c68728a98702dca6154e18f26537e1ea87f2a90f00eca4354dd84da01daa6dc53f0a5610d2a13c4f1284d536607d8526a9af144c483c427120e154aa6ac4cd1151254e04189532611534e1a282f8a9a313d4a5c9331084d533e42d8914a99b285c3368acea997140434f495387ae254aa3cc5c728f1532605c812ca98f1294096879506bd53160f48028a9870594a60c55d024552fe26e8082a7ff132c9ff41898316062247fc4e50a2e13ec9c388fea97b0f543c9835ea963106ca5854b989ea52e2a5dc053065552e608280cea96f12ec3e685030b1d52d6a4a8728a9670d1408c4b4389aa2d0aa58c69b289d52be25f94ad84da01e2434c85510d1525e3a394969a63190469854ab81b61d4c06e54a98f220d82a53c5f70b194d9e26e93668d3f1a7c34e8728a94b036c06e875305ed528e3a882fca9431e6c2bb549f91b6243aa4ec5130869526e3358b789233239448c54998caa1c8c2915473899651caa4bc3470ef1525605d84eca88f008c0fe40e5a88e0be206fc0e5001e037aa1fc17b011115a62b48728a4971f343dd943f24961ca2a49c17b27c152461e8892ca8d704e4a355487895e521aa47c4d72611523627b80cea91713d4213545b82c2516aa44c6170851521e27b84268c570f543c987f88c4f18ac31354858c0e1952a41d3e30106505c025828f06555206041804b065551fe2738522a8fb1bcc31c547b8aba23b44358122a8f3155c2bc545d8aae5172a3bc43528ea109aa39c617089a51caa3ac8d7119551ce21486411196) (ReplayFast.packedGroup 6 0x27fc1e6877a95db01fc57680691f252b1e035806700d209ec13f82bb072e0fc45348a9b13aa2b1c4ff807f0346047c7bf4ac780d601a43bdc19301e2584a0ccc06b00d258143bd8ac7033227fa563ca49158e2b8c576c1a313a92b1e03789d48ef729249e8800d003e07f49a09605156a0b343bd8ac713fe06ac571825922292b8e0338ebc958f01ac034942e8ef7003400f81fd0ee7019c03487731d7639ac04d8d468ee701a48788693811a3e8224cc773162e12641a983512c0912663b98b171cee2bb4581801509321dec57186930d062b1c221934495c7288c346805b158d1dce5768b0326921dcc73b854f134e14d457a854115c603d4ad98b131502292403380692c122ad44ea837d00de46bc04b8e7096272a0439983350546067c1b383fd156a203c1f788c111320b7c1708a3301864b8c5114773a6920a8c73b8aed1606067c033937504fe0d9c1fe8ab50ee62c5c2a5854f0a6a150419d880f158e269c57a8ae307de03d42738525118256cc21d896315022c4ca748667058e288a3b9cb031cee4d241fe81cd06a61dcc3bdc77b0e8a2b8c23c853f158d1dce9a483fd156a2c0c250849100d20d4c37b92fb0ef21dcc58d8745101a2b8c2b79536a6eb4d2473b8aed1606007c00694bb162e4dd40ff94970e8e1bdcaf55375846a4dd423c8ac6a9774d2473b801f001a153c29a8541134e2bd457180f52b660b1c0ff53758a9614fc58b8a2915c54bb62a78ff58e6652ea6a3c0671de92bb66a38ff5038227544ff934905764dd45348aed25da2a6a7facd47033e2ad4b058a69076e0abcb088a2327020cdc73b8ff50ff61bdc418882b103e0fb458b8b1b163e230445e872d0f02258c9e1876b0fd219c43338ac7162611dc21d8af50b3a14f44ff81bf134d3fd651196171fea01fcb0a4ff580ce01a473e80a31fe9585e55a8a2300ce007c00696171636202c4008b17163e525c44f81ff075609fab0bd5fb15362754976961593fe06fcb09c057134d4bb603f811f25d958461639348ac170af49a453c5a78a54d2976c06b00ce01a473380a32b093e6e0358f9a9a8f29249e8938114924f440cf80672c122ad46a38a232c0a0b3419b81bf13fe27c44ea838300de0f9445e88ad27864bb42c985f52c162c7cb078b1b279a2c5c4028f02ac17227ca988a9b1636047cb03c785278d4bb69768b1f103e1b6c99dc3d90fed4bb69768a9b0f120d62976c06b07a20d9438f879104722c6c57a859d2c1d351eb048a4900ce01a41608a691a8e06fc4ff960713a9351e55a83b727a2067c4d383392c1627fc4ea838307ca22f445693c32c22351c58d92ed163e227c99d8a9aa5db0edc03588010f0254d497686c50d922a6c58983d306ca084c33f871d0ca9351e19c882b1cea4ba42fc8b17163e16146a38ae2ac23164c2d585f50b522c7c57a960f163639d458b88050a7a5792b07c8012c1b1e043f4560b82c20712b04c2cb14924f44033801f001a01a40fe9605268206f416189d513fe29a4b03c06f00fe39b2b02c9a700ae288ab01c3d106c9580629a85410a9e2bd457189a701b24b8a9a9c3e526a60b7aaffc067268209ec524537580ce007c00682c507fa4dd2209c4131f594f4615482b5056629a455a93d1144557f63e9826b076157ee035839f261957e63b687ad2bef252c4b055f58de21de24ecc66713b1549e3969526a1c31e243f4416982d24382af9c3430ea207c417d55f18f12166c3f455ef8e8e57aa3c7c3370f1e08aaaf6c34705f157ae1a3877aabd30d1c3a382f6a28f39a41b183110e220bda7fcc71d0c652bb61ca835c95bf2bb4586857515bd3e6e1e88e6882cb1c7c3f9416382c63e6c0b28ff882c705bc0b19146abcf019c0348f9b1d92024489c55e580ce01a49528f5301223feaaf1c13d1d5d2bb6af185710ae62bb2af1c9cb0ade2782473c8cf11cd39de03380692bc63cec04b8e76abc7028c0458fecabc3106c20e9590abbf204c97d481d869a20749e953df82f64f7c03a80170912020aaeec7450c6d1fb63f681870b71576e19282988fa31f4439455d78082575aaecc49d0dc5575e1378076abab136c0c29404aad70d1417a46d1809e23dc368891d090a1b2aa12c4a92ad5154e2798552a4fb50942be525ba4b649f4ae9c291291d5406a8084e0aba352ac28280dcab9f002c039542b801650aaae6c0190a12110aae5c4cb086d4fb626593ed086d572630386529087017c42180ccab8f04042df81caab8b04040e255c384d201ca0bcc0bd02f204a2ae0c2ed03f156fe0278b42ab7b0ffc1d846318c6218a439446d189ae23dc477891d11d2168c2cf81610a22022422282830c7e1b4293dc4c7098a49eaaddc33505c556e63d38699109556de26384a7290e4f54a9055b585a20efc45555b3868a036408b55b18412504630186488ca31374027865108850d6e035856b06b65042a2ac46528a91dce3a2877325f6161aa38c4bf04ea01e221ac4590092144ca3884348247156c09b8122846f155c25a8236ab5f00cc230954eab5b12cc01b8426ab5712ec24f86b70b1d10de0248436ab53020c0e5804b009a4fa2ad3c8d3128e1aaaad2c0fb0a454c1e33b9306ab4705ec4c555a1830a262aa7ec55f0be253f262bc33318ad255607689548fcb1e043f254bb866a1db2028c0512975567e3b384631a515676115959ba6de))) (q (q (ReplayFast.packedGroup 6 0x63404155fb82f657c63ef95eb802e020a2b4c56b0ad1579e24f86c2abcb136c0c29416abbf004c01381f8aba314942de55c185ce004224bc489092e1b0aaddc3c9125956e63a882f6a9034f8ca4055b18ec603ec1955583a6220712abec8eb11dd51262669448aae713d4ab9556f81e2254a28fc2ed002103e607c851e83bf00f40ef430b90020c2aa68c25b2b71518601d9460a71300eca68400980ca0022571d38915c510d62648434aac312acab75521898e5482a39c03d28e552e609894b8a5c712bc9714b03866a2c0a514c73514511fb62fa87eca8ab00cca2a553b88b255f26e2c46d1b8932161b38c84a67b094c99e4c8384b6320a6a0c7311a81506601d941893030b3c4c05375897e4dd258bc3cd162d2556295895493ab0cd44ea55398776583a870c3c121c154be33195b0aa171cccadd55098966560aa77c4bd2ac1535e25894eea9ab0cd4a9d54c3878254e214ac4dd052900d625b803492eb05fc4ba496d8cc625b2422c4b1108a10a2a5dc4bd2a1d527625e95d68b770e8c2dd4827904e4f325a4c3451691524607a93b8a73b1d8c9ce53938e864e4a072c0e50021513e2b2944ea7ff11349ff45a18aae1682a3cc5c52ac5147e07a851f2ba1514e278844b2b5950ee3a88632a85f010cae044378986115421b5427a7aa1382a06c14928f14f460bf93ad8ace04a29bac27500ed4dae1eb8298a6b718b40fe534986a61de249ec64112794d062579426a63313cc2bc530d88924bf297cc129092a020a366c4cd0d994b8e278945ca2eb03540145147894a421620e940c9fc7003c00987df0316531a7edc13129853f1e13986c29f4b1d143ba4f9b8b561fd27bfc5672a15077e0ef84289e3f041ca6b4ee989ce1482735c55729a92c7e20b92f89637116c9ff4b17837a564a589c39f29212c0e4ea936529d108de2e1956f121608da57ac0b9024d014e20d805328a52bb6264949c95c71fdc9a883cf07590c2e3c0830b2a5d2b1e3c287ac956b1cf41704a238e7a0dc451149ff8e6a27fa554c06b00ce2a6e74f943a92ab16644aa4a8180ce01a478c80911fad29a63a980d929a52926397866d14670cf43b54a298716288e0ee82de93ff1aa43c283790f5527c619f8fe2934f0f04af848c7835654a23bdc0eb0215128e103822a87cf1ce4170430b918e1eaa13fc68f263106669a481990946124400f800d054609fc511877b0d8607f437a86f306160d9c3e987cf0eea2c5c19e89a7156a0b34a988b1f07762014af283e7118222f444c93c313e24eb454d90e10b2617e49f28b0293e30cf45408a3313ab1ccc16f49a79492019c1fe83a30c0228cc4ea8b0300de06cc75d430b801a007c0fe8a49144601ac0338069261a2a6c1858ab50b762a0451983711f4a45d2185c06b261a2a6c006801f03fa2924511806700d20f741b582cd235e0c2ca988fa5163e28cc40295e9162d1dee0cc806b04d6099c3bd8b1b0dea1bcc37482c9156a269c185836f07022a6c8a38a8086170c2c8d749a79002202c58f8b170eea1df438883110fe51dee35e81988b770d0424cc74d05ed0d76414834d25f50c2e03380691fb6024478f427f858e0664251849100d6019c03486c314920b2c55a827f261a2a6c1b582e5a35e3bbc0488fb084ff1244251819905962ad43618e75162e0cec1608a69076e1bd437482e504fe0a8c1b387d30f7a0f9445e93c310e6222c1ae8b030bf2164c24c818713fe01fc0bb830b05111266035829d06ca2c7c54d880521c10d7640795e50a6a153c57a89a72c022c4a172c27f0332128c24882c70d86292437a82cb2bce2ad417287d3221e180458185d515510b96035930d15360dac882427f859609fc55a4199893206641728ab506ba06ac0da89ff134e03c42dd435d93e20d7424c81990ef60b1c00f800d040243c24f8c49903320b9455a8fc7055e29a43bd960b003e0034524820127a24d021aec49903320b9455a806703aa0d7413d95ff056a29221aec19906ba0b1c524477380fe3e4a1aec49906b90b963bd801f001a0b9452482010ee60d761ae89f11413027c88a49f186ba019c0348ae3012639ea1aec06700d2096457180931cd90b963bd835d06ce01a49cf8a691502019c16283a5072e09ec58d8a9b03aa1e141de82e51dd22252172cb1b0e722754250849105be0b9419a935b162e163c3478a2886bb019c1ae8a9b13e20b1413e49f19502019c00f800d149208041b8889fa2aa5424777477b80d20d0c3bd8ab5273e29a444f8aed13fe0f341658408913f0e8452493d105964e023bdc0670ef629240f582c704f51dee4ea827f00de2b8a13fc1b113a9066624c8a2303321dec55a82b7066e28244ff89f1035609fc44f8b1b158e0d9c1cd83e51536275445e8785023e22b49e34ac783321dec55a889f1636019c0348ac715363e6c534807f143d2b1e0d5806b06de2b1c842489f835601acafd83a715364dac4ea427f893206643bd8ab5141227fc0d589f114460cdc15b8067003e003454081ff2c0a09fc1b383e5118222f445f8899115a252c44f8b1f1a8e0b843998739162e2c6c1a995de9a8f030c089489f913e2a6c1b39539158f047c4ea489f86ce227c1cf8b1f1636275439c878110020b843d6856d26b5282624c8a092c0a03c408c477b944601ac033801f001a01a456381ff074209f415d8a6915da) (ReplayFast.packedGroup 6 0x5194123919d0962476c71088d50526041c8ac861900090ba6a09894d00ca00049fa904f05d2262c849917111ce156cb208912a2e34fd48ee919d0ab612c48ed84f122e2234446a92ff052600cc8cd91af234f050caaf519b89ba020c0228085052a382c70491592902088c1fd95c500bd42d627890b485d3413ca098001030a424c174964109010ba6a098001129a413c0b0909323b64fd40c291dd09e2507c2ad84dd0962047481c807304f245c446892ff1c1638248ef82e90b8252828b8c4b128a9424e827894d000209bc8d784b123b6424c278855b02861e9c85ad55b2919424e9fa91dca09f00048f14e25899a5312710c03b291525ce083813d019d25360008ef4922712c420b916b2462486c97e96551195239e8c192ad2c7e48a2240c4b1082e48ac8b59231099a1202472c4db030a0222000c46100011b3eb37891528d9048648986ac8003504cb3284a7082e00cc8d380af00020484005804125f2541c8b884c50d9e2394a32966d259d239612388e5217658c484948e5ac5613142538417298a58da367c417216a48dc8b6848180ca157434c88e68243469c0578001094e105c9ef93f529fe4fd49ef91a7015e0004253841709b60614ad09507031e579400b804d0506120409094550baa233c47984e1098e130c9114121882e129c141848108e200cc91e8e23216e3884949869902424c742468073048e211430c916f28061fb437f4481a16a48dc919921d00ca156c26386992ac2239447788d9129a1384aa686cf0b7e4efa000c4a709ba0004005803f2a0e468c8cf85c92066241c28885132c92466a000c48112e6467c0009678920f041c4834973a7ea4f7c26e84a7247248d47138e252172515427885d50ab6234497f966f0aee413c3cd87a705d2482a240d3f5094e5684238919f2cf2515427885d511a2233c97f88f3244a4c7424689730901489625385071a4a17d4240c4e10902130c2bb87a1244959e69fa91a08243019401984170a0e413427a81072a9602dc60a88cb11a222a442b8121019d469e05791a685d30a54042948126220ba41fd80df07564c541b2567791964bf28b8c41722e248fc85c92fd0c321a6446588452ac2091ca329238aceb521c488966eace705844c552f98016003c0bd92f8ace3020c00b80db06820712b37c55b09ee04f42bc54ffa59e53fcb36c4a7082e237c00088ef216a558491b54ffa46a42e491f85d52ac253fa967d23324724b3c85b923d0b9201942ae9332a9ff131ca7f554fa7aa553ab35c94109c109be1378072a9e716fca7956698ec61d7c2db5667810a0a5426e82d306825202b32c0af1dd9239e47392fcacc71e9c0a1857c884b24bc30e400189e2175425384172aea23c446684252a9e0004a1248df898a237ab30c8190539597e0bd87deacbb23ccaba565b8b923bdab2cca6905f21d342c5564f841e08f2a1ec3cb0815504eb2781e1a87a4672003c03302060b740a3800703c1250e09a810305ba504a359c4b10852250c35941df80922bb2003c0070199001611181df000a017ab2bc10902064192b2ac699099622a2472c69909962392a46c4af28a94cc6a4393312919594e41b840eaca30f3c3fb564f815e59360569102a713144c9c4564b829e2ed2ab4d56911a15926220864b888a192c23c564788f2110a306c1d10c1955860329560921b192c22246a78d321ac2212c485119a243421286a70aed591649c8966ac170194b05564392a224d44b65641a3ca4564b1fc6992c5d58f620d846eac7718fc3f086e2ac7306344c55389820a241a091c0b702624e22001c00325e6048aab0c55b2ac14cce99984e0ac6f23bcaba55db8642576ab1ac8d3128e1ab2a3dc06528f558ce1c08b02ac631864b11562f807a18641268844ac5b0b4c16b81feac571a648d45365a6ca542a483c03b09ea241ab14c4c709864a62a44c03d2911589e18f8196ac4b03c419556238d322112ab9d57527aa55cab10c3d10531494e26b9252a91b04dc0198103016e5232987c251261d57ae26d818d2bd604baa8ed39d0051252634c951c917322e44a45333aac223ba0fdc22f03f53f6e2b2858e8c9b1934999486782063f6c09880b710cd58264a386b2a547119495154c988ca4a72a62c0652c114dae4c5936b291d513e25e944ea11b23ac49f4a578aca5322431c86314ae05140a9908c94af218c52b9014a88f07dca625439801e511a74fc06d1d3e50e2b0fc14b02ae44eab0ec25522b121262598037028258744248070831f012c0c7561d8ab605042be561b8ebe1d8c0c285bcaa7f010cb0d80112a7e080411682332c2e0b5ca40561b85a60baca41d483064a254e0268952ac33013c4c5818112a5494e3b08763009e1112874c17b02554316862813f02ae43a2862d0c50282494aa34c4bb2b561b0a892d12502ae054c80d5125a24a0544810492d898e178427040bf82f64fe42b287df0256005c05f961706be24b4a34484d896600dc8dd91f12086054427a8071109a109ab0bc28f03060202a0fd487283e51b2967c4c7098a4b3ab0ac3fd080e46f2b09d487109a00d28a7c5c30bb6453ab08c4c709c1583e265954cac171314b04c55d115158162328467253d4ffe02493feab8308ccae05293898e130c94956018ab6155c86a4d5585b20b5409640f781ee03c46aa45d18ba2179496855ff89b6)) (q (ReplayFast.packedGroup 6 0x1efc3e845d18bba1742873c5df254d1c6638c934c99071254244944d27fa1632640cc83190102ee28080bb01b9430e861813f02ae439a861d0c302824942848d1292186052c848419b833604b29efc4f509e241ea640cc81237108ce27b84f5257d08b6119822d06554efe12a91b6a5f3521c46892ff10ae13dca0f80b72cde0584ae380cea58b0244046901ea317493412a918aa54758748d7523da69e086419551d9820e13d459b51899f6209547d05185a31223ac8c2518991d63efa038c13f00e13fb61358fec8fb31d043ec5187897652dc2c787bb2969461604891e2a1b713442ae816f2ac53fb63e994689c1716944a0892c9687029c5a14c93a92e1de43a181fe968702447cb4b1f8e2e1de252bc2d305ae07e250fd56f0105253e97d87790e8a163a4a6c0432c5a00640259414922f4fec52b95191fb5244e169891291d7027c05181652215212e3d183e107251b36036808b143d0596366816510931184b0247f1859a101c37c41658fe21bbc0b2481182ae04fc86946cb8d322c7a05fd5fb091202fa0b2c1650d951fc6ae292250d9a20443f880370966184c21488cb11ae028c9ff91d08f1f0eec3c748118d3200dc25984172b42262c0bd87f10c26461a3f8c0a323c11b360b286f70d97028c8f341658d96028c0b296048d97059405186cb0d9a4894148948f2bca4bac0b087f123c2184c042930511a6251c7058e090d5a4efca7547f188e600dc259894d0852234c465894711d21a9408d894d1942211435682c9090612146908801101a168c8ef46cd814647940b280a30d9600dcb11861323c11b2e0519225048e096436580851c16456470494ea8d9705943fd86a50df116963d186a68a3f1b1437c4487867a56720b2c51f02ca48942d28487268a111cadf87f08b4b4d14ad086ca8a3f1bb40b285a50a3e20443d092252b42262ca47817b052258d42e288490146436a28fc1650b4a584c36682350f42489401b84b300c2105c34c9623247a1a9c30780a3127e58dc8d78e6b0a3e41a2408d1d923ca3fb48f845a582ca169405191da8d9b059491286cd10221bb4425484d8c321aca425c7a128a64622408c7a1006e12cc03084170d32588c3538619109624fc4a381411cd623dc8c29521124e4262366c16504b2169405191808b4b1e8401b84b30bae13c4a73806f2ad10b9e232844f251905960b28447244a0b9cadf934485cf059422392250966105c17386cb268a1fc43f184d71316523c027920b08861a64266816102f60a0c288863f28921b344a78b431236173c2d247f188c24a8a365c46129910b9ead0934482cb1bb417387fb244a00dc25986cb0852588c42288d3119e120c4a388f302ca4b14b1791e482cb56840b246cbab8a4894aaf823505ce183c3fd9637109a11c464993eb11f200dc2598699014646bc3d193df10961ac449f894511d6245c97c87e30d9618fc34a8765292e1fc4408837f19d14be695392f920d14fae1fe93eaa5f34fe428f90d525f246ba649c7fb057a0a3c16180110fee324ca4b8ca9100a3292426d225006e135c929898b291e05ec0c182bd051a0044a9f82d3290257044268699014646bc9ef92f9202158feabe9448ac6f08d4a8395e5057a50aaaafc6ed2abd4b1695992c50bc251529eac92d27aa3882aafc2e72b8a00dcb1186192abd05960b291faac6b028c9595617863e196a8c2c0a323090b9e37682e72b8b028c8f242e7ab8a0b9c05191dc85cf1a6411a825b048e1fec912803709660b9c0b288f92c2e10a446988cf123a23ccb15944905060b341fe91af2c5f173c2705617848e096c11a82e7244a1fec0b284710c1e50acb0b87f72c561f8c0378bbeac57028c8ef41658be60592173c699244a00dc259841709ae5684afd82e70c1e461e21488cb0146461a173d25309ae0044169961905ce028c8d75189814646220b2d5070b6a06142af84db2bca012c29285b9051e0592ae2c2592abf028c8ac46af8c321aba9d4c897275153fe2338465089e4a3a267c4cf1151121e2668486a9a31e8435340d391a2215c06954a18ea2534a243c7a10d3212cc03084170b8a155c7358487127e1084355545fa8be521aa45c5490edd1aae34c86aaa8c31864309915ea8ab1abc24184e0a8a71864b1a92fca7bf1e8c0a8884aa77f1e8c13191ae8a3f098c28f52f98f4604fc42552cf839a03c40e452ad8d324fba7f6c4c308ba12cc2ea942728a515a62b4812e9fd73fac7f6844b1fd13fae22e84491fd548f60ab94d0a46b477427891daa44b028c911c08b1f69482e0278440a33715942c64001a336028c000519ba33a02840005129827e04cc8945187a3be3894852517189ee155caaf50e98aca43a2868c4c92989424e04f913ea09f107c0e88028929b1864309918692431fa449085e890bf042c42f959892270d04195400584964582000c417282600040028447129a0ba44899597268a4a8c258804f09ae5684221948f0d3218fc14194c90d9a2d0e23290d0922700142238001268a013c5a1960491cf156ca3046cd80ca1574366426f808209ba240d48f04364daa002c0050002504c4a690a505d34be49ef40058002504c4a682e90016010401f9507209e001424084b1082e479481c91db0d323884b1788cb1c4a4612002d04f129a0ba4005803f008200ac00084dd010640e40b0941f23ba) (q (ReplayFast.packedGroup 6 0x58ca16bd32305ad586e39f961cabd70f04af552b5895a4ad2a71c00b2889531e26d961aa83312bca0c534181f659f26f2cddf1bc939467098e50846f12a411b4d3180d6531a368c4cd0da1210e0178842893f127ca7141df88b2077a001c5d909e212bc2ad93412aae000c48544578a26115c698531989e64c64a678972a63312a42ea9318aa7b157ca9e56898b3246d22a9c5c10aa55a1e26e8085052a5202ab1c4592ac5595620c9654a67b4cf48dc5685812e46bab41c461296d5a0605791aeaa3f13bca8f53078db24c1ab3fc1c703920d2c08b567d8b5251fa980c7a10f4e46f297cc03b25f100161298004806b054c9808034acf7023c7bc5679a92e036ab36c253233159761079481052d596636d83d90fe5593e047904ca323092c1299190ac8359048e55649ab623c942798e8aab6313d42788e92a4e30b04a11521187ae56c283bd2c124e213dc83b504ba42248cc27b904aac870c7439385229dd70afc1a4943c967f3bac59f564184b2094c8b35637a3963c141268edcabff3bac8e586151db93bae30986171dd51b7e160964e8c131b7c10d8608a94f1f1ca535425abfe0634a12804d2c42505a987c699096a4c3aa7ec4bb29f958d6170815b10de2272b19c8330d0a1dda41ac8350ef158c64059632ac5b069ca94561d8666032417156198eb2180cb21425584aa093c125917284ab482412a91669bab05046ea5573a4123c540478fd2aaa7129cab940f381e203cc04152bd9e323a2409e8ea6a54b4af496085c325494626951809123114af62e285cf25354a769f292c7253a176c95e53bb864a554a464cf1b0ece3c5a3f5c55f0fd64eec4645613a6120f5c04155eb8f120d5aae6c4d72c31572e3a28778ab8f377c71c55c5879e56fe1e48798aac3124c9844e138146384aa17c04f09ae110a709d42f1c2652bcabf554b807e4c7c16c553f815e364a16cc7170e4e0b4c16c850501c5547616a82d304d20ff41d454899272226aa17c31b06320c3c18e94b48d831b0431d42d78e4a1c5c16b82d304ca010452b86330401377e0568dde94af0994020823514ad50b623084551c6550962b395ea8d031a0422253ff8e722b1a6aac5651aa94cc606e834501c54ad625b84b324c1482e230846b08d249b2849c04f09ae106c0349092a1fb54fc76e5093a4165734a8e46098c1219522e3d2af0b8e4ad2840c1491e49247e258891e8d4f17542704123a7fe048c01f94dd020a4454998845527fe048c01f95c3263e04142559425285a420484987a70d4e095c8785093a246424c87a5081a63e50b42558419127e251cab088f711be43f49fb90812126421a87ed0fd212644c2a16d12f212643eaa12d46f27ff0414998938981463af2998c105221525064a085a4a2730914ae4850903f944160218263046a0bb48825111892a163a882c0e3004650ba082c0ad1d92048c01f94dd23c651bc0824ec9815a50b259ec03f2b851736259948882473b248838b3d1d92048c2e690f10092129ca3991150de6444a091cb3d1d921734091845521e2441c849c4ab09961064a5b92fd048e095c46588cf220a23cca7784e1221e170c03995612222002caff90829e7712a4a1288f111bd3b260568b3d8b9a4cc2359c8d710a11736a37812281a7034c21341239d921acc0918f4108b63a3c76381030c8210bc362811308ee3cec59e86530e461c4c790850b23b1048e76486b30de63c84a848f21089e3a3c7638f3b02461732767c3452cb11ace3598ec91d9e424c9ff88d9119a027c259901f2a9644e2359cecf1d9223ac37986b29d9f027c8968ec9ab7e028c9c480ad0892129c76793ff11b223347645389815a56fc05184490d8a129c9c455c192c621d2adfc0ad01463b0a9c4c6f7271144a625d9128aa4312a4a90559d895654844a094d091b7115446d81de9637012458d484b828e0b7412b87a3109555be265851303be1f8c46e891b0b3d4cc608291c12ade4cc401f94dd23c54cc6885959d089e52bc83692ab2662503486c89272561567625e94ad23c555be885942d813e3bd2359d141013e3d0a082d1592382186401e81050d3210bc9a2956f007e4c7cae191af04ae50b4359556f91d63bd2ab1c4190aae53b40ef54d1896a5342aafd30528ea4ffa355c7a10d553f8e25e8069288a15947f146738c82116c11386150ce6572a425c84b117322e4356553f84ae3c52082c10522152cbe19e822a820b54fc8e0810523b5001e97e88d110ae18642588257000d041681c842f08e212c4a9d8113020a13d40918b370a0e1734a7791af028e2cba2e6c42f0b9a249c756553f813e23ac896491f897212ac790486b90d6247a46dc8db2cb954668ab82591de153ae51a81db1495539e07a8526a993096c12c9172a52f46b412a9156a50f4a5c95b844d250d4a5e224845f252d063e26d818ea96f00f4b184d879b0e361419554b59b22363c195493d8c2e24f2a44c4a7095e3cf2764ce811c423b222e6c5cd1d8d4e267698e8129123b222e6ce8f1e563cfc79d85cd271152269ea8ed4a82b131c2628f62a7f73c6c09a8ece997f32fc61886671981078ea44861703c54f6e09c90be9cc7507c8204e619cc2398c1954c8399064f6ca2653bfa77e457a9a6c17b03894a9e20385f70399402e805813f02ae4052928c1db0cda2602894c7d323351f462d485228f7f) (ReplayFast.packedGroup 6 0x124c060917508f2073c489876106af30c462a40c1868a045a00fc2f90e2a0302006c60f002a003400f82c903f90056534834505a655acadc82f72bd216ec3878357002a007c24884a10332163c32a82cb0c162aa416183f5043e4c4232aca690b760d5c24884a10b1e0d14adc819905ee1c54af482cb14d2182c55481c31cee2864336866f16122ba4566852b2d522bea305c9dd0cda26d21abc34505ee1c4c387956b01aa035c2dd95e92b7219742b582d31666244c1fb83cd079e0f2c093860b048e30bc1ab86550dd201cc44f8c812bfe34521abc24700e6313c1ab8d1117b635cc6ba8d7706ee1ff48de435798ce199c6218b75187231ac636878506ee082c364835698cf344c6bd8c6917ba337c6bc878506ee1b241048356989f34648de8c4f0cc6197c5bc8c4717ea01bc08f8ea6989f313c3368c710ffa31ca627cbe318de01bc0ec8eda986330c4330866f0cd631ba618cc310cca19a46344c3198ce19c46b94c2f868a1974120460b868a1974120956b01aa0f3409383f507960d1417b871301ae16ecaf495b90cba29a461786570caa4a5420d80d705921ba4039860b22ea10fc6278cc1186219c46504c4f8cba57fc87b808d1f4d30be1fa865d059201cc65f8c4f18f230bc8dc861521ea3b6c0999094985f51a474f86011e2e3c6476085d9185d31e65c6865f17152cce1a282f70e1e55ac06a80d72bd256e4169831f1a7257ac10b8b3300a21974630c47724fd2cceab580d7068a56e4af480d514d215ac2dd82f71a7257ac10b82c900e60c7c3888d4d16663184627cc770cbe19b46274c7799922e341bd8c8e98c30b2463081c30b16101c8de91af185e176c2f0924c985f30bc3368cb898c30b2432e9593106e1bd42c591b90c2a43d48bb8edb029a5a8a599c2c31a32227c3748b330dea564a599c101038606f42c58407010246f43f98d49166631e433686631af92cce8de865d1ada2ccc46487670cbe31848c54b3396661ffc63b4d6d8cc6076463091769a9335246b4cbe30cc62de26a4c65d1a9135665d38bad10062ec268ccd1906f20e3c5b6866d1759346668c837716f619b45f44d199a32198c6244d4d85860b2408c81c3037a101c0408cbf1a9a345663a838f06ee34526a6ccbf0cba46f444f86e90fe635246bd8d790ffe35a26a4d1891191066e0cd812698eb2f7c5d483791711085e10b8c749a730b2c20d865d08e6354ca668ac89a6f0de444f4d29868a0b4c20d805122e933562ba857315c131d610e917498c71e9cb4a4c618aea15cc6ac4c519eae46149394c4f96ee30cc1c78c709673162c6278c510cd2199c5dd8cd51a9e34a469c8ca51a9a15cc1e286c90e6e2ce2628cc6118a23522630c671198e2f8c6b684df00de06cc7634c51977234dc6518573036601bc7654c4f98c6313c5bb8c3318e24c9c6304c4f8cca30dc6288b6f18b2316c6168c4f078a1b242b8872d16730e3c59c4c63986a2de463a8c63264f0e3c03781b31d8115ae993856aad5f096c3d38b8e9bd737ac6c48da9029e36626f5d6af1c5e052c6f556af829a055c6f14e799e1a025473c456bad5e0f242b593e11cd115ae24a849b091a15aab59d1750926126c04193e1179f022c7c64b5996b22f3c5e5859d17b12f3e2cd8599179d2d665ad8b590b2e2d92b58c08b1fad0a36026828d01015abe1a283c905f21c441af564fac9e3df2b56c08f1eed3f0e7e18d659aca55de05495769f873c1490780911f855aae0268080897312d425c8f24ad5310ec29256a78cfa1bf2b52c7a702aa13dc5e356a3970e2e3c2b78b84ad430d14088569fa88e56e2b47cf17248a23ac8dc517581ae45d2af5c2112d1d223645695ea86af0ef4154828b06ae22bc446533389564cca4b9c02f09e625ca2d0c5110b415a7636d8298ad3713dcaab569980825112b4bc4b308515a568d7969501463c52b4ac8eb1ddd5a4e760809b1ce15a460f592108ef714f43bd568f841a00a2a8ac20f053d4be609e92f8a11717dc3e3858a9f17123ca8a41699316020c025852682c7058c84581691f155a361a6894ea1eb449c30a90f4ad1716a4a6c484d807a2132ab1c4c92ac549b6388926cacfb1c8c3898504a26703c487fc5ab032d43de87b90ff0c2e44ca87bc6130c2a43da936c71d0c753716a7f8dc524d9182e10b860b03a559d63378d3183b6457a2b5ce6906be02e42b58d30a28f0c7c188823aa16b12bc85a46b78f761adc3e69146ab830f34205546d83be527caae45a1a8da21ac2d05319816e156c0179318aae302dc09d80ceaa8702dc01d8139266a56b2a87c61911cd4e8e25f82752a1d4afeab893c6a54b19b40ed9630a4230d0c24c47af841e4842382c7af0e0a1eca1f7c0ed0a6a05ccae0876c87d719ecaa142ff87de0bfc1f54ce3903659625f3cb7d0cd22f9a65eccbd23721e849264cbd8f461e9495f4cb588b2144c6714cb38e664e8ca744c078b264f949524bfd97fa32cc5ff859d19792ff665a8bfd0b2e301a65ac5990b3632d2b37c2230452457a99ec14d028a4152367c4af0d9d3216642933ca94f12eca5353ff86ea4ffab16c3392c591aae25a86aa820b067c082555388ba554a868c41921a158ce257966ea89f12bcb3a464d845e193246fc4a911bd453e035944e90cf00bc43345dd8bba453aae6d2532b99239e25788e6aa7b17cca9e561d869a))))) (q (q (q (ReplayFast.packedGroup 6 0x182c540900b02a64f6a540c60b25792796a37931d2ad5066e164819a916f01ac033860b20aa42fc09c8f1883371284248806b00ce01a42b58a69116e163c0cd8a9b03862b7c9128f18916f0d1453483930942124403580671872162454d84070fb61ab6379847887270e4c35689c70596016c4da46ad8726128424880670ad629a416486ad0386101c2c488b7152e2ccc52246ad85920e4c035806700d200342b583450c9e30040cd86ad093122de45b91af237a176c54048b780ce01a473b88b713ca050ca9b85e11e79279603580671d5a175475848b780d601a409f81572b0a17848754487840e121a366c207165e0cf4398959a87270d141c981188d5b51bc16186ed0d5a1b34051809f291e44dc09191428d5b1954a478ec90b6f3b4c0918ec4811b444c77e808d1f790e4e4f283450b6e0be42b582f728de00341fa81bd15ea0e4c356828d28de2a92356ce1112250e4e203949707ea0bdc16582c90726039434a81cf0ec2244a1c9c6f3080e183c1c98f0320060594051926a87271bb437983f505860f7416d8b430726472cacb9509006e489421496ab119e244c73088f31cb624b472943938f46096c0b286ad128a22dc1c9813f0146431a5a1cef5296a0a34566c0971cd927962db834505ee51bc16194b307ea06f48d780970146366473896ab1225193e8d78b432d2516de3a88c610182035c164807305e60b2c006856b0b6e193c78d924f13ca2c5c37a9695237127968af8af52182050462793bf18d1193e2db870f0e8e1d4406082c90e221c5416583450dee1bcc3768695023246bc8de8b1701ae01cc0e183f512261fccb47864f042e0a342f09591159a274a2dbc70f0e9a1d1c3a88c610182035c164807314d20bcc06a87110e2a0b2c006856b068a0b4c4f28c431226294c54d8c33038606f420386ed0d2a193c3f982172b2216dc8728c0717fa0ddc54c4a5395ea04b40de8a5313c130ce387874d0ea2318406082f3001a15ac53480d705920b2c03989e51886244c54d81bd051a30ca4f2c9e518da31a463586f3277e3c9a630ca690e9a0d146304c6d98ea10846334c6ba396532487e4c6980b62d9a633cb85174a0de45e34c619872162a62acb3f1e4d313e5b78bb703b22e0a622d20b10924992619cc33188a025c7ff4c45988a050c04b8fd8988b025c7c74c33a35e4aa40a190d6985f3b3c0e18114980330049fd8eb498033004860814b211d300609f8133224d2f9e8659249027e3c9a5dccbb9248e46e25dcc7a50f4649d25b6c25b23952ce65d98bbd0ade2ed2568d36f165d2a969128efc801b1974af7800c94a712544a949e5977a2e8c1bc8b8293c30f340c9400d8cba11e400649b9a59a4b047a990e302865aba464c5b716b246d20cdc9b914a62a941bb89e0802b101ca59400d87ee0054a37856b05860b240cd82cb14d227943f0800d11921fec203882d167128665dc86650ce22dda006cc01002a29a432e83f7001a181c3b083450ea20be40fb81e90592066c165856b143127961fb8015001a1d44a37834505f207dc0f4856b0592066c165865d14d22f9c3b086071866279450cc119080e28646948c2f2271286632e8491094239dc2c4876714324d848de867113722b424f2c31f079a0f3c4f28b6c98671d8410e891318030fd4ac74be797ce2084464c8c90cca19c46198b7716663112464cc01189e23245dccb6f0cce2ee2627ccef0cce30f2600cc2d0cce328a464c65d06ee46f403788c897cf2f9c6008cf3166632a2600c6650ce231ca5f3cbe7177d1f9e2c7860089db13b43cc87288a131ae431943f7838652ca006c56b002a0b0c164819b0596003453482d32856030406b81fd28de073c6188c4f07ee070c41b958f2b250fde1648c55100614245d48cf7191a0fdc2a0806f1ea51426401865d0f1230045ba8b9917860cf433387310a821db45ed895f0a124f0c36287e698030b241fb8b17237a020457a837718f6300408f807f1f210fde20383f7105a162c6f54c55996e341c5998bd0989f345c6628b3317c130c63af83cf12252db606a904f22ea106c32b4659887e015496c865883370b0c0cd42e587961d8410d89128337003400a865d0ad629a41a2946f05922db43a8819b191e2eb40378bad19f630e46188d0b0ae23be20cdc3450ad6005400682c916da1d4417c80d528de197453482e5149e2e346578c7d14a2511c61c8c31197215c46218c4f009a31540de81938336064a62acb8d15ea300c08f807f1f19313e3a882f9171a310c48987191c5a37ac63b840726d9310e1e683f515ea2a6a617c6e90c6511d65dd8b790cd22f8a172c015059651bc1728b331776016c5bc42e58ad6005400682c916da1d44a37865d185e0b9423a4c319862162a61cc1c302310b96a4782e506f22fa4618c82d26da1ae47fc4c2f802a51bc5994b6d9a263304a378bdd16670ddc0378eee801b0b2c0064b098b6e46148488b0917fa096c8d64b09a36a052c8984afb8d9a195677a8ebd013639b2006c00d2965182e30586551cfe050c749465582764dfa305c1512015003600a83f5001a183c1a282c90c16195408b4ae995d22db45bd837916cd2ba62db90e517fa0e3c1bb8c48959b16dc8d791b5012e2ff40378e7095532dbc3368bba8cab50ac32e80d703fa073c48987630ec21114630460b802a0b24a1583f50cba) (ReplayFast.packedGroup 6 0x346620781c31a32525c69c8be917da2e745eb8d17100601fc96395e51ff534e6a4b8d3717b22e5c5ea807f0ffa3fec83b96672aa21bfa69bc56f258234a640487ff17d534665b28b6316b61ffc2b792c09a2f2f5c5b1859b17d90c0e5d3830317ad34561a282d304a20c8c689d3e9023128666778aa888eb286423a4d1196c201fc5cd4cef99de19bca4d4cef97ba19c45ba4cdfaad63316020807498f309441e6856b18f212340954099998a337c04c809d227d337e7f880b11f3d31be8d79197016231ba662d1211f9e026c9164cbf8cba195c1ab4c818386594a63ec76912fe4382554caa9176d31ee5ea8bd10cda2dca63cc88f0ad609441e6812b092a049c00b8089001e003463bc075264931d602080728d5b0d1461c86ac98e712248884c7198e215c42b98d5e98e3355c2ba8d6a85e70bcc06a80d705a645d4827849b093a578427646ad8d5a52ca637d197235e02747cb4c619d9e55ac9f389b9003e182c03b81e70052124c24d85b88d5b09441e6888f001a15ac3568ecf2ad63184020807509121234a0b812b18d731ac6368c71286631bc04e906698e33f5c04e91ae98df50cc09d809d21a531b68cb904d027642da635cc6918d602748cb815502864022635d4331eee04f47c24c69a35e05540a1901098c33b3c11881270256005c24a943f188631840ab81532d5a465a630ce8502aa3bba621cef91886023c8cb81512099310e7be81511fad301e8cb904d02a23c32356c251079a223c006856b068a2bd43568a81180e30cc8cb90b7027e3c32619c0a1185f02bc79e4c07a6521224a0b8b4396862f3e04a80af1fdd2d0e7e5809724512a0654093290912505c5848143162e42cc04b8f82962f02540578f8896135a048cb4a8195025a040ab8143015e3ab2540d19702ae050c75249e598ba15d463249cb8a82202496049b9891212342dc4891a1ca46d2356ca69289a505c98f932484a30d14006840912261c3c17c856b037a2bd40e1840b186229a43568251232e224498f80a11b31224644896851b7d094638782f904a2374c0578dda84a359a409f8143137209444488e23012a371a128c763263e162c3e38db11b2a09f41288bfc937336b498f8e5c8d5b59a43b186ac911f30c4006856b14d20d141e5943d0812244c0e181bd0ec61c3cb3482f915ea0a5c44786ad11232d0caa880011c5639040a18dd8911f20b42c5487dacd21d8c5ac84c19b5a02847134491852e52fc14c439387960864489400d872600341fb84c109211ab65ac8e0e898329a41a282c905962f3c23c84c10d0e162ca158498892303041c983f7001a122c2488a69068a45d435682f728de073c260858b097620b43eb871907ea0462356c6ad05922f3a356c3f714d21d342c5800d0726130635684c0803f0d1406a801e8c9f301c94e4591837a2782006c00d0c9d100e4ee89cb1ced0c0e1bc8b8683372fa45c78b9d03b2121a006c00d0b7629a41a2856b03360b2437b8c390b161bb437982f70e2257a44f2840302320fd43f983030b222eb45f48d37171916462c888090bc3200c5f64591a37a319c2a089b886072e9c5eb8d37170d05ae3fe8bd8802b26f410389b6801b29a42b5800d0336100c4f28a81002a2c5ca4b83f702d62744164859106062e1a2c8c2c903aa17842a085908bc32e34181d0a121561bccac0416b87ee2a0400a9497033621f40b58bd50bc229a42b5819b15020054a4b83f713a22c5c43e816b16c20efc5ea81ad03aa0034151834505920b0c1658b8d17362de41bc807f040e2fa4144888f1122220443b822b060604640bb83f50b26166ca928bea90fb2a04534856b03360054a4b83f713a22c5c0ea800d178a16465ab83bf05460b0c1658b9516e2081c03f8b2f0b220a222f0d1bd0bc246ba0b5ca690ad6066c5408015292e0fdc4e88b170a822d6c1df852f17961d8c4e5875505a20d1406082f3106a075406a80d7001a0a8c169811907ea08b44898b73040a073c19e8b2f005221f410c888b11422e5c0b5828893a32e945d68541174d272e4e5854113a120d64e695e1139e14bc29589df106a274a540c393001a2a0434391ec95030b4c00680c129660fd458480d705922a02584c2351cb208b2540cc331c1a244a201c56b068a2a042018af495030d1408a834505f21d44387956b0ad60b4c1fa81bd045a0b24600419b8336193e23c839284633b3c305419b8592066c1c9856b14d20d1411886f30d0e1bdc58b8bcf18022a0461780d701aa193c0e183f50b1611c43a684990fae014c38c464f85922f3c2b5823107261a1c37b8b1718022a0437982c314d2564c1e783f70b1651343a687d7282e1c7c2b185b904722c243278c4317fa3acc09a8ecc989f052c09f90869887560409a8ebc985f0d146174c0195ea049ca1c956a979f51bc03980d72ad52a061a2856b0dee2c5c60083930d0e1bb4379823105922a6c30583f501ae244c1468c33088e2a045e791bd1e3246e48d78f1d113e56725e7d3850286399c04b8eac9503430c64090c51502055c09f8bce9503111c8de8a812b3a46ba619c1cf03f9300638782f705f251bc57a8b43968630046ea8e2e9803055c09f8ddc96870c9c1918da91b0e050c6cc4aa58916126c2c44231859215ac534834505a608d4908956b05ee30e406b870f0b1601cc6218230950338b414696b08c17)) (q (ReplayFast.packedGroup 6 0x15cc3fd81bd1466257c4b093c312960874604882119fe0bce2cd83c72c1908761bd8ac682db2fc461f83bf023e0dec3c292bf158d05ae1a2800d00aa0c7c20587fb081206f40e1856b14d205ac10e82f302da2e945ab8bc1178a2dc43968a3312be4f0c4d38821179105b61a2800d00aa0c7c20481c305e608740b5840b037a0814193856b104205b221cc5410ed20c0e49185e882db1e6c68a87fb14d205b45a98bb1174e27445d683c7172505b63cd8d15033e29a41a282d10f0a10e45ad8bd517b22dcc1df8755067a28cc4af8933115a4f0c45087e902da2d64a61830311c62d9c5bf842f2a5e2f4c21d805b176910e63c282d10f363454534858b068a15bc21c8b6117d62de43ab859b134e260c4c28987129624dc480892525de1ea44aa85e90bd635345e6853f11c62eec5b3843d137210fc29284e30e2a13a44a882f90b72184498e84db1f8510fe217843b2a5e2f8a21ed23929ce02744c58ffc887315bc3c2879b1a2a29a42c582d30eaa15043b4895f12c225a44b5894b124a4bbc3d485e90bde0de4352859316b22df426f833d08722d94ada823902da1c5439184eb0ad2437a21ccb590b264f0c3c282d10f3629a41a283c10b3654d45a88b550d8a238cb53823916ce2d7c271860310810bce10e816b068a003402a831f081206f40e1840b0ad629a44168baf178e34544108b90843b0d140068055063e20cc205416b8cba57bc0b58345001a015418f8409037a070c2058a6908720b94b55882d18f6162c21f843d16d22dec5a78b710ade150403f8ff682d719741a2800d00aa0c7c205840903860c9c2b58a690ea256e40f481f705f20354af7840300a6208441682f3043a11dc23a405582d61974af7816b001a25fc02a419993ae06640144251938e272401440558bc205ac32e86ad04a20f34191888f001a29a41698c810b1601546778c7b155210e432c8081087e10f45b48b7b169e2dc4404856f00fe06b480093e91f3910f63368bdf17322d745e1856f00fe10f221fcbc517d22e6c6888b790ade10f61568fca887310e46b48bdc887310e45ba865f16ed10e6333866d17b5015663c8cdf0bc229a40068c810b1605ac32e801f0d5a09441e68323111e30c42b5834511c62ea421f84ed0da610e4a0b8055087a23246a68ae90cce2eac5f28379171510e621c84728da70d143a882f92b7207a453482f289db27744ec89b48943124caec443f8ea20b4c9aa8607290a106c21f843b0da65a7c25084ec975300340b5865d19be1ab412883cd111e11d49aa9295264925fe32e932a8bc300340b5865d0d5a20b42f086b90e05178632e8345048633bc23c8aa882d705ac4168345001a05ac3a68be112fe337c3568251079a223c6188a69081e17845d48bd497c320a43bc4bcb97960284051911c97973afc0578ec6975329a45e093252bca4a545bf94e7179614bc8f5497f838620bc20745e1a64a5794a0b944d0c9d05ae3568251079a30c42b58a69068a178447183f712fe05ac5b34b938b362e4a5c0c54124992d9e5d48b5d17c22f0c5ee8bd10b3634545b3416b92fe0fdc3568251079a30c42b58a69173e2e046ac8b911a5205ac5ea4bb3978220245e24b9f8e5e1cec5e24b938ed22d9c4af8baf278658325becb7d0b362d3a5c0c97f07ee2e025c8cbed178e345c5eb8b6717d12e0666f8251001a0d1408c83f923562e040508f52970309441a2811907f229a42c586ad079a223c618800d0ad627445c08bb31a722fa25c0ca690b161ab412883cd111e30c4006856b068a04641fc8bb30a8234e45eb4b7f8b26539c5ac497f868a094419182d30e8e344c3bc45e199be1ab412883cd111e30c4006856b0bc22dfc4bf8c8114d2319c39d858b06062e042b791a097030d145d78bed1a2e2e3c5b38be90e8e3bb48d295f5190925fe2b5888f0d5a337c0068c3116fe2e4c154897e96cf15044018c7c92ff1784534856b0d5a337c0068c31111e2dfc633873b04a20f341d98b5116ce35344bf8c81170d25fe5c78b910ffa166c2a0897e96ff29a45bf8b9f171e2e145c88b81171a1e143fe91bd111a25c49778d48973f355c69b8c81173d355e8cb9437237134de37891b6973f465c8de82a9173e2e6c4018b9696ff0d143a388330ef12d9e1a28b7f055a2d9c34782428bc3337c356888f186200342b585e1232e34dc3a3961d17322e2415291b70d1e2dd269bd19714d20d1469b8b9905522e2269bd5b903e234dca1b91b90c5a46da69bcb8f170a2e445c08b8d16ce1cdc3fe888d12be28ca2f0c6ad04a230c42b58a6918ce52cc0e183f90b160c0ca4b8d4d0a8234dc2f091f29a9b2eb45f483791719352641b8b8697272e4c5ce837916fd3456398873717d125fe5c78b91171a58344bf876899bf345425e931f19bd346619e8d409a2b0d1468a8499264620b43ed4d158d5a09441e68323111e30c4006856b14d20d1468a840f03863464a4b89d1176634e45f4854117ad34e6a4b8d4917b22e5c5ea85450ffa2ed48de91ab06f20ab45c38d3916e535262a0856f16c22fac68887ff0b364004af292d09767525c5e08b95178e2f245e287ff0a9646f48d58bb318ce0ab45b88d3983d61a4411e4d19881e070c0cf8a69068a34645d28b5717822e545e38bc90ffe166c4d391bd2356261c63382ad124a2dc42f485ed03d608f434884df1671) (q (ReplayFast.packedGroup 6 0x1d1c006834506ed0fc6006834508721d1c1bbc3770ef1044600683fd068a044406a83f1072a0b4c32a853f122636240568da48a7f0c9c529828d0b22065c26d822889db00341fe834502220bb41d08073045e43ec04f8ee489c7138c66e857119b5138e2ba857319b113060008619264a09bc7d1809722d510fe70d920f16765a1c37f4439845e00341d083a3068a10e421f81171872046406b823107fa01cc7868477814648a221fc439087d11d612c91f8887f0d1421f8118803f31c400f443f801a0e841a2843f02d601ca21fc16d087b00341fe8345022e0bb499f4439887208bc0b6800d07420e541d18345054652cc0e181bd022e035c1768af500e610ec1ac82b32b160b9221dc231087a10ec5ff8bfb180a272c601443d9922322c64489cb191d08c6b51843d046232ea21ec5750ae632aa21dc43b023e2e145c68b8713962e3a21dc0a11d610b9621d82e50ae615bc5b8443b98be31942b88b7a86b346441ac4439801a0d141bbc3ff02310d667ac824d1dc90b964f28b72846315c465840a5814a029c70f4005800a4cfa117c3f7001a0e8cad9858a839f36246ca80b11b4905b60e78c31001a0e8c1d094b303860ff40de83f328e205b4489876309822d645fe806f1b2a02bc6d241cf801a0d140e783fd023108a61938952839f00341d183a1041a125c1ca834528e2045c06b80d50452164402681ce8453125c0ba93248433202415991aa842f3a4c83380a92099073e18f8327039d084674895e31e910836245849d0d85073e034934f261105d6026808282db125c4dc95e70b7105ae06b8116824f02a49304055838620dc208401f97be2f0c2b78bd0801b0d142b5800d00aa0c7c20481c3037a007c093811714d2162c10796ab041a08441a280c301ae035457a816b02da2a040ba802900ce30cc9c0417589164c740108e792d6604fc619919682db100caf595e1139a26cc4f189d313be273c68a856f0a8203b447f416babd208bcaf7412780aa0d140068126803f0d140068055003e049e18f8053905a102a00fc345001a015418f840b10660d140068055063e10240e18a690b1605ac20587fb037a067c2b5816d003e014c6868d1b182231242b885411a32073c4af8969266e24944aa85e90bde164c2cd812680a705ac1a2800d00aa0c7c20587fb081206f40e1819f0ad615d40298d0b15462a846078c47039e0acc1568c8f19a2208410c82151a3a45d40ba956b05f214ac0f987151a06318411c405382d615d41a2800d00aa0c7c20587fb081206f40e1819f0ad6014c6208bef0a8205d44108c4a82eb1e042cd83c71241014e2ba8345001a015418f840b0ff610240de81c3033e08142b5805302ea2a6454b81cf05660ab46458ccf11c620841728219042a341c6878d0922ea19b452483c72ad60be44af81f30e2a24cc9e18c6128225834217859d0a5234020e7d1970452047409f8c6d1e1a55449099229012e00047e541758ad600341a28055063e102c204819f038606f42ba80530ff6150468c895f12d24cdc49289550bde17a42c9859b24660d140068055063e102c20481bd0ad6049e04e88211a0a539c4c58ff680a71fec60685411a3225a449285ef0bd2164c4108c130b2e302ca739233131602747fb401f82da0d140068055063e10240e18a690b1605ac20587fb037a014c2ba873706f61e1410e919712ee25c44be8963115a21c409382f9116e1d44095801f17022fcc5248c20803f55ac006919702d60d1402a831f081206f42058bf5140a0acc60181f31042007c614811d298504ae1df8358824f067c06180c18142057a029c2d102da05ac1a2800d00aa0c7c20587fb081206f40e1819f040a049c6b88c65161e308c58687550e620cf41df811f0182035c06a82171ade199c519895f12ce24cc43988a1110603b46b3812b05ee07540298b2f29ce02542c9817482571c543a885251ad610bca08412782da0d140068055063e10240e18a690b1605ac0de856b024e091c1bb812b2ad60be40e7875103fa30040208230825715c457a90bf249a047c2a08c26824f05ac0b68571068a003402a831f08161fec20481bd033e049c6028c2717ee238c2a087311a3230944b0866d270e10e42c988211856165c60f823909c61c5427d80c305f1049e0b5816d023e049a00fd56b039e007c014804d18d5049e2b5800d068a015418f8409037a070c534858b0ae208a40938af5015e434a093c56b001a0d1402a831f081206f40e18a690b1615c4ab5812704624c8c864800118d5049e2b881270256003c00b8495091a020c03a8c42845342dc57a81270256301c007848d00e905b60b58345001a015418f840b0ff610240de81c30ad629a40b68d5d1ac233f460e8c5f023e08a41bb8cb111c6357c524895f2786269c4108d6284531fec4108d63134e5144a61416d868a003402a831f0812070c534858b02d6102c3fd81bd0ad605b462e8d5b183233d439683bf023e0dec3c293c7232e22c445a82b312c625f46558a49043a238c638416d82d60d140068055063e102c3fd8409037a15ac534857302da306c67d83bf023e0dec3c293c7217e22d457a897d05f21cac10e416d82d615cc1a2800d00aa0c7c20587fb081206f42b58a690e5a05b421d866d0cce10f41bd8229232d10f6534834515262a4467b8cf90ea2085c17c443b8e5a) (ReplayFast.packedGroup 6 0xaf400893070d0e50ba276c4ed02ca367a2c5d57f0432295c48f84e3049615ac11a86f70d320b4c21784cb09da05946d1942d0066211430780111b6a0af49f595e51b56365c4a0962e89db162c71c42198d4a086437c824b2afe177c15e948f0e36138c39287210e2e0c6431984ed285a11cc6ef85912bca09943fc83771a8a34fc3648cd28bbf1a94abf84e304321c8438b82d505a61be427685911bbe5474a3284070fba16c663f8e028b231a642c588eb27de36ba2c5c0a31b3513b62768e388ad73b246f245698cc634c2125c24b1c1113b6271957f0dea393c9568e508497138cabf824b05ae13b404b8dc089db384c34c85690c3213b22b4c0331c26118442244ed812e36da271c2191c2d11d63fe8abe88731af43fe8abc87ef15cc3d64377a8c22d1c72242e58d4a09367098e088463199458c422fab8e54747144219845e1bbc3738218845f382411787250e420c6c18c8ddf1c261a943818231049653d426e936725d60a443fa804f02f6195c37186971c2612ac0518db51b5e36ac6cf8d8508d61314b1790d111dd092e04b80a31afd08c61178231012e36e2118ce130d4a1c843818ddf0e4a0c6c18c94f509ba4d9c14887f50016013c32b86e3091e01d2117c6ed0dca086610c8e1d1b76000470c4219815e02546e180011c71073e0e78d93014638720e7c1cf015254fa0e7c0a11b45035e2d883db01f61fd438f852881ab0f0c07488a0803f176c2ef912c801b0d1408c801f001a0e841a280d504de01cc06b934a81ab00341fe801f068a045c17680d50d1208fa06ad5b3001a06f41fe822f07ee0e841d18219087208c403780d50ebe21f206ac00d07420fdc1d195b3045e0ff410c843904620b94159919f001a0e841a2811701aa035c1f9891307fa0ffc1fb83a32b6608bc0de8219087208c417282b323560ddc03781cf05da092c00f8751106a0934b5589c108e9086600683a307420fdc1fe95b3045e086411882e505663bb210ccc2f1e19073e5b18b6116b62d3c10c8b50814b02940e74403a332094c778424b880639dc56f824b147e29142a08a4e89831074245858d0a1911d65cb8b9d10122e6a053cf03239e23ac902409b81363a049628f708137029c732809b1d1d029e96280a71ef510fe3cc9084887b51f431d43f1a746046a1c9c3cb058610421acc33d0a8a19c43b7424b9df24684125915c849b0f2c1c9934e828b051476190811d150876431821d1d623a4c0988eca83373aa4792813d1d1505b60009324803f56cc00f4127aa0e0a6a052c0a51bc202a46f341118ad22ce203ccd531b89007e03c80d7001a049c0b683a100e6007c0cd8111015a3c82058c0b11e41044632a81110001066e00f807901ae00341d0807305da049c0b6843f06b1007e03c80d7001a0e84039824d05da049c0b683a303860ff4118801f087a4c941f8819b00021aa4794443f9da23b0c21dc6191d750fc66d88d8d0c3236721acc00d074609341fb801e849b01e406b800d024e08bc0b683a100e6093406b83a100e60bb41ca83a303860ff40de83ff1e1a2bd4a4b83590875093679e80ad1d9501e61a280790229087610e93631d0108760a481371cfd066e15982a905ca066c1e5820f1225066e2718b9c80f3087409383f102da00341d0839507460d1416981c307fa06f41f983ff0336007c03c8231003e1aa40b5824d1e0a3a1c6ca861309ee3c3c69581fb00b60b92126c2b305523a1477894b505ca13dc1078cda82d74cfc1268ed680f308c4169826f00e601e417d800f001612242468747025a020c0b584c1087d05ae1268b1722ae409409e816a833700341fe821d024e08bc23a8ef904de066a23ac00d07fe06f41fe81c3024e0fc411783a1072a0e8c2768f251eba525c7a495b12b3e326c23a8cac89db01cc03c800b0912020c5a1421d824e0fc4117816d001a0e841d183452d42070c1fe81bd07e608741188f592476397c03c8913091205d45e7421d87e60ff41d0839507460874137807300f20bec00584890e8e020c8f191f9003e13b40b584610ad315a42ba85711a7515a669585731a4913b659d9266843b36c47ac8f291d323c4448984f705660aa4172820f09c62e520cdd1a1049a45720a2c19b20ba0514897419b829a054c80e416b96721084276412787ee00341d083a302d608c41bb83f1072a049c6508cc3195a32346608cb71712202439b85450366137c10e85ef124a25ea093c00d07420e8c0b5823106ee0fc41ca8367068a0b4c0938c9f1706321c64d8ca7194a1e1439d88090a821eb44bb897112c622b43b48d190256197c6168bf919460f349734127801a0e841d1816b04620ddc1178395068a0b4c0cd84750842049c1fe912f014e4982093c22f024d14feaa289230bdd11d61188cab19623224657854b10121cd4aa28963170a25dc10e4127824e484a0cdc6610cd619bc5c68caf1972331c61a842103664b9c1f9912e82d70ddc1f8816d001a0e841ca83a302d6007c0378b3909da108423a819b059628620cdc2a300de2ce400f91cb0d522f5c5f4854b033511d603784ed084211d20cdcb9f05960b0c0cd82e489db2f045e38ba5178a152c5d9866b13fe57dcaa24475acda485c054926682d70d140b5822f02da11d411784ed087113e64b38961125e4e1c310870b09f111de036809f179510e6050847686ef)))) (q (q (ReplayFast.packedGroup 6 0x39a41af817b05d21e5c13e86bf010d0fbe1da83e906ce0da41b78ce92d223542183c2af076e0fb2180c68f2bdd0b16164840e85630f94460889905c2247c0618d2d0b0a104a084c0e701e22864450410386920b14204401199d2076c6a7866d0e5e0cf408182bb05be004444d8ca911061e0c66b82bd056e465a081cd4f19d24a946a881db0cda1cbc19e836705be226c44b8883117e1e0c66b801119522c4c6798bbf076a0adc0d883e48023353c3368ce903b64a943248d4b067a1cbc16f889b11061e0c66b86d90436225c45f82b100222cbc180819f02062d04ac78298802304246918ce903b6353c336872f0c1e0cf4110830706ce0b7c44d8897110622fc59787830602335c0cf8103057a2d040088113013e02b459e8ee0860f04246918ce903b6353c336872f0c1e0cf411082bb05be226c441878319ae0af4008915485770dfc5df410999d2076c6a7866d067a042466b8207045621fc442889712d6275452483670ff60aec1648ca9144628a467995bb1aa10aee1b3840f00ae2d041a58307177e0f241b98cf2821333a430782210212004415d83ee82130f2c0ed8d4f0cda183c110915f0d2a086416187610436166438990f302122d022ccc1db00ae2d041a581c3262234f48b692e10a6a34d21f7c3cb19d2076c6a7866d111e015c5a0834b03860c1c69e8367074a2c0c4048d50860f465c0cf81db0cda1cbc19e840b0ff629244b389611106225c597950b060e030c02b8b41038606f49708bbf1a7a305c69a813b0b320fba447cd4f0cda0aec1e58ce903b61c4c02b8b408213076c336872f067a040e084810326ca1dba389c34b281610441b3888e8603081c66b8301060e4a941f28d5106d20df46798b1319510fae33d83eb0e2618da2f7c205040e17bc66b4a45865e57bc6744a3f99e62c4c66b4a198786305a251c2a5094527fe3a1961c8c930cdc301820903b61cf416f8895113624cc497888312da1924310861d04561e0c34c84cb09620ac4a21908d0d61056eb03815b10de22ca4f2c75b061a241428d4921a02a2504758415d82b625040ae4211842225044904173823e05ca4eec33307cd27662ba901493a3032c0638998939726dc4df81db13ad04c69d289411d8604c475449c78eb2271a181c3030ed9271e10580d48c8f591432349c18e664e82363c8090ae61b1a4dcc0e92b6926d6a6a93730215261e1a083a108150436086800c92f7031439c838d2c6925ce3b0821b06552556343846e8e0f203440782b71aa2353c73a8c5a829305240a78e888c4b1404281941a8c3f187c383862482d70a1c8e6400582d6001477f416b800a05aa48dc6c9248123fe48d88fe8243156c0a18257024215f24a9c7c905da09c4ade493d841e17ba3fcc7f910710896112893c928304e405190a492471c7c388879728cd248683981412025247e06582e09237246c64b87fd1929246e4028801199123fe6668c991016332a47ac7bd04ea0832476c48b002601da471c7bd04e20832464c335196522de3a585048f6b1ed43e090848f9f127424d8799157e42143fe8747157511d613995e9297a11d455d47bd8f7a1f3c84242f98e9a0be2092c0b70ab613dca4388cb11a24bcc42b92ff02491e363c693fc8b5b16b4ad248b584161b244ac4173877e4f1c0b9887711651e0e10382ab04550206b2f817b002e0202302c7350f061814386488f8ff62c0a43ec0b712e521c62df951e90c70af4984485f8f0a04aa41ac349041e08ea3d4cbcb08ee02b4784425984b23af23bbc34907251da60ef949f28b91cee25887a7291a13c4ab44727809251ca392c4af2d351c8601b81410ab6555a12cd11504b243c238dd4272609133e03184ce8e170b3c1dc92f70bd51b4e29880eb0bfe17e40cf856d10bd1b1e19f854f0e5a57e2356c33b0cb30694a9446558a7a06bca934611869a1dda2f7c3d72c4917ae39c838105bd03961a3874701ca57a227ec4e5019213f22f0c7452691177eb0d935718ad16c60dc83bb100e042c3f493c310b9164640c83a30815162e3a395ec89f71d1c1a382fa89db1cbc2a8876e81fb03f45a644e38e6e0b8444e883f11f625f427d87090f59120e007812888ff144c242847f090611442e484e31236167c363957529f610ca271c45108fe23d4aba42d58b960b521bbce131c710c762c2850485cb1a6426888ec85af095cb4142d588b255ba12dc17b25d508be0e08082843355fc17282d70432096c16a8e0900da1c5c39286351ca2091c39087271bbe5474a328377045e552c28687dd063a095c701431d9be237246fd87a709ee357a16ac2d71bde086472882591b1d096e72882d70432091c18e825b05aa377c6fc82591b450c7637b86ed1ca20b5c10c824700da38246ef82d528ca08bcaa58461063a095c6fe8dff1b9256dc6fd431d86360c64187831d1c6246f471695b71b99096e271825904b637c2271cd8b04ae365a16ac3fd05a908be6f98d9b04ae08ba16bce0906360c64187831d05ae028ca5a424d809e135cb2342198432093216ac2d505a60ea2125c4db0be60614a00421989da138c10c824b1c0a113ca5b8dee8497392c7198df7285a52da10cd57f0496086437b82d505a6523c16182bd07521a94390871705aa0b4c3eb85b08ad7135c02795950cfa1112276d57f049608641698a57046a15ac2c584ed291e) (ReplayFast.packedGroup 6 0x34f4043819f05fe23044b181c51a9e1d1c44084fb03aa18dc32e87830456335c10483eb1a9507161a28c5b15b62b5c6a08a491a5a35145a480d903d207dc07740f7810e348c0cf8adb15ae07b465483011a9e0cec07b8d3d101e07146748bbf039a0e0c17f88c112c635046968b4901b207940f7828a838b203c19d873306fa0bfc460889912c64b741708d410eda35140618d2d0a6a1d3c9978d3481ef071469183011a9e0cec0f68ca9010e08640cf8bbf18ea0e0c037821305fe0f9440583b306120edc1dc83b51aa2335c60b8cf3058206fc8cb8d9516820e7467489c1018a1d9c7438f0f01ee07ea109c38303aa230c444825c838b0c046a7825f1a8a1cbc0f68ca9010e348c0cf836519d207143a9874d1a5a354440583850d520bfc45f894b05761eca0e2c36519d20d0c1808d4f03da32a40438d23033e0bdc17d836701862efc037821319e60e746a8880b05fe230445f886110da07140af85751a59084e0f68ca906ca33a41a182f705f62efc03780c306ce0c046a7825f1a8a1cbc691833b010e067c1da83e5118222fc4b1886110da07140ac8d2d023e305c0df8b412916197432f8d4b042609021b2c25f1a8a348c1808d4f067607b46548087033e0df496e81dd112e22fc1f283b70772335c60b82c1037e2efc5a0806f018a3b64a31902684bf348c1808d4f010e07b4654836508262304344889909ce2efc037825f0236465c8d894af1e361d9c37a91bc84bf348c12f8ce90602353c399833b010e07b465483650826230444c82e1177e032c69680c3117e21b40cf83b107de141a145c34f01df03bc08b425f8602353c69181ed19520d9404384131182226427388bf10da21844b1833b033e0d0cadc95f301862efc037815f02b2071469687310aea35441ce8cf3023e305c0df8b412916197435c825e838b348c19d819f16922d040e2877b268234d212fcca906ca067c20988bf10da57cc06183431182226427395b9177e01bc0af81590ab61d4431a83f10c0e352c65483650826230c44488c11132139c45e888b15aa2b6436f8cd7076e082c12f85bf05163bd432ac4c72665139e0ea81f113aa33a21f7c56d0b0a2efc696806f0e62057c48f83ee88270cec0cf82ff07ca1fec40583b71aa2335c34486b905821c0a1b2c38506ca35421f7cce9018657ca180c301106209fa180c1ed010e067c73a830086cb0d9c1be8ce903e24842180cd3d1952348c6a8880d070a0bfc45f894b06021a2c6a24301870a203435487050ae62efa158d2fb1aa10a5ea078d4a83db021c691819f058e07b469e82971a9e0cec40791ab1072192467482b1118222644b184131fea350429a8d2d1a6a1d2c27382c7047e0754a8580c30a150ac618383ef147d0a5e0f68d3d058e021c691819f1cea1a3c6a8880d148a0c04674838105fe230444c85eb03aa08fa0f6cd2303da0cbc19d8ce9052e353a0f6c2c7010e348c0f68ce9068607ac3248d51052e353c40591ab0bee0ac46968365168206fc5df8c17070e1ab48cb88bd073622b442f8cf286cb152491982bb8aea2efa158cd230ea62d2417b8b4106ce0e6c6798bbf038a0ed49a086551a690a5e418939083db07b439c87331aa239d46a741ed858e021c691819f03da35441c082970ff617dc17f88c111320b8406182b10a0e34b2158c91f177d0a5e8d5880b04fe353a0f6c82b0d7a07b41b3839f177e33cc1da82b083db0aec8cb40879a460ad465482b718b60abc66b8297010e1fec1ef87071a7a07b41a18ce9069e2d041a88d4f0e66202c6a886bd06ca225c4b0889d107a0a8c0cf8bbf038a03143bd8d35268234b4a4585998cba1c0a1b2c2e1018a2efa0f6cd23056e316c1578cd7056a32a414b808707be083c151836512c2225c2cc823d03aa07b40f58d4519d2196639e82de8b331a3c3448d4f1a8a202c3978d510c9233a416f81d504750d9669182b718b60abc66b82b519520a5c04387071a7a0f7c3fd82a306ca1a3c344867f1a9e352c4058d51162633cc2cc8ce90c930e9cb4845998cba351435e86030b3234b42c293151f591666397876f033e522c5a081bf177e305c08f891f019658d444d889d09e224bc437862102b20754036827a86cb348c15b8c5b055e335c15a8ca9052e021c3fd82a304fe353c4058d510d7a1c0a14bc32d0b31021e1b288c112c6226469182af19ae0adc62d82b519520a8c0438b41052e0d0c1a88ce91a9e4bb44f88ff51a7a34b429e8d352682071214bc413041e08f40ea81eb19d20a5c2f58cf316263542209c65d0d1e1a246a78d450e5e1daa043c2af19ae0adc62d820f056a32a4151834f010e33cc209829786d20a5c6a78e750d1e354411e81d50bd5104e67481eb04750a5ea7489d50cba075411e4087869e086410783d105320a5c36e808729020e6c3ae8ce91a9e25fca7443659a460abc66b82b718b6083c15a8ca90546067c209834f0b320fbc67983d106ca0a6404382968b330cbc19d8ce91a9e07ac34786de86cb0d9c15b8c5b069e0abc66b820f056a32a415183d107360a6414b8ce9177e1b74197865901e6305c38c817b06c9104e69182af19ae0adc62d820f056a32a4151819f16820ce41f78cf307a22c4c14c82971aa21b64a17808706ce0e6c9a68ce9177e07141b280c5030a060438f89dd0a521c6444e8d3506a220f43bd8d4e810f)) (q (ReplayFast.packedGroup 6 0x1ba432991c90c0e2c5412f841b058e289c337867884bf004c379825f0836107c37486532392181ca6e8b15041a18d48028b230cd619e62398aca8c6b293458a80270026289c0fe81d9252e3b72303c6e9093a122c33c86350d86139c30346358de619e412f86bd0d7e18d236ec66908de2b2235fc0270026106c0fe847300f2401456486ad8cbe2b3a33cc01329b918d631a8a4b252e3bc231ac41b0cc2197c3318473159e39d450b462d804e004c9ac8583a72607e212fc6f3014e097c72385830dd239222c1c41b1c6a1d7c3ae83290ec2126c24980250c822c8c59387fd100a1f8c5928ab91c860ff41cc93f30246278212fc26b0de6029c24e848b083e004c00d84930836086437487bd0ca61b0c12f86390e86160c16082cb00ee4c242d793b30c0f106c77886070c8249540488fdc8c0f49a40488fe68b5f16bc5924583883601e4135849d091608643de86c3083e18e43a1875108361ba4329846f0b0518165288a4d0cce28322c1ca3d142e2b3c53c8acb0cce075c8af425f84d6127424586f304321ef4361841b083e1ba4329836705461a94013801303aa160caa4825f0bde11cc51e8a17159e2b2c13082090cce221c4408b2e8bdf106c03c425f8836107c329825e8b7b28544058a2a8b5f2c8c4058ab884bf106c2398079142e2b3c565866704bd160e053841b27260b2c23980790a332ab4567880b15a5007e00f92610bca44ba28bc49d09360d34ae2840c89ff01744d744fd8936124caf085bc89f71d340ff44e78036124c43144e38ea60bf21b5c4e306d60dbc52a44e394760de455e437189c628ec1b88a7689c70dac1b48a3488a318b447140a7891611448f380a7244a025c73e40a98ea6142a053c0a92356122c009801b09264c2427182bd00ee029a271c0a92356004ca6e91e701463c0a054c48b002602a405780751e8d128e2458451802601d2054c0a923cd108e09d842288872b842098aea884712bc01d81248827107420d854f0a6a2684ac88adc87ef1d2431943f18a5e15244d143ef938a2a341bd8abc87d70c549de43b39d5a3a3c09e8f3c87072c6c798436581163dda184c91528d50c06262962e838b41c42e29068828f25049da905c8233071408c814b029e051c74942e39052184215fc5d51a490aee27a9066856311b492f429782d63f9a145c5832ac9097e051926484bb18e4133863284833b7c77084511dc5084e1a7893c83f71e2c3a088130fad07de396878107ed07ce06489dc83df0d2416593c883db0e8c4168341058650f20f4c8252a8d071689281191d02055476541b98f221f720d6ca71101629ba0a4c8150539046608c933d02923c6208cd1251d8103d607a80f10b790446398948a82130f2c15f841081ef1ce40eb82df2a36128a077c333018a1ce41c68956802320cc008834d0ef1030641993c080a306b403f8f9880231cac3a087450e8e1d0c6748d4503720d4c0088d2301de316c02886d50cba19ec6a58759041203041c98cd71a8e076c19882cf05c6225408481188183076c1988d2d1aa2067c0e18bbf02220e3448f80cb11362274441886f018208aa077c27f00a300444198d22802306e43a18d450e8e33a43a08d5107ba0cbc1c08011156a17ac06181db18b603dc08940118372014436a80110d1e316a008c8951266004460b81b900a21b543a08d510e8e33a419787431a8a1c540ed867b1a961d64a978209085e1c2cac880ed1a6900460dc87411aa21d1c674838107ba0d4c0788119037e0042028c74719d21d14696805101962efa028c7fb0e8235443a38ce907020cbc39582e1112e22fc077872b0e8235443a38ce907020cbc170883f12fa227447d889b11061fec0dc83530e8635143a28d2d0e2e1c543ae80f1038a138c38293ff0f5a33cc38483d309fe20c430986191a7a14ac69a82392b2216bc028844325ce25cc62d878319ad07163a28d2d0e8235442b788311a7906e63a38ce9059e1d0c6a287451a5a1d046a8872b0e2a2b5456c8b41019207143fd81ed1a4654cc0f48895113a20fc0dc81a7266e23ec69e8c1703ca34d43ad853109ca03ac27e85170a32566430284230992155c48c85a283db20cc0e241e9866603241c09533113a225c41e88bf03ce58b49788d35182e042c0f285431a79079e29880eb18ad079607d87d0838b2d0413f805718b503be4638c16810f4d7418340119a7a348c07b8c5b066e021c0cf81c5195203bc67481e51a9e004440787331a8a0bfc460889912c60b7c6a094e903aa34b432e86670e9e1aec14b41e586a603bc6748d3d1a4603dc62d8087033e079417f88c11132079c41293cc83cf348c19b8d510bd6076c6a287430d0a18da0f2c7fb101a0ac2077c1c5195234f469180f718b60cdc043819f15b62b5c0f282ff118222fc4b18881129607b46a780ef1a5a2efc0f3857103aa57a41d3839b03d235420f3c7470eba0d1469180f718b60cdc04382190c6e197411585ef039103be1a28b4901b207cc0f380ee83db35045248d2d1a8a07d45a441e999e61cdc56341c59a7a348c0e281e58ff620344078d51279a353a0e2cd2301ee316c19b8087033e0bfc46088991102071467481d725ba275416f8d451a9e1cac31b865d0cf208ac1048d4a838b021c691819f05fe22fc4368d3d038a030c06c8bbf1a5a01bc2b8815e838b03dc6918c5b066e) (q (ReplayFast.packedGroup 6 0x2240b547d98eba1274245841f0042124c3c8924b0fb110e655d8439157d0dde40588050d7a2cb212ac297054a029c12a837714be221c34781ac910f029c4438a730ebe08643de4887900a1a3c537437784aa0a5c152825f014e223c1bb88e30eba221a471c41f0836238c55f82190dca4ebc3de8ab90d9239221bbc6a50ebe0dda471c8f5100a086435e87bd11c6294247ac2190d7a1ef452c88e3854e386a447c297054a097c053801b09261b94347816b01120dc43138b29101e20145878fab1659189e053886d101620047d58b2a86e3029c55e8abb0ffa202455f8fab1565095614b82a504be029c12a86e50d1e06b436f816b9f6605ac8cc42558c4e029c12f82a5052e095424580130d7a01da12ac01b092609dc12a868f117a28ec5289211101e20145238a59297a4ba451c808906e255ca313c25f0916004c313827300ed20d641a920907c6448a41ac3df07c2446a313c6df26490a5e152825f093a126c245841d052e0d244478835081650f41918319079e0f2436f87990c4e451c7e39324906b097c8cc82a5052e223c45e827504e2097c77888350dbe55da463c1c1041e124245ec6890419223e14b834904be223c20586a51c0e0dde1bb87bc911f097c00d849307960f3404486bd1107122c009871380ee4c9214bc2a504be107c01380130836220c38982190dca1af435c8a0d144a07f42dd8a1103ba459c6fa87bd08160c7c32d8296910f38143de47139106097c18b830f06821ef424580130d7a2834aef871291070a9411e825f014e107c20d8a2d0dca220c51587fd101228bc51083cf0fe61fdc7d5877f0f26164c2d389e91426287416880ed110e0c4c196834b0682196c4c98a11144e14f4a6a895f138e0a645074887879e4f24205819f06ce05cc4db4883854a097c3728a2d047a1a9424e848b0cf61a141a68a270d86289430187350c3624bc4bc8883081650f440e8297141e28bc364921891070d341b38397136e284c3c287b10aea572c50d488190122aca436c80b101a2c2a384c9ad1016267236fc01b2ac118d603c8aac88a70f64a114297944e006c24983cb079e0f345078a2f094202243648296854b472411ec25f0cba18d4384823d0d7a1ae4229841f004e004c20d8b231632294432993ab0db228ac0fe8a6f03b20a948b34453847a1ae435e82190c6a197412f849d0916107c01380130042124c20d84530cda1b7c3af878b24961ef49af820110da21fe36b865290db122c009871314991b7e35c86bd0432029c41c88050e1621b451381ed09421c020f6c349004e004c0f682010dbd21b620f841b0ec2195c3de8313264120e620f841b164e4eac517470b883e106c55c93ab1429114e35c8219014e107c20d8b150ec2194c32b86d70f7a0c4c18f8b210816201455b423d8e1218d432e80a7083e106c11e88390ca61b5c229870b0cde19c458c44538836197420f825f0c6a1c2411e88390ca61b6435d886d14de2944152920d241e114cb1e8ace90db106c32e841f0c6a1c2411e88390ca61b5c05386710e1520e620d8b230cda19c458a8955159508f638486350cba029c41c8b230b5e2c9451387670ffa2c9c9c789db047a51c435d8a4d00de3c8a11ec0a70cba1c2441c863516462c943fe8b270ebe289c2d7938f0432097c471823d0e0120e620f841b1072194a430c41f08362c549d58a249073107c20d93ab0dae28ac51687fd145d1c2632e841f08361c2432b83130ef920a6009802501c62b9454189d7028e032c7454717945a200451747098cba4d643ae82190c6a009c0098a850e121af435c90050e821ef40fe8a4d144e0b8c0eb871715711c2632e8635014e2c943848b2710024c6c55c47098c6a2c943ae82190cba097c00d849310522ae440e89ff0c2223d43888ce30e1120a69ac8a850e72029c009841d004a106c197880d07022c1c36a8fa51356038457393b701922274822883d07c6079c57c88138b4e14823e8c75f0f671e2c84247779576197c55b46358c6a197420d877708de08c23d6ca790bd70cbc2f547839dd64e3c2504661963a1984569470594a2197c525423d84be004c1a4823d063e0214382840a8d5b127424981ef06920e4c37142318d5a08c456446ad8cc21ab23bbc27f0c6a197420d87770cc61b723bbc65d144a1984b1e8a168e2f0df48b946358cba097c053848b0026006c24986bb0d7218d430380770e2e28b451587fd145e1c047e186db26111c5e32e841b08de1c1e3338669159d18d6383863527261ae435d825f0036124c99187090db61c5c90780a31e091c5e053801b09261c5c5948a511656359415a87ff01062aec58581c10eed1c5e32e80a708361994385c4730d7d1c1e12f863527261ae435d863f014e1274245801309261c1c38586e31dd623fc389c07704ab095478a8f0504923b72385c48b0026006c24986db00ee1c22383c65d083e18e43a886350d721aec31f87070db6097c009801b09264dd4384d3091f851c1e32e849d09261b8c36f834907611c169ba8fc28d7f2b3c56987fd15b518d632e825f0e0106b60d68a5e84bf097c37986e90c6916f62de8a2c8c6b472420d91bf0c82473212fc25f0d721aec20d86f3083e1ba432986bf0c6a472235fc0a727260b2c2d746358836289c3038b230ce219e2303c41f004e004caa487430c71097e20d86f3083e) (ReplayFast.packedGroup 6 0x1d413e427584be0b2410c816b003e029c24580270026107437f8275053e1d7c1e7938f0816261c18a834b04fa4c74a22827903fe18bc842850d0fde256c3278cbd161d097e164801f02d6029c37f825f04eb08bc2518fc284bf009424d8397025a0e941d083f305920864245801300360a7c2c6825f0ebe1b6c251814704f6036c326931084bf278c4ef880913a505ae00f91cb2636097c2518027002609d416482cb02d647240fe951914a228343368a4a87ef16ac9a8439b845e3f0a152d6412c6d097e00f80a70916009c00991cb04be09d41648077047a28341529359069a27fc9cd95490fb229543d19172854b09d42458013059201dc161801b09264c2400f823d2766097c5288605054a2964177c41f083621fa152c01f04be09d4164848b002601dc11e8a0d014e126c20f80250ffa2954ab289bb17ce19b41fb8a4a84eb007c381425f883e106c9d5878305961bea11ecef116da46b20cdca2d15a62c74b3a8a8882d7107c0138013023618cc17781f8828f051c0cd401f854a007c37084a31ac9007e0b5801f0dca08f412f82750dbe0f2ca0e839284eb029c13a822f053f0a7c1cd8b110ffa2c3a1cdc80310122cb214fcb2916561ffc585422f8036124c11742758036541cb284255883624620b5c23d04aa088435e86b90c3e16ec0b542738796124200fc219047a095411080270eba27fc00f86bd0f7a187c072816b8fb2455a00fc23d13fe1d7410c825f014e127424d848b002600943618273210a1d143a3816b081e0e5c13a812d2d1a038c300801f043a274a0b5c23d069a09541108013004e08643ae8273210a324c3a389ff0dca097c14f943d0dbe05ac535847514b50a7e012823d13fe127424586c3072e126c096827504321d7413990850e8e1d14b468829069a09541108013004e324c34686e10036124c6b280832a0e07043278a7f12562b12139c23d13fe127424586c3069a1b94370825f0936006c139839704ea1e649e496512a0e3592139c34d093a126c40e95bf081509c63a5850c847b095414f827115760cf43aa80a711fe10e448a823d04be1a9435e86bb0dca2af455b837110121cb44fa8ab304e6223cb2c933b15721e4c2d382090c062a34558861b05a221b2139c01b0926221c52f4271922a09cc47f827106ce0a7c12a823d0d4a029c20d875d04321af435d868d0cf62af455b8aad1572180c49587350c3629dc494839b0f9e24cc4568a8d138a54bc42f843113ea035c558492b8836076c48cd17908aa45ea48ac27311fe09c412a966f0dc123fe370829f04aa0acc51d42738dc20a7c12a822104e628ec152861f235a09248ab461f804e004c9ad427384be09cc30f827690db0efc49780ed114d187e14f86e104aa187c1568a5e8c3f08f40ea86a5053e21b40fa8ab70c3e24a4499825504be223c55c896d0d8a1c0443681f504aa088420d949711f711c434a488f883e106c36c92de90db09541108027002621b435d81fe90db09cc12f827688eb076c8ab4273853e09541398a7708ea4702139c6bb156e1af455e827303b645cc1c689c488eb0a7c35e8abd0d762adc39a827304aa08f412f80a7083657a423a8abb08722a3440482d10f0a2acc43683db0b560dc406b952b0d8a1b945588ab92c32496428a927690eb047c85e486d8036124c0418b3a8fb353ac0eb81d915050a7e14f86e184be466235bc4ff15a5114e2298b2d100e2c3a229c80d10022c421eac3d526f90dde4368b29101e2c3a14fc2b704a90a5e2978af284ab0ddc12a87410eba0a5c24e848b083e004c20e80210926009497d9497279a0c3c1a889930f7a492c50887d90a0a284c50d80e106d20324829425586ee0954a9880a70d4a08f415282970dc20ddc35e841f04aa106c37292df08a628ac3488acf1646097c10c86b70f7a223c2188afd14a22c6420e829f10ea22ec44c861f25ba14940ea8a8711eb0c5424c46b788361d8c71a843115f90a7e05386a5047a0a9414b86e106ee1af420f825508361b9496f84531656201c5858a2b0d222b3c1dd820f1646086412f849b0916107401084930d6e1ef430085f9111e067c2c9843115fa14942d480e70642281414f807d02ed114e20e833b100a28bc5908a59164e1a44397860315b6186c498892b107e258496e84530ede2a2c4d8854512ca2bc2370c6b906ed0a5e1bb8297054a08f450a868f15761a9420f841d08361ae434893af156e2ab455c872f0c06186c495896108a62674ac88ab1086214e492b4453867e13b218ec74b06390dde12a8297054a08f435280a7083e106c37088bd0d1e1b943448691275e14642d78377157610e455b8abd06e24cec39a8603101227d42c9861b156624a42d39337156210c407685390a350dde05382a50dc21a3c45e845306ee238e59588011651114e12f82550dc20a943728452911f106c90683df24851b8612a8297054a08f435280a7083e106c50a8a2d0b7a1c5c40686e11442289c372868d2cb21a147d5933b142e1c4451289e90b26169c9a487350c0628744c9861b086203b429d8929266e146a12ac297054a097c053801b0926095450a8a0f111e28b438b880d14421b947d58886911f029c12f82a5052e095450a888f0eba009c10c86bd0d721ef450680e5235a0df4508488f941e285400d84930b7a28ac4078805144228bc97486e5110f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c176807704aa2962138c16b014e004c012841b04e2038c06d874b29220dcc2c28389102e0fc63af878b043242121c4cab1156614d44018e3d1c7e1ecc55f43738026009407183618e9610742824271806a05ac00f841d07c229dc19a873302f21f6c1b3836112c2225c48f8271155d0d8619a94d50a0e2abc088852f133a57845584179814e05ac01a82190916004c4bc8abf10062acc2c28aaf019610e4829838906e628ec5468b130f220d840bc901d029601d47454179804a126c094841d083606fc0bc852507e2416a1b0d0530036124c8068361026a27d4044901d1ef217cc0b7905e92f31e2c3af849b0916107c20e80250f7e42143a58aaf0b12032c974905302520dcc9728a8c87c3029c20e880507c21d2c28543e1806a122c00983e1206a24a44b98075028925ce01a849b004a24ac0968957a7a24d42495c48b0026221a1f0c035014e126c24585891256255c82983e106fe0db480e8a8b14ea17cc9a849578936009449492e902524b9449e887514ea032c549487586da21d249ec9ef019627e2495c41f083a10e4494875f04321efa494caf101962a2a21cc41f083a374421c4403806a05ac053841f002610740128abb10fe100c2c28aeb12322a1c071837f019637446e789289233029c01a816b157621fc2c28aeb003e126c20f841d004a0b4c1ce812d15460db448c8139135a031c6e889298f7e414a09cc74d05a6122c20f841d068a534c17d87bf2bae37646e881391b3924660098025123203721cec74d0f220e743eb4919868a1d3443f849b091600940968aa306da207417b90bd023e281441ac1bf106a448c4ae81331e29207624580131039100e20e88b7080520761d382ed00ee2072201c01f0fb600d424e848b0026124c8e589150f220d6c44683a700ee29440a38403220a0952446c013004a038c446491595d6007c3ed8035004e004c01287d5272e1d3458c8a8701c6032c446839f0402294447fc1dd2051223624d848b00260094096888780ea051a43fc49b0916004c012881716161d7c3c58219210a1d2c3a6858901c62bac543857110db032c82e4829883e50ea0d5c41f0355160e01380130b06080240ec25514a1205e40b8b11100a2c2a40bc80f100e2caa3f7ca21101e28aa3e7ca21100e28ba3b9c5bd0e062c744058b188e071a2408d46e1960a203c58c46df88361a342374621956e075420f80270026106c53b81ff13aa4ebc44d8ab9125e197c30186208d071d9c922464d956218be20e841b1025187e20e841b14fe2a2c5428a790862204c53e461b87b21b6c938439b8036124c04193090db63eaa1a8c74515de0d4420e841b0efa564498b868315fe2b4c592852d0862495a0fdc7450a0906ae3a186850c6500d60b5801f014e27140fd803513be06ac406880713c6279c3a0878b0fa906ae01a89df0356525c4df41ab93a600d44ef81fb02d6271400f8013083a009416d832f0356263c06d839b13c61f6c3a083670a1a1f5440b89cd0f22279c39f93b71386223444a439b85b600d44ef81fb02d6271400f80a7083e10743cd88011772279c1d591cb268e1e843a2905d019227320d5c03513be07ec00f80a7004e004c36a88272692278c3a191cb0d1e1e840ff89cb22f900d60fd816b138a007c053849b004e004c00d8493004a0cec405880f100a278c4e989e70fb6205ca9892e90f16472c9cb83670e961d3404489bd025226cc0cc80e3137e00d40d58772806b0edc2458013033e01d425c82af00fe0f947398f871fc23de4460855b11324b7401a41fb82d62714053849b083e107400d8493004a18140fd89df101e20144e989e70ebe54c4974878b043202244de812913661efc84292e50e9a270c4df8369073507ee0b589c50c0a007c053841f083a1d7430d89d3100e279c10c87bf03f5186e0b589c50c0a209c4c78585139a009400980dd0936122c20e841b129e525c18a89bf0a4a03244e7853120b51816053849b0916004c20e802513c6163c40589df0b771784a4b874501b6142a2c8cea901163e1a27dc74b083a142a260c49b0e8a130221ccdcf0f7d0e6e03f8fd2854b009c009874909f509d61d1930284ab54648e5416b894609540b5801f014e126c009802504ea103c152839306960d041cd8397074a04b406d813113c6277c3fe847513cd0e6e0b582a507260d041a58317003e095413a840f0432029c21c8a51073629543fe8a5908eb1b6c37f439b883e004c20e802507350a9600d849326120a921cdc7bf1376036c0a242a582d63f0c13ac01b09260b0c12fd30915f509560b5801b09260d341c99309047b128c57d416b894608f400f825f059209f4013816b0d0a004c3479338847b05ac12f868f0d0a1a3400f802700265524476827501ca08f45068a3d0fb2095213ac8ed07fa10e4506805b1479097e00f821904be23b413a83fd08720e6c15244398806472a152c3f307f60ff4476801f014e107c009841d004a294452389bb1006202452c8a550ebe54943c585910f7e4f443ea81470e96038a13ac25f11da007c05382750dbe08bc16183cb1dd650f41a095df054a2944523880308721b6c52c427584be23b40b5801f014e09d416586ed07ea08f45288a0d0872291c0e18057132910e6401880914b2052452a427584be23b47e1425f803e004c164825f04ea1f6ca22827c84f7) (ReplayFast.packedGroup 6 0x17ac44a8897114222fc07380ed07ca28140cf83db21fd04c6053880d004e004c20d816b0262141c01a8353026a0bb431786df26921b54099874304fe324c33d8575027a2b745728a7b1582286c57381db0862425a09aca7f01962b82099c035003e106c36f86d50cf604cc27a80cb0c3e4a32099c41b05ce2b02098c80b150e032c2838aea806b274453d80c51341007e053801f006a04c409a8133028e04fc0a291cb02b22cb43d0905d02d7141c4944159803e04c4053813f02d606ac01a8147028a04cc24d802510020eec5448b1d065e0dfc0bc89af035e031480e8ab5113a225c43788bf12560f9408e812902f659ec0ac4179803e04c40538135027e05ac0d58b1d02662a240a38035004e004c1a985e126922bbc1a88c9301961c5c0ed902882d700d4098813f028e0514099816b003e029c55e8a7723961e8482e80c5019626742f08aae827f05e40988741028e1d7401a849b0916107c009841d004a253c03a830f210a1efc3c8812d027e250478a813b1d5104fe829900d027e3a2a0bcc1310e82051c01a801f093a122c00984930fb61f541ad8886828f04cc0988013004a04e209ac1330262004c01281350273038c2f080da826b05ac09c813514ee2af40988035003e029c20f841d028a2ee41d593470e8a2abc2ba886c827304c400f849b09161d043c587d10faa0c3c4a741358262007c24d848b0026009409981350bc2163c0718139006a004c0998025026204d42f080e30916126c2c78a8915de032c82e8571161e0bb44954135826a04c40998013004a036c0a2801f027304e48e541458936122c20e858f0e8a142a09cc0a70f4200d41c3813302d6007c923897307620514897826907c64d0a09ac0350266004c01280db02d6122c4d78a89035e03141bf9053203a0eac9a893d127ae24aa099d497026300d40b5801f014e126c0128135073a04b4098814702662a8c16883b506da05e41bb8b2923960bbc25187a10b5e1d64138813901860e6c0d8815b023e28141ed8fab0b5655ec0ce86db0e12039c0d6833904160abc7d4427186ee2a8c1b68025093604b420d83ab0712490c922968b0b562bf428991b482f3051c01a839d02662a8c1b68131004a126c09680a710fe10e49748a05023e375c3e885910e9a1882099c147026205e409983e105a61d343e84179828e029c4058131026a05ac20d82ef0b5e05e432f8665163a255428c4179828e04d40538377094604c4793839b2761051e0988025006a126c1ce812d026a05ac00f80a7083e106c55d8a8d0eaa0b440a38abd07de472c177872d0f3a1e8440485af156613e44fa837107b6035c2d586c50db62ac43fa81ad0e22082c3198ab70eee180c4ac925924ee24d428a8950828f05ac55d8131026a08643e887490e9a2adc138866d0cbe1c2a099c131014e004c012813304e2038c3b3874b1c7a1f42098c025006a126c1ce812d02d6029c2978abb157e1ff455e84a3026205e41b9814682f305ac297813114ee2aec0538abf0ffa2af43698013004a161407181788263029c0b5852f09462aec55f87fd157a04cc098452f814e00d41ce813503ea14bc4028aab06da086439887b30d0649223d9c41f083a1efc7f287611c8e2c8432f8b268e631cc41b983e08e63009401a849b073a04b42518133028d14be05381f502d61b4c012803509360e74096801f0916004c551836d043210e42c88621074e20742974621883a22dc4464591806a107c009841d004a24642c287bf150e038c57580cb1ba110e601a801f002600943ed89190b0a2a1c0718aeb0196414a1cec03502d6007c0538013004a1644369862103ea1e441ce8fad01c60f845758a8701960dfc48a843920a51886053816b0b221b4c01a801f0026009455d8abf0ffa2af43c8839d1f5a29dc0718aaf0e6605e406587db272e0d9c1cf8621156e23fc51d46d3902e50a22c8c16b014e107c20e934726a20f542c883771576220455e4591806a007c24d848b002600941ce874b01c616243ed839f00ee051c9e881448a5f01dc0a343d585da0f5227cca8d0936122c20e811f025642f486488b30756163c437815d034225944ce4135814e04d40b58403883611c49a2851887130e244058aa310ea28121c4caa710ea281a178c41f083a4b94178934685db126c012812d07ee04a20fac8e31016201459641398936122c20e8147015302a42c741358cba00d400f80a709360094201827105a61d341ce812d0fa204cc09a8805102e128c0a381390b0a26c45788549018e416a09ac2d30e9a1f440b5801f014e122c0098abf10062acc09880770c920e9c50a87db05fa534c19e856d0b0a07540fa899d155e2adc2a481110e6213e2098c16b014e0b4c3a687d1157e200c5598025006a126c00f839d025a107420d8147026204e42c285f3133a2abc290833f0e62031c3698ab08267007c1ce803502d6029c245801302661f6c1d382ed071201dc12a8805147504ce169874d0fa2009424d812d0916004c2978abf151a200c559858501ba04cc1d382ed147601dc12a41339566122c98e81330b22313c76181351d51164600d8493037e27d4041811f0b2104ce85e8f15023e04cc4fa81bf224514be169874d0fa2009424d812d0916004c4028817155616141b680dd068a0e2485e887505ee20d4505438985a61d343e8848b0026)) (q (ReplayFast.packedGroup 6 0x29c28c841f08364ebc2d786650d1204440f88aef292206bc29c8afe83e319942a2841b2bc207ea088cb29014e146420f841b275e16bc33286890eaa26bc2a881af15de04444b581f103f71ad457f41f18836169c06b9351140e26e455341af8d12107c20e874f265a4d1c31c86bb154e07540f8836b13022a220d3c41b12a904560ce811482f3004c20e80250b7504560548b1d003e05e4347868d145a2b4c210811515dd05e60548b2d028e2c949ac817915a64c5c0cdca89163a009c0098a2d03fe15a20bcd359163a007c0138013088e10845778745278207fc0cd41478cf60bba09fc68d1f4904562f084fe8153029c40680a913a60454054813f003e07ec0ce86df111e069431783d90db659647d587f70e221dfc3c9859326924f040a381590772069c50d8ae713422b745498337041203ac29d8178834f10845128b1513522bdc54e8337041203ac298817988620b444f24147942e2b04564899f15862a3c565833704121cdc075875b09ca0b441da8202822b02a409f801f02f2051c0fd81a7022a1b7c0ce81a4822b007c31783f71f560454388877f26921b7c0ce86c5035e285c5608ac915862a3c36b873709ca0b44b0c8aca835f06bc2108a2500ba26a20d7ca1b00ba26820d3c01f27264c5c0d281150e224f020d2cadb164210845784147814e203413f80a708a628840d2868d158a051c2f0805d134906960d28b05033b05ac0ce41a58c1e2884013801326b20bbc0ff8a7f0ad22c1a0bcc0a9027e09fc054813f03f605e4123819d070a1b7c00f81a50cba19ec0d38a6b144a0cdc07b94971505069e39a86a9034e10840d741fb883a1d143028504834f285c53081a7159506be5318a1b15ce069e1538337040e07643019516834b02a40bc8247027e067436f801f08361b549ac8fa5034a53fc1c28adb142e298453c82ef066e03dc3318aca834b2b945008ac91352289454181a701d2151c0eb85de833b4e4c342860682f302a409f801f004e004c20e801b004a1b7c30289bb139205ac0cc842103f627320b5c6bb0355057e535842114c50566500842113f1051620f841b15964ebc50b413f814e202c4ef413581060a6a099c1330dae1b6c2d7820b035904ce10280a7083e106c32d85af041608240d685bd07b249c2098c39b032902a6053880b07ba004c01283870152030c09f837703ea0bb409980db135a52ac06e82f1035e2a8c1da8135140a0f6c2d5952b026104d620e811f02b615b42824133814e04fc1bb81f505da0f7406183871016106c0998a05034a05141dc80d929222a1c09a8afd059e0cbc1f38aa30eb603b444a88970f264d444508873117e59642c9817707ca0a140d64145834a030c1c38013004a038c57582f10aea2a8c1da811f02b504fe0098025027e1784a4b80e2827f004c0129678826316bc0988759014e0ddc0fa82ed07ba030c1c3880b083e10742b68503268e2a8c16883b5026a03644d68339035e056c08f8a050c4e4d0436d8afd035a03ac105830d114a21bc460814502bd04d606183870026009454380db065e0f9c44a88ad10be2814099c3db037e44ca098c759014e07d41bb83dd1016107428293150ea654b4b2c8a8715fa06b4167832f07ce0edc1058895114203b4502811587b63e6a054c0a710160f7400f849b0916106c09881350152163c575813f0aea418c83c844d08de1462054c0a71016141c08a80a9150d0456053837703ea0bb41ee83871016107c20e841b059e0cbc1f3889502b21c24a488afd0a161d6c388874f2cb22c640d683b7026616f49d7834f0b5e045410588a082b30e1c19783e7112e22fc44e886f014e141c2b681f507ba10740d7815f0a161c44b2c81ad076e051605083e4827f029c1bb81f505da1d7c10c83871016007c24d848b0b1e2bac2ba905509463a4c10e813f205e114483d8165209a023c1cd8f7c827f3a4c053880b027e41ec3798216827f075405381f507ba007c35281650c32413458c8773055649b4b2c81ac826b04c409a813f0cba525c0a28507070e029c33d868f0d0a05643d0879f0aea29ec5738a1b15ca0cbc1f3860303b6109444d41598916004c03a8e92828f007c570868508422c1209fc1350262525c0a28507070e007c0538013083658f40a3813f20f2415c74b87a126ea4a1a09fc44d08be418209ac131292e0514283801f083604d409f906320f21134b1e8147870e029c4068ac514f22b0456d86d5065e0f9c317899f113a2b0c0d7883d03cd04fe00f841b19aa15d40a08af10dbe0bb4560900f089a405a09ac131292e05142838387083604d466a857502822bc433d868d05da18bc5738ac1201e10c456e4135828a0f7482a83b1003e0284826826b11d641ea098c131292e029c40583dd003e106c1bb81f505da2504054813515d613dc0638709027e1d4458c842108e2146209fc34503ea0f74245841f083a4d1ca6982fb075a575c0f582630b7a0adc7864135883a1d4c28640a98936122c20e80a882630e1c053880b07ba007c24d848b083e107420d81310ada16342c7814503ea2a1c17682cf065e1ce4062870929222bf4285875b0e221d3cb2c8b19035a0edc09985bd275e0d3c2d7820b022a2284455889512e224ec2f586190c2e1ec44ac87850d8a537c551411581ce03b408a81bf140904ce1db875b065e0b3c0ed82070556) (ReplayFast.packedGroup 6 0x7040e183cf13d626541df811f10be0cfc07488b11166229443b820502e2124403f8a30829b009424d812d014e01540a6848b002601d40379399053e29cc0e1822f273e26c402b8a2e829b122c009807500de4e6405380f51012056c159819b045e053408f8e67013a3ab20cdca670c3628820adc48b002601d405380f51012126c752811f029a16345338f0d2cb24c5466a414d838208bc9b889ec81eb01540548abb16560f3c07a814d130e294447689df024f006c037939914de1b6c093933a829b02a455d83fd00aa2cac25189df05922944a5e8b33154503d60548abb150e03d41fe89df09460e34543802700260b241658a51145607e403781d71db503d654380f5071a277a07ac0a915762a1c06a80f502b626b40a689dc82b72c2c0548abb00aa2cac0cf849b0916004c01281bd140a04a44ef858d00ea15cc0b98aa3077e047c49080c302b505ce1e7937c81eb02a455d805516560f3c24d8025112a22b407a89ad037a281409489df10be4df4551414d818a277a07ac05700b228ac56786912c79035624580130299015605480a70916004c3f081e7053e01543fe8abb01ea2a1c0b980d5029b08bc63b40d5814e1ff454381730f02053406a41738e720b3c3ab82c905860b2c5288a6f14560e2c1e282070662075c02b82df135a22541a588a101ce30e20a6c3c9150e1ce4245802700260094207841106ce0e5c1a4834b14a201dc4ef8a2b03f226b406d819b03ae031441f902720323a0c4be814d04a61ec206ac0a70ffa2a1c3c087570936107c012841b15460f040b989df025a03545158349275e1ab41c98411164629bc1e686c9140a047c85740d587d60dd439c82cf08360cc41158a6f040e035420883cd140a04ac08f88b12106226445281a1123e03b44d68aeb29222bf206ac2cf06220d2c4d680c507ce225406a8203114108ae1988375059e0f2c447839316460d2c10489ad018a0f9c44a88ad114204ac101c0eb140a2bf42d4819683370cb41a482df03ae28aa0b9ca87004e004c00d849305920b0c1658a5103f24c242518a2b03ae43c43498ed681eb079c05480a700aa1ff455d87e1053e0d0407a83930216029c3fe8aa30916004c0b983a100ee006c249825e82e7277c20782c909462ccc528410b86820f241ca840c81eb029c3fe849b004a067c0e081c3140a04a44d689df01d203d455183c9072a39a207ac781083a106c1bd81730b2616742908afc80ab029c0f387e1053e02a424d848b0026009455e8b2900aa066c57780f5135e0cfc2a48203033e070403a8a070252163c4f180dd01d2031c305810b06ce0e5442e8aa7115a1e240954203814e079c3f0829f0336126c24587e681eb126c24981c3001a03d42ff419b8fc2029c0f38055033658f435f81f100b226ba0d3c49d09360c8c1e4843e8337106c238805503e2107c20d819b164a4ebc0d341f1883a25920cdc0a70fc2079c35f8b29135e0cfc0cd81a78d6e28b20cdc65d01522af402a834103ce2ca405387e1053e006c1658689163a069c4af8933116a29c41e588c7021101560f38b2901522af405387e1053e107c20d8a89066a1ccc0cd8aef03e20d2416593af164a080c32e86890d222c7435f81a712be25844998897116a29c41e58eeb00aa0d9c4d782e1018a278a101c0a703ce1f8420d801f2c7a080a0f8c1e7014e1f8420d847103e228b20cdc1e71652029c3f0801f0836066c11589550cee080a115c41f08364ebc5168a89004e004c58e81ff084219b40ed8ad30cfa457a0cdc01f0836066c1158b1d0842561c569422b83ce029c3f0801f083625543448203a9fe1afa0cdc0a703ce1f8420d8a2d033625540f8c05b0d7d066e592841b11f6066a0f3c115146e06740f38b1d022a0d3400f8ad30842572c57741e7833a04541a687e1014e1274249841b0ffe079c58281790dbe2b9456481f103861b541c995e10cf629ac3718af7162a1b242968431252107c60ce86df159226a498d868f00ba28920f3c115146e029c3ff8115069a079c0f882032b962b82101c115069a1f840138013083605e4a4b8a7b0406070c36a839304fe5784649867b0942298c50d8add15ce1b240ed843122fd080e0bc81f5934209fc02e8a1a83e305e456041e7814e1ffc08a834d0eae007c20e841b08422b1498d865d0cf61a3c5658a170412525c53c82cf0662076c0f38ac30a4a5784b4580e7133e27dcb0d83c725ed079e0ed83310412029c3ff801f08422b1439a878109ca07c441f888503ce0b7c115899f06ce0a8c64041f18c061d5c49d870d116a0b3c1688a6114f22a3c16183952879079e199801f084220fc4328a2903e6079c51e8367033e0b1208ac0a90223007c0bc8aaf033a1b7c55b8421155902a600f80a701521f8440081f50dbe05e40ce8ad315de108458e40a981522cb4053811506ee0f74594833b02222c740f8851903f7106c23841f19652007c053841d083619ac2108aef034e257c4b58933266e07c47d58a0729c22a9c0fd881315fd07ee3aa853901da56d4053841f0836081432d85af041610c40d6851b0b264cea0f8c6c50db61b5c0d685af041625620d3c66b0e5e106c276876f135e14e4a488afe8223029c1ee811501522cb41bb8b290676069c08885bd00b614620d7c67705dd0446053841f08364ebc2d781110416186c0d641119652))) (q (q (ReplayFast.packedGroup 6 0x124c22380c101c2067410c875d01aa023c02a801f093a126c0d28a8b0e8a042c21f40c1888e03541a6808f0726067402a801f018213bc21081a514d60f3c9e481ef028e10341648a25162a0d9c52583310cd203da060c44701aa0d340478393033a015400f80c10bc206945728a63079e4f240f78147081a0b2450d8ae706ce2904198866301ed030606a834d011e0e4c10c875d00aa03bc30880c1210a039432e85171362265c4c9836727920cc407b82c9132903be3a281f481cb03541a6808f07260154060805d0916004c00d8493145e03869e482c900ee097a06bc207041229b206ac115014e02a40478abb10122acc2ff80a9014e2aec4048ab301aa29dc19a82cf00aa2afc2c985a70b562ac44fa80d701da02a455d8755014e015455f841f083a1e4c9a394e12cb21b1436b81ad0b5e0f0c10588a7061a24e448295412a262adc3a78aae81af27d455d80e51389035602a80a9157e1d7c053841f083a0b4ca4b8abb10122acc4e280e1210a4d1c3bf8a8d07de035c55880ef0b2616ac4fa80d5025603b40d088b1133a24040f89513155d03be0548055157e023ca4b8abb014e202455982ed01de04c44fa40ef883a107c02a80a9157e03849a39497157627140b080e58346035206bc41d083e01540548abf01c24d1ca4b8abb014e202455989c50836169c06b823913ea03540d0899c81c302a404794971576029c4048ab30936122c3a987e6811f02a424d848b011e03940778ab301ea1634a4b80e081eb067455b801f06a617845578421155a1a343be40e194ee004c012899d01ea2abc070856f0a86032483940f58e8a04fc9e08aad00ba2852077c0e50152023c0bc8aaf00aa2afc3178ab10936122c009801b092600944e2858f0aea03bca4b81bf14ee038c04180750196489474940ef938a2abc0098025133a0374063853120e5039604780550936122c0098025069a03940bc81c3045e163c06e80f507fa03fc58f80ee81ff122c009807502f2126c2c78055292e2bc44f38a8b0aea032c0b840ef87fa0fcc1b3802502f2070c24d81c1025208bc1a6875d003618bc07f832b040a4df40779497026503be0bc819f292e27cc4cd8a751526270c54a80e90a6203ba099c0250026037424d8129026627bc4cc89bf14f6047c06389d882670b44012801301ba122c03a8139006a05c42ba89a113f22b7419980e913ba0efc0994171ac9e3a4a09cc2d1139a26cc4c789cf077e0ccc07481f302671d6c97b40f5804a004c0e180dd091601d424d81c1025208bc305858b13ce26fc4e6898f25ca03244e1837506ca3a22072c08f00aa126c20e8493083603941908319079e0f341e481a707e62c445558a0b0b721d1c2948a8b16020dd4b4440e581ca023c1a6840b0026009407a89870272128c04784c1004a0e5c24d812d033a04cc072801f004e004c00d817102e606644e68421146e09420b9c41b0ae6248451b8217128200d479e8f2f037a112449e811f151d05c6260819d003e2c145708421146e2b12099c49b0916163207ac055011e03940ce820d01ea525c1d740f591da00940b88583000a29644ab817281cb0ff4047834d00aa009c009819d05920b2c10681fd11da039424d848b002600942c694a501ea52f452c89e7071e227a07ac49b004a04b40f380f481cb023c0ce83fd004e0b2416580e511da004c0fe820d07ea06f4047849b0916004c0128129038e163473485e103ce038c07ac89f0c1626ea047c055014e126c01280f51012023c09983f507fa066c10189a5059206f44768a4713a604a47348b331531080e1fe849b004a07040e184a30252263c4d882c902e62654599899a8337029c07a8809011e04cc0cd83fd07ea126c01282c9059623b40948e6900ae284c5068b33136d079e0f389bb06f628e20f3c38f06f2270a0cdc1c10596015c510415d92725502099c403014d023e05380f510120154054808f157e2acc1ea80a701ea2024054808f1566015455f8755033e106c54682d10f0a066c1b880d7037e1b6c36b83ef156226740d685af01d60cfc1de820b114a0c3445588b112ee20f44b593c70266057402c85188337023c07a819f01a9057619f80a710122acc396801f088e18bca278ab10f6214f435285990edd04ce19f877b0c990356012849b025e02a44fa8a8d0f0a27141f7812b023e22c4459889910de05742b68575155e03544ce81f114ee141c19a80c307cd03561df82d100aa02a455f80a702665622047c0a701ea202404780d513a5023e05380f51012126c012808f02e2035414f8a7f071a079c094817282e30f241a083950815023e245801300ea029c07a8809011e2a640a6c22f2649023e012849b025a05341bd82d101ea1d540cf8055014e006c047829f0382070c50589b1077e047c42f833f01d222cc45788a310ee08140b8807f04e629ca047c37b014e03d4404801b09260f3c4c3808f14fe079c041819b26e2299a0f3c335033e106c0de80d7134a2bcc075853d1381066e245801300ea27f408f807f1f060284733408f86f6122c0098075033e1074012841b0382070c11780db26e2023c0ad89ef13220cd406289dd113a20f43bd881313f5056e08f807f1cce25047b7408f8026009406d89ed132e296c08f80c51cfe3dbc0479008829b0dec16880a701ea20243aa819f00aa006c0a68a4714b2) (ReplayFast.packedGroup 6 0x124c0618409079a0f2cb098c6f04f207ac06b819506ea29e452d805114fd06565478a9914ba014626f805081871974348868f0d1208e412988371042040c37887fb00ba126c245802506ce128c1d0858d025a09540618199032a2a8c53a81f71385066601380130036009458c8a8303ee0662061c025093604b401380130036079c061825084ab2c2c53f89d303ef2324061c0c30439065634784df032a277c0d98573227506561e087810cba152caa2895f12c24f0c4a587e902e607dc2c989b3047a0652081c7fb165a2cac56d8aab16422c44396854b09be55144b0894b04ba097c081836704aa2b1a12fc01b09260f341e5961314160144539425d8ff6067c29f82558ae6279a02ac2390692017400d801100aa1bfc59693c9271e0f3c3fb947128462394992425380ba22f4441823d8036124c984961328461bac000801e847302a4375805d0036124c11b93092c26508a11bc05d0457122c0098c76843f483c30c922e841b486c22e921c840f0cec1f688c112c61dac396872f163908169bb83ec8407107420d942083eb106c057925483e72c24aeb932480bb017416580a90dee017416580a90dea1fec009848b058e01dc249801b05824c2411082a3083607cc0ea847300f22bec0a28a3d155a2b4c0cf838505fe230446188bb113222242f58a7910522b2439a86a90c06188c8c2826083e7017416580a90dea004c24582c700ee0b04249801b26121c0c0f8c41b08e601e451e8ac904aa461459f40a98152004455e41ef8022015459641e780221fec5678a8f14f20dd446440d793e60dd44f7405d80ba004437b80d7037f106c03c8473142d035e02e80110dea06fc06b81d502360174008848b0026106c273807908e62b24073807503c7106c239811b00f22b240f18c5528c24ec20dfc0d703aa046c0d5c41b00f211cc56481d91479035e24581bf12ba0174008841f0dea035c414932d2bbe098c27381ab03c6318c0f38f2524c202447f041e7a30a4e120f1d1cb230a39ec04b8f428357126c24581e30b0d035e0d5841b083e017400886ef0ca606fc3fd82a3004e004c0fe82bd01ae07bc58a8b190e5a079a0f7c05d002206fc013801303fa139c13186f50916257424d80e7239207bc6318c510b1a078e2fb8afa8357106c20f805d00221bbc32986f5091606fc4ae849b004e004c4188833103606ac0fe826309ce0af42c681e301ce47246288c6303df46147b341e380221fec5828ab716422c5453581bb066e0f1418386c9278906fe02e8011083e106c8af80e70dde1bd4329811b0dba2c52073c6630cde107c20d86ef0ca619e202ec41f083628b40df8b1d03c607bc073915f0cc62c9432986ef00b9039e0f781bf163a039c5948a2d03b657bc54441ef81ce2ca43468a2d00b62b4a0f1c1bf01ce2ca4013801303fe0d1c3a381e30dee1de20f1c0e71652009c0df80132bde07fa0dfc0e71652107c3a181bf03c6097431986f50c59078e0738685165106fe0738b290e86107c21e40e7945a06fc07381e314e2081c3fd82a3083e106c37786f50dee5724319811b164a1cac0ea81e78cce2b4451941e381ce06fc01380130dea0af437b882903f2046a0d7c47115a5039e0548abd058602a455e8055165a0f3c3af81bf145a0cf43aa82a3083e009c00d8a7100ba081ca7087f3154e1c4416883bd087a0b240d781d52bbe087c59289130cce039c97a8b2e837f06fc00f80a9157a0b245168b1d093a122c013801314aa01dc0fe86c303b23b5c4759160837f28b420d805b15a61bdc23941ad911e2c9207fc15501fd069e1ec969c8347207c1cd41a18a82104a0cdc73f123d05e609e931881c311740704037806e5a5a0b9c7ff05e505c625884b882c71d04171414789d216b209cc3cf2cc100463cd8010826712bca2f413189565152097c10f2ce104ae2ab823681a700ec0694115807a078a085c4af2aad04262558e0a809b01344a640ff896a45c207bc48f093d000e09b800281df17c43f540e1894e4f5206ac46523b1023e018894281133554a25405d8022106c376807908e62b4a008c0d5014e004402e829f0ebe023c070834b27920864044823c81c3035404780a70022017414f81ef01c220244d68057145503865108057134901760fd805c8113006c249834b143d017600880d5011e0154053849b083a006c2498025083601741a482cb03de04241f5841116561afc1e683c91416022409795d10a522c0429c816280bb023c070805c818b106c9a2405d80ba004406a808f00aa029c59586bf145e1cb419e867101de2a2c07b8a7305860e4c207834b06ce26c42a8876f12c2225c4ee80c513cd03de02a805d014e004435f8a2f01de2a2c5958671067a1cb410c80d5011e081c07f834b0216104420682c906ce03dc52c410b867a1d5420e83cd0792069c50584fd15561d3c11c8af116020d6407695b512d503fe07f8a2e81df015410c80d5011e127424d810b0ea21e648428329001a03fa02ec01100aa007c05380ef1656069459086bf145e017454581f101fd0176335841b03b601744d894911602279c29c838d130103fe02e89b081df023c07040e580ae016c4cf40e189460e6c57d40c18fb2289450881dd1419004606a808f00aa03040708a37002103861a683930916004c00d849301c1030606a834d011e0e4c24580130036)) (q (ReplayFast.packedGroup 6 0xacc15b87fb0152006c24981e72612297c410883302d629cc537872d1466257c9e18173015e27b40f985930b2e040c53241f3855a1fec20d87e50d32025402d93ed1fd1079e3fd805d0916004c4478ab9149a20844198b2716461cb4519895f278605cc50181e721c22a7c1cb827a83cf164c2cb810315f106b60d68a70834f01dc15b81a7157a208441b8833165207cc05781e683e72c3c29a819515fd079e0d38077056e2af44108b2d106e2c3c103883316520cf40b5898d05661fec20a877112be25a49e189250bce07cc0f388b8840f164c2cd8597140e040c57f41f394aa2af487085ed154e06cc1cb8391235d079e25a93c312661d64301872f2a5e25b426589490f0e16542ac87e9060a21020d3c41b08e2069c03b82b7036b016c55641af883611cc31a41a7834e05ac3d380770152017400980a1015e02540d78f2124c24fd47ef41af82da0004a228bce82d702a403b805d02d5069e03b805d015602bc25191af07fe2f2a0b5d1cb0002069a054c07700a2017420f841b0d4a02a43fd86f10dce06fc23980790ca60adc1598acb15a62ab451e8821106e20cc35d8adb158a2b3c1ab8ac90f021cb4524860312be259c4b093c3125e252c0b9861d0f5627dc0ea81db06ce081c53c40a98d4a014402e8011015207bc51683cf05660ab452a8a71130e1aec4478a89163a2c9419881db0e7a198c301861d126220fc16f836700ae079c1a589ae80ef01dc028841b02d606d400881ae836b014403b81f300ba05ac20f841b0de21b9c2398653159606d4916921b0c8248c20dac41b0146084c11381b522d24c8c78342138916004c03a8f0e836b106c20f86531596198c383864115921d0c0da8f1283e728b40df86f1002105ae20d807900b61bc40088a2c80ef014403b8011145a004420d805b035d01de028841b00ee07ec9a28a1680ef084c32e805d0916107c009841b03ee016c2398ad3047a00043099325159201dc0b588290c66046c3838a790e2207ccaeb8acb06ea195c547831f06bd084e02e82130dd607ec02d823d000208e4918829b0186298211ec48b0026483c05180751e0908e602e8231812e3eba109d215245a000404b8fce840f0f34009802506820bdc17a84090ea6043406e41f7a42e48bc00080971fa107ae1ff816d003d079e9e981ee836f2c2c2438a66836b107c31c93230c65069e05780951fe50686055912c81873ed4143919c80ab07ec556405181860154028841f08364ebc02e8ad3034e068457f853b0a7214b44d78b292bba2bba0d0c41d003606820d3c05515a6107c20d93af164a014402e841d0036069c2188aff0343068426941a795a6106c94786610cca1a2c59441a1862a0c941214199888606642a48543161506664d281a1135902660cc809915e6153c57e4199934a26b429a89a2832b126c20e84930836148429280fb0b7104d619a958d1fe9040e20e841b01f614a204cc53d0a6e2c2a02ac051083611bc02a87e100a2017408183170131040e02880550206017409a8195083637120cac41f08364ebc3f08221028a2ab40ca820f047e02649ee81d506862b3cb188a78832b1f8424e84930dc62984157891a826b086402880550206088402e801b092606540a28aad03321b1436486fd14c21a9410781a7042604d20d3c7e1133e02649ee81b506720d0c5678a790e5a0e04185419980aa040c02e8051032a2ab41dd87e100221feca9a8983112e08fc04c81d506861eb20cac45b083653fc20d846b24a9040e02e805100aa1f841a4809881af08c44308acb0cd62c8a04cc41f08364ebc24e801b092608fc121820f26121b8c99293230df9015600880510442106c02a8833106e20845958b11107211bc0cc8ada80ab040c0088051083e106c9d7822100ba035c0cf81951036207c9ca809d2c7a01543858abb155a199404c405583762c1c5858055158906560cf822108362afc41c81bb01322c444188b2b0cca11cc56d40d78206014420d819508de035a0cac051083611bc9ca801110361fec0ca41998cca137c2a5929e80ab106c3329221055e299caf0805514c90656028822100ba122c009841b00f24c940a28aad14c22b3c03b82af076e50d411882068207014402e801b09264c2410780c3034e035e20d807915b5030e028963c813b02740da81b7156502764ce81bb1349015633284df08624a12028c05d0456014400886f100ba08f2028c23900a21a44344868f0cba107c20d93af00ba2c945698b29163a01543fd86eb106e20845878b2d0a9655144af8933116a29c4107962080ab017400f80550dca0272028c05d00a21bac372801f013b128c0b6405184a61a4411c83490d121a3c32e841f08364ebc10c80550ff620dc410810300a22c945698b29163a2a9c587854b2a8a257c49993c3116a43844d38a710b2e281c3d78afe80a31974348868f0d1208e41298055106e208408186f10ff60174028819f013a2a3c54e8aa31532152c26f853f0ae6270a04ec3f9106e1e04110801b092602740a28acf15922b14061808313ee54540b98a61130a24dc45a40c3804e004c00d8025037a09444cf837b0d8d02761ff82190036124c0619197235e027406b9309010600040c0820f1c564fa206bc41b1fa611247ea40c386f60dd4245801300ea26fc0f5828080a308e441b86f104a61a441a4805d0036) (q (ReplayFast.packedGroup 6 0x4400d88192a4a102ca18950702fe043463540e981d2004404d8053021b004c012944081d313ec0084005874a0e8c18b83490f7a577c00240c1862e0c8c20440a9893600943c887b7025a2a6a04dc011105a122c009807500220864054874b0fa20b24074809b021a279c52c80c11555043604d8011014e200c1ae809b00220b24074848b002601d44ef8aa314a203060d98b3300de0ff475e409b804a126c00882c901d204b406082190916004c03a841f083a274c523809b153102a610c80a881e70044078c41d0639030610c8011083a0c74054c0250936004416480e9025a122c0098075001a107c20e89cd1526290404dcb3300de0ff46c887bf26f500561b08010801b004400a938309de122c0098493004a01d406e800d021a03cc57d4015802a02a42778011154a026c416801f09ee0884013801302c608840138013074a030204dc0f1002613bc01280e3091601d4008882d02e6026a078c011105a007c2778015154a004c0548221004e03c427b813902ba058e9bc80c183f203048ae415d8442009c00983a507fa07e406089bb056645ba09cc011105a007c07884f7002613bc01280e3002a2a9424580750936006c2498035037a020c094860b12820ff473c40f1802613bc01280e3002a2a9424580750152004400d84930272274c078808302f606f430583a502b904e6008801309de00940718015154a122c03a80a901e2004441680a70036124c98495070586085c2ed81c481e308840138013264a0b240fc80c10c79005627780110026009400a938302720374190800c802b122c0098075015213bc008802501c60054078816302bb03040ae4163905e0b1411782c9264903c6008882f0696070c9d34015802613bc01280e3091601d4008882f0152088424d841f004e10741b38399074a04b40fc80c102ba209c0e18015043a03c44a082191b1a1efa078c41f083a37246e587be802b02a400880c102ba0d2c0138221002607e400d8493004a26fc4e189bb13be0e4c167833105661d544ea9309137a005444a80f1077a228444589b30512059c878415d802613bc01280e3091601d40ae8057131d05761108027002607e401a8e8300ae01bc4ca40c18442009c00981f9083e03043a486b90c7504e69c1882f0026009413a81c301b9049e0ea841f150e076c0eb8b1914a21d2436040e98f220f241cc835e815303a405487fb003e004420f841b275e0b2c73a815d1646049c09c81a716562c642108acf0d221bec35e8a5103da29bc36482a92351049e0088e750596107c20d93af04320d242778013092600943c186ad0746128c1d283f3150e277c0718a510196049c03784a11b06083ca40939e82bb00440748e750596107c20d93af04320d2405487fb09de107400d849302ba1f440b187830d5a12841f9820f273e1244a83822f030252040de895b1c19058e00880a901d20b2c1a487fb004e004c0d3816303260e8c1d28327040208ea0d3c6890d721bea0c9c0a901d21fec00881630746064a0b1c2cb06921fec24580130036124ca1e93090e2606b4008415d80220b2c3fd802700261c3c3a4874d02ba058c0c981a7040206b635e84a304f9069e16587fb0692451c20541938596086400f8011004e004c25183a50f7a080437d80050d22292c2108a3c82c70b2c20f841b275e08641a484930f061ab425083f32cb90576008874d0e921c3c73a82cb083e106c9d78219004e004c09c938f2a621b141b384a3074a1ef41008005149a28d451889bb14961c1419a820b033652244ac40e98022107c20e80e9145e1d7c3c5813902ba288410c86d702c61ca451389330e921d043a6895f144a28ac508865f0a8253520b1c6c50f161d7c20f841d043254c436b8729141e289c3a4874104162894aa08a2a82bb00440748a2f079e02a43fd95250b2604e4362878b0ebe107c20e92e9104627a450e80ed043205aca9886d70e5228ac5078a270e92544c1058a2502ba240a074c1bf01521fec0088163144205ac51584ef0026009432e8193033e070c0e0899301ba27a44db8549067e031c0749383136a28420c9c4a302e62bea078c3cd01e2064a0b9c4a30432007c008801b09264c24161840f014a1ef4000416b803e067436f816b1449058e3fd801f100628ac0ce8163144a1a340b5c421142d02a6008882d014d02460d6859b13d101de0e787b880bb36046de8d950122387a028cb190cce2c52008c05100ba01dc054816b002207bc51682ad08ea29c20b5c07700a2106c0b5865d037e11cc03c82b7055a2ab45308833111e1c1c565416b80a205ac0b98a27111e124c00d9309046d05ce02e822b0926006c041805d00a201dc054816b145a05cc2df81bf00021bac0f381a7142a208451781ad03e6541c05781a083e702bc93141ad8b26165c0818a1c834f28b43fd81bb034e06b20f3c05110361a340ca8a1703ea10c450e41ad837628b451582030e5a0cec50e876b0a6a25a449285e90ae626da0d3c593020628742cb8a2f103618ac5158a130a6a0ed41b7952682e71fec20e841b144220c441b881f14562854517872d055e0cec3c083bb0ed6283c4af93c32a7254d42c986c50536576c2948a1d000202bc3ac841b24aa38dc3218515108105ae03b82b7055a069c0b58173111e2ae441b8b0682e7299c41b8a5e82d701dc15681a7035a) (ReplayFast.packedGroup 6 0x16c56d408d80220864002800d00ba020c05387d10da6021c34680f501c9021e00280a70eea1b4a041c21900221f4420f841b0dde1bd437b88250c660146329808301ce0142041c41b083e1bbc37b8653010e020c104847300f22b2a043c221004e004c27381fd0356457a041c6f70dea1fec1518005083602340cf81af08e601e40f18adb03aa1e3a02ec219001a0014008805d0fa2021c50a87cf0105021e10c80110fa2001420f801b0926106c1608e75275e4c2436980a70dea1bdc31984a1083611cc03c80d715b6051453092250d923da202ec059001a0014008841f004e004c20d874b0e921d043a6805d15762abc55b8a1514ee150416393af1476080455c81dd0eee26048af83670dee1bcc3ed405d80221d343a0874b0e56016400681bb00ba29ec5438a11101e0cec2a0876d058225ac0438a5a80bb00443a0800d00ba1fbc041c0a70dee06fa02ec32f00b206ec008874d0e821d2400682a3058e0b0404180a7101e1b84528805d14de4b741db93a88107009c00682c70582124c00d930900221d243a6801304021bd437b81f080b3001455980590362274a02cc0051566003400880a514fe0164395874b0e921d045828b0b002a020c51081db0121020e16382c1148e299c1db808281232c2c151866d26d206dc15e8a4680b30014559832f04320a8c008841f083a1f4458883bb01221ca43c88a9906d20f9446088990152016405386d31cea06745108b0503b61962054c6bd0d72291c96e8b04814b0864006800500221d343e880a50dea1bcc05393590da5029610c80110e9a1f440028ab3001a009c009841b00b2029c3ed86d3074e07a473a935913a6291c5828a2103fa1a3403781d904822b1202cc2190fa22c441dd82a3083e106c3fd86ef0dee2094319865316162c1402c8b0681232acc151841f0ec21d7403b8b071616029c19d86f50dee0fb431988c1160a258c0484083865e0a8c20f837d07ca230444c92dd05be2c140ea874908790176543837d14a1016619d8205012100d63b28082802b066422195e10a820a5a006c0050022004c012800d013a073400a87fb006a1cac3a587c50e921d043a694ab0f82066408c898f139a275c4ef89bf019240748118619026900d602e8005001a02740e68de500221f4400a849b083e10740128035138a263c4f3809b0f721ed439481b90efe04b484181950672279c24d84930b66273c29b80eb0b2e16c48da913100b2108c8a5409b8936124c3b193f11bda165c4e74035802a0014006809d039a379400880a5083e10743dc803480bb0054002800d013a07346f28011083e10744e9809b1bd600d60548728802b0014006809d039a3794008849b083e107401280a700ee005455989d3006a020c39487911cea04b45109083056e447a01ac9d3000a07340088013004a1d2c3a0874d295602c41b38118802b029c002800d039a02740088013004a017400a80dd006a1d043a680c10da500d6403800500ee379400880830fa2031c4f38af1125200d2063c49d0916107c20e849305a6162c3e8872906b608744f3405d800a00340e6809d00220d844ce89c50026009406e8aaf0ae2031c81040358ae24082006c0050022004c012800d06ce01743a587c50e821d3405386d301c602c406089c5155e2aec53b85710a8200d2060c013004a038c407953115d6277c5438a6f0ae2032c157904c8163001436980111566274c5708b0b14fe06c419d819b112e54c445f8a67055e4e2a04dc00515660d9c008841f083a1fec3e481cf0f721f443b187610eba2c445798b0716160eec19d83e91182258c0488b050c66197434387710a722b12048c72f0cbe1daa02ec01100ba029c9e68083800a00441f886d280ef1d743af86d280bb0034008841f083a1f240e787b900ba000471d80af1c35003600680250022126cab24035819641ca006c005001a2a6c4e289d303762f2a006c011000a0724a54849b0026124c012800d0c160b64af0836101c61d343e885b3112200d454c8a950b2e2aaa01ac005002200d4559836d232e0adc15a8a210c92291a01ac0050022014c1b68035232d014e5588597157d00d615b82b5006a1924521859714b100d60488a2e801b004400281c9259e27144e98035001a0adc15782b5136e26f44dd834f041e1af410c871906561c3c3ee403587ae061c1ed89bd0206279c15789cf0b2e468a006ce010022004c00d80252bc20d844e789cd0a56412c78580e301161d347e487d12a0e4f2c4f34005800a006c2499613013608aa002c09b0916004c03a80110936107c20e802500a60e641d2812d001a00d42088317061e043400287bf043a26ea01ac00d00a6026c245801300ea004420f841d014a01da006c01100a60e941cc83a30136122c0098075001a107400d8493006a06f404180b1116e009424d812d002627344fc80e3152629040ad811f00de298c752939f0566286a058c3ff003e004404d848b002601d43e9816c806b0044006848b002601d404d83a3074a00d43a5802501b6107428687d303d500d6012801301b62734520803500de3a12029c09b0916004c03a801100a620bc0a6840e80a7026c245801300ea00440298409081e030418787b50f5211dc5e5816d0161014e04d800d002203a4570813915e2014c202834d014e200c575413981d22a9400689cd0136))))) (q (q (q (ReplayFast.packedGroup 6 0x55441748115048e51940ac4115a32e40cc8d2919905ba129c113811482331b94217847300f208fc13b815d235e044461692a302323c220ccc19b015e06620cdcda50142387a0ccc0a31b290656374814903273ed4374813f0293025c0a44163812e058a0c3c55b021505f697c8f8081cb12ec072415982b240ca0b9cee90a4215842c7416b8ece144c6994167814246720b1c0a31cd905360ae814c80ab055402a415f815e3dd20aec0af02b7028c7764159a13e46842119198829b46740508ef4829302bc7d7414589de042a09fc095233904e6a46947503bd04d60a18eac824f12ec17e87530f9a163a092c17b15e904868e090a5084640e208fd1df23ba4704885940d207100a603580b900510136116804c823309248ac4111acde48b4113916a821b140ca6541038ab6598a07ec4a709523c9207ac69d0c1903ce7a580e11d2903c605b813b01a103ae25584a91eb103a6a6881d90d55039ea22800f097a53bc072c56502f90376a22800b26ce3e0206bcfb32baa471a066c4232c2a4be2065d487200d031e2f980c68193046cabc40c789b2157c9f884bd00ce026c35186251f150316a719366818312f403380b18abe136c04c40a98eb21d6c21940a780ca53da002c0050f190296002923c813b001407e409b800a548a04cc005094900a60028028812317748a6407789e2553c03b408d8f4e095ca29408789ee15e2041c79706c501fe2ab85c30af901de25486a680eb00f4112405d89e2175408540558aae170c3924035a71201d402e8035222e4d9c005944500a9015e02b80cc80ab01748848055006a445c26184550956441c88786ed0dde444c88c85db0e35017602a86a5015e000488d4055814601545e58afb1da21ba42db4055812e3e4c02e805526ce002ca6e911480eb025c7c9405d80aa016e01a911680b3248c1af4055815e440a029c55f2a2101463d384ab0d6211ecb35403582464422013c7a70241009609e8124804300047e6401fa096007c90984f52099007e27884f32089006e227820c802b12ec48b87d31fb5004e00283d92479004611993df20e9003684491ae800b00440068015000a1b7c4138e7500aa03940b540058042001400a801f014e07ec0288013034a20140298aea802700840fd80150916004c008800d006a01d410c841f004e107400d80250ebe4ba4a9881a30fa20bb43df874d25ca038c02c89f714c209440ad8a8e80b300340d180112a624ba40108015003e016c028c1fb043200443a487d1018a014201ac1fb006a03145674035804207ec0028015003e029c4028059006a069202cc005067600840fd8219002a0034008878b25d254c40d187d12a5a4e5c02c865d0bf2164c02e8021002a007c02dc41b02b2016c03f8fea80b7008400a815f003d016602c822100b607ec00a80110f164e5c10c87d1001a54b497480d70bf20084002833b0b2617bc02ecac1158623f44fb405980b60054008878b272e08643e881fb054a1a541ab805922bd016e008841f08361b5cb0b814880b3005401080110f164e5c02a82190fa2004c3a6800d0346122c012807505da038c4e58211244a592202ac021018a2b02028c005002a01440534035843200443a487d10069014e5678421163100d601a8ada80a32b3c4028ada806b00443a480350d1208643e8805b145d0016002801100a21d2c5578015003e1d2455b842100a9014620d847100a6001400a800d003e00445568059142a1a240284059800a06d2028c051156d014eb1e8005006a2adc00a801f001a00445568051884203c455740358022107c284402181e6003200ac01110560036002801100a200540538825157600140288015014e004400687b70f862acc24d841f083a124c10c88150e521d8c9f88ab100a6024200ac021000a01440068011083e10743fd8077003e08643df80350da62aec3c587d12a624db43a5874d14be2adc557801514ee1084556805900ba285433681db0d99017602880050ff6007c0088219006a1b4c3e8874b155e107c0068077083a1efc3c5936d156e1084556874d14ee2aec00a953114be008420d93af0d222ae43bb820b29aa257c499851f2a81016655b8abb083e106c15182ad142a4ebc3488ab90df61ddc301820b0d8a191ca6a403580221d040028051006a2aec3fd8110804300340028011093a122c20f802109261f1c05380770432492a028c2190022003424d848b0b121d2c00280510ff61f443698e750bc204fc07287ce80a30034008848b083e004c20e80a70f961f0c3db87c700a208643e8872900ea0164043805d2372366471581650142465a02ec49b09264fc43ae87630ada0174046837f14fa2a1c04180918a6a395a046c9df137e279c4e7833b0e66165c29a8302810f126c24993f10ec637b46f1805d01060dfc04d89e681072a2c2cb8a7c80bb29fc1bf89d280b306c40dd89d280a3004400687b70f861f2c002841f083a0b4c3948763062e1d7417c8051013a02640e68de880a3126c245938c801b122c0098075001a004420f841b00b20174041872b0e961d243a0874d010e029c37786f7102a0142043c2210546001400887fb0da654c4166937906ce0e7c04381bb066e203c96d8a87024e4d4a043cabb156e29dc00a92508107017402c8219001a001400887d10106029c36980870d1a0244403808c8123) (ReplayFast.packedGroup 6 0x3ae08a80eb2ba653d4797822b1ea908e623c8237ab9a50bcaca831506265262119cf5111b63d8a117cdad11b6369a115c8db1e9108a61929626844b3d342e48f5e843b1f342c342178c562b8c3e483ac842702dc09d82dd1085084696485c925a5083e7a785c91ec1002600491988417576c26b804f24a601a414c83130436082a106d23720a205e485d420b888a4e74052412582f6524ca2b812484130ea41a281cc835b0d7c3ca81ac840f0ff46d084db030a53c4af28175002e0a3c9e895831d5605e474640a788aa12a477b80a71df9081622a84a91dfa3bec2e181fa840712a48f790ad08fe0194ab1412b830a53c400b93ac814f17540fd407f9b664f44ac18eb902f23a6a028cf331d6a3d7c2ad85c3086a3d32004c051026e080c10082e90412428c8d68009040a081a004c14300ca131c25486990012471cad09507237e470c02280a680131e9c34c814300ca131c254812b00fe106448591bf2ce60022104c2e9167a428c103d03502f2470a102d5512395080e056910680a3086409b80510403025c7d9405184060144a7a91cc80a30ba4100820500a2081c8e6811525d6433493c81610ab6170c21a926e840f497408a925a80a30ba48e693670016570c37691ad2392471c85187a704ae050c2e18050840b574c8e642018402080e05691352ba600d2100d15704ca2574244848f239a53e41488b4a83f72c6ca7d961080a311ac02841a9ab46580ca47413781463bc2043c0b70076156c09b80872832239c0d4933483eb1e9c257861929ae07cc46984852c1107ce257955b29ad05be09d816f016e436c43594c083e35124abe830083df3a6c7a895531ec507b617e95e905ea0d0438887f883d73d9474e95531ea507a622e84f1057d079e223941e835f18640d740cf819e58ca03ac44d00e90146255805108f6121493e84e083c712ac2618449284e4c320f0c4b12b4e5062081c10305764a6a0eec55b1f09033e2a680ce8207040c27984f724bd040e83284f120b1029e3d384190ab6029c45488d91216040a0ecc5c30aae04620ebc0ad012e3e520eac513120d071e42a887c838b0c24aae41c390fa21a4a3541c1899253b40ef41bf89aa243207fc0ff1222521a0b4c5c90b8647a2071d4d902d102769ce809d01c506f62ab84b50b821e9c2bb40db90fa533caae409da616036a011c0230139040e08194db0afd06ee0ba9480836f058421a41b5814602b476941b38bfe44a20d8c4d7009e1f8c26285cf11de068c36888e9050618fc94a956d0889068e26b804f0b9e13343f188f711de1b4448e88e90c7e51242228485034503f695a85cd01fa3c820d6c1ad1cd201ac04c407788ba01da012c03b0049069e25381a682670194099409d801e0272081c4b5020504fe18d813e81d712b407540f58c5203d20d7c03d10f5009e25a8026834f119c38d4133882e04ca0d0c33312f5067603182e4832712dc390413f864a08a208fc035226d0276275809c822b045409f86e903264c8c08f419b9e62173c79541938326059e051816683270674795409d813a14a209fc6e5027d024604881930336439c89e40918122171c8a2419b8ba6171489d41938bca17742e7914a82af482cb0282b1188904fe08f9323027d04d609a91ae82a305446788ce106f6339a0a8cbbd17460dd45d04149838e57040e6413f8dd24c9426a804f034e4c22090c121235d04d609a8f3d02aa3a3a09ac15702a2419a090c811026a3cf207ec4ad01f902462e88090823f052408a91d10dca066ca3881490dd204fc0a491c11c120524b02819b00ce12fca58869b023e453c0418149235e1ba4088823f032611e4090419382921ba4088823f08f22dba090d25309aa12fc033869b0ca230f4925837b18b1047e372819b28e2064c027811f029246bc26a93090342048422386d9285d048609091dc834355440cd411f823e064e0a48192827f04fc7da411f8336019c25f94b102921ba41748567263a047cb0281a1241d052637281490dd202bc8a94149833651c4018819b02921ba4057931f234a089c23581b12332185c0d741b1848e51920d7d197094e21ec16e9032835b1e5c1af41a5815e025c7d14149833651c408a8149034a02bc04b86e91f8906960cd86e9029204540d280af243e48348cb90b1003655442119046829306b43748148835b066c03384bf29621354027898b028e192caca41aba32e0b747ba41a78db2093208cc1550231069605780ad05d2440a03fc4a900fd066e0d2819b034a3bd40d381a502cd069e0d295d3244506960d2811501463bca0d2c0a3159a028cae99664834714442cf419d815e3c1a0cdc11523a106564678efb11e6237a043c4af010d017622e805c810f5064488808682bb054c0ad4115822a057437481e082bb04542178159815a00d208ac1590dd204540b3415982b20456051811526461ba4b32415b8b8a155c08c4159822a4c8c77a411989ee00ec0854115833e1b9421786a5032a137414a80850dd204541b39471047e01e423981cf0332520419683fb02320444626919d056a0abc6168c370d761af436d8c5318b2316c39a830a823302bc374811528e2056a08ac6e9032a1b94217823f00f211cc08c82e92aa204548d78111238205740ac909882bb40e409d8b6e82b346bc86b90110c2e0b7462994a3187504560579153232e)) (q (ReplayFast.packedGroup 6 0x172046d07d2586038496b405d88c2129c0518f612ba61bdca478f4f1ed63db414181a32ae9015e475805700ba3af403fd5d304710176a4782832ba601744758f0108c201fa02ec8eb1d7a010c11a84d7009e5734087840105d602741aa86812b29015e475846100ba015cae98f010472523c141807f8dee129c0f580f300ef068c180405d91d6135c23084a7082e015cae995fb2b9a043ca0a8f0108021a640e685bf09c223c447788cd1df64bf47128ea0803302b40298011043201740518ebd031e136c2af94f50b6a0614ad0824b0be6531caf295070a4a0a34147800b00321c5438f8723290208b43f995a9068a07fc37b863280bb014c26d80110abe002410c80a3031e015ca7a85b5030a568412585f3298e5794292828d08e20a3c38a871f0e460cac31d87f30a1e56a437b8637197e3bf202bc03308c200d476895d300ae3b4c12c962280af23ac21d405382c652bc04b8163002200240569465048e09a41328f931f4200cc25e931d01ce11847b98fbf094e4bf4b4188d11f82215c06e80b71f6204ec16e8057035d014621392fd203213d487c404d884e4bf481884f5231d001625e93d72a7a17cc2af806709b24fc4002805301dd004e27a810701a500460048219009a0144056801100ba00d4009807700fe0ba40198461094e029c08a92eb26ce021470a90ad23fe058400b800b27c6156c2e186cf2b8641048dc93310286051203fc0ad006a0ba40768461014a01fc2e1944f206e04e481d407f85d2554410191d680ef02b401a82e900ee1184253807f098a170c0d3808d019a4bac3768161207e507c855408d967a51bc05486ed22be02348db407f85d201dc23090a92402475470792eb010a1bb414a84c32d0e05848fe8401283e069c81e85bf2625004e056805d006a0044009807f23f204548fd407f815a004402e80350026129c07591f923a6457439386f323ed004e00991f5098a47ec37691f702d2069a02ec0ad00ba574c8878131222d0176ae980ad0022118425382e900fe032c02e80a7a4065544066405d81960ba44c5816108c202942ab812f00ba029a097d41f01db52bc85640a7aba6029c820405d85d200ccaa88b3d215a46e40a1805d23dd029617480a52aa247fa065d5d323f2029e379823880ff0ba4ae980ad00221184253807f014e032c066d201208642bc09e815b0199032e59e946f015346ec0469162814f01fc174807788c21a6403b8417014a237c79d88f100ca233406540a5894e40f405290a880ef131c019807708c2518ca378247296e456a03fd5d323f6004e1748461094e004c1378699082e47d48ae90a71c4a59da009d46f026d004600895d329ea00d2008c18f0b2601f40338461025e00d417481852bca541c03f828f08e2141c00b800b29ba570c73480a7002258a48dc95af19d630548eb88cb119e0efc46b88f32a9a10dc05480ed02ee21e443b898923f2004c876842320fd004e16895210c8a43841868d2d065a1d7c00940a785d2541c00595c300fe05f40538461208642bc0bc84232361029ea83800b2b865794147807f05d2063c0198461098e1a6403b91b10f4e0b5c053895d04ca1234a63822d2856183c0f0903a82fb4a4c8fd95e5051e541c00595c3003201fc0c2818f09b600cc23084a7026e2574132848d298e06ec1168401285607e430794a10852072c46794f2826f457416b91b2825f568409791172b4204c601984c700ee4432097d5a1221d03ae99191f881a359f40e9407faa0e002caf2828f030a136c98e848d025e531c0dd4051809a002403f8115012e3efc04b80ad1f261bb4028809701a203aa07bc4790a0e349a075cfbb098a170c0d38fbc81a31bb40288097022a03aca378461094e0344ae183fd001e3dcc9e8817c81a3045408d8fa708c203444ba93010fb611e46a140eb812e00cc23084a728c651bc1238fa70852234c467894711e63edc2ea813081a33edc06894331eee05e47c240d18baa00cc39d81dd00b9029e8168133213501fe0048051012e01fc7e040a5ab6e033203fc097098e00cc03b8fb680a3025c7dc404d8146002403f8115006611842538219159a0a4426e80ad26ce574ca0b803502c2060c0bd818501d61bb40288db11e6a3d8475b84c30b86155ca0f8e99009a10a446588d711d2434421b85a30d2e58ea026c04b0c1e013459f405189ba0a44a0b818508c201440ca930480a31bb426e8291282e06140bd81612ba6014203fc009043203440b180a31dfe029c0da8f5b00fe3d8c0528f5b0de601fc11c40a59e6e04e47a8407f9b6601a40c29507031e57947a8828d002e002c14780a5080201fa053c0ad01463be43798ebd014e08e41028ef2814f568409580f7014e081c06b40f79d4600cc2ad8ef71dde050c02e40d788f23cb4ad0823681a300244758f01098e23ac0198ef900ee3bda029c4bd00ce026c35084d52a7a17cc9eb80f7000a14740294009a332002409b80d1238a025ca22800b26ce3eca068c1370012080411d823d238a056425e895d00fa5754174915728ca091c93d931f045653bc25e84ab239a46fc06b90a3206a46b434c841908aa43442ae8065016e04ec16e88512a0221c4068423b826e08ec11ed4af239508ee1008137043200248e280ad220e575411c86f7239a12ac03e91c301ae473c23481b12ae908ae018802f2051) (q (ReplayFast.packedGroup 6 0x296004931f1de9027605282a3179e4c9400482a30d8a511423c8041047e044404e88490536030c61b40a5814a00249148f3d295e0024930929b2552118c08192ab0c2603dca37811a802312c400840a580f6002405294af23390296a328247288a00ac00491e12382478c8ed84630d95028e004910a813b002404a8fde812f002479e408d820e084a044c00924c1021e00491c0810b0024935408380124952040c0091e4101ee0048ef480ef0b74078405d897a466a02bc25709ee05540fa405589ee021a01ec03d0d95014e37a85f880a31d340dc404d807e4cc2025c6090131011613495cf26cd00d62b28483288900860839542801302bc004401f897a25742b2826d00f604a4ab2950d07a60d7c0d687110e3a10f424b401989ae3f8a00bd31f01cd004612b86ae80130024008801f015a011400c801703ae00d400084d7009e262ca47811528e2584caed8fe3032d005e00f8019263e011404b80110012005c000802102be554c7e44017812e00447d78011003251c48cb8045022a005c00f9445001e0024a32931f01ca002c25e8cc500661184253804b0e021af402685bf09c223c4466842709de163c639856101065014b09930903ca0a642b5831308e20bd40a8404da88a002c25e858d092a5014b09930903020a6418993290291012e08a87c70bee529c24a80832c264c240f6829904360544378824d08e5011605680112206007c0228097002257547d74045812e02b4051801f0022002475f8e6f02da136c0c2824b2bca04540ba9406804b111433e8440803f0044b26801f0022468200fc019002200240198461003e025c01280011f5d009625f9471263a465c01282e91f9a07647ba4025a32e00948048055217100968cb84a7004a40ca00fc0110012007c0008230803f004400c9471097e4c74991811500121184283801f2b5e233c479804505d2568410684712a4246ac2fa81e9233d01160089197012e002423084a7034a06ac7ba8fc902aa004a00cc0a300223bb200bc4c7098a48fa008c017295e0864004801100a6005c00c807702b2015c00c931f288a002c9b3804b00ba011423084a7240e4a64965907f0b9e0752025c01900ae5114005936711f20204a22800b26ce519412382e9263e53bc25e895d190616fc0268461094e5a0c8aa84e111e223bc9e785a500a2012a040d4450016218ca32404d809a481a03bc219001200440298017003201dc0ac407f897a559a03bc21900120044029801700ae006498f84bd12ba1184a2294650bee101c00592a7259e091c9b38863092a51342c684ef0e961e6cad788cf11e623e425384712776045c285834f06a61c8c32d863b0dee0d5c270915f28a6084202bc0192baa056200cc4bd295a02b400c4045a082481407091ee803312f44ae94ef263e574c0228019291e0a0ca7784d71fc6574c98f84bd12ba11842539465048e015c903804d23724b2c8ca907f05ba43b409d8012809b00cc23084a7009a233c47983012401015e23084a700ae012c03b90a880af1184253805700ee46d402e84c708c2129c20b82d70b4a042434c893f298a463202bd1bd240a0b5c8b24051898e129c20b82d70d3253148c9404ba1de46f416b909c803300cc23084a72baa006488b804b11e20144496914905ae43e2028d15105ae4402025c8cd00a24452022d4ef09ae3f8c02796131316574c02286f7047211e40cb80fb2b290116a4780c10dee1824126401780a600440048219002e02b40518045022a012c253805704663cda02bc115008a012c01a86f30dea015c23084a703d603cc2e7808503f6035caa98e8c80af045425388f90de6118437a80330196015c21384ef00fe16fc27088ef11ae02040428b1b1de5021679988db1e9902061c18f5e80ff5564a26948280af232c46788d711e613841128b1b03363ce2025c0a3008a11843798115094e1bd403f8ecd1da63b540d88300808b02b42af84bb022a011401a85b5049617ccaf2818f2772161c14794fd05390116ad093888033406c8d8912b01c246f200bc0530022002410c8019015a015c00b804501463cd474c8f61006611842538f4f041e012a022c01700ae00d4022808d11d6033477b404591d61bb40f7808d008a1bb434c88eb08c2129c20b8081017e0292040c235094e1bdc9f581eb050607c2022c6ed011a23ac47c804503dd012e27a8f1e808b23ac23084a70d3202740658089010216fc2fb828309c258fc0f5401780ae00d42538417002e028c9fc8f611e6a3adc0228f4f041e15740db92ea808b4fe47b08f351d6e3dac032855d1e9e11fc0e0401780ae00d425388eb014e011405480d326ce021414a80170096032ca0140d3894e034c79b88db1ea1034e0668f2d2abe3d32066c4c5094e172446d80cc819708bc6d040a99ebe3cc46d6955f1ec64d9c0428295002e012ca01404591d64fe40198461094e2cfc21488cb11ae02a4262809d01964d9c0228ef70b922bb4066c1a71e65032e79b81df23e102a62538461006610a446588d711a620ec7738f5f1e623d2c11384c32a9a19d429a81e2814f23ac9fc8461094e105c3768efb014b3c0405280650aba596c32a409d88c2129c04e80a59d5e236c755409d8d32129c20b80650aba582ca8088cb0b924bf4771408d91d63bea02ec08d25a9015e02e805700fe028c768405d80ae) (ReplayFast.packedGroup 6 0x6e421180f702d1040e00286ed0a0e11e40ab86ef0fb634ac0048086813751bc0ff406780ce12f404d40f792ea1f6cb524005a93a001205dc4f1017604ca02bc219000a056411d80cb010e015c0ea4017802e1bb408140e98f461e9c0f840cf82b213c4a4688d125fe06f40a2405184de03a200bc01700fa022c081815708f251bc08d80e9047604dc0ac80cf0f4e2edc6a187db080e34841b6837f19da014467240e982362cf4074819d011103a60ab800928c203da00bc15708f201f404584bd002e03a466280e6820702540ad40e9897a53bc98e81450476021c0cb810303a9033ea3080ce802f055c23c80172d32039e08d823f0222314c06ad46103ca033e30a80d28177050c0cb407d80fa4c9403d803d0115024e64e8b350a7a3292045c093014501ae0f185070376044c06a40158aca01ac04c810d002901ce29094e7017500ae015810880c715b425b8171046d011e2f185d903e1010627981e080270b74009402b8126028c045802a805f074c43e817c805701cc0158041005e01ec023846500c602542ab85c12aa206e408c80c1a8e208ea05ad32300f501ce02094af00f500ae0cf807d011600aa037c767194a01bc5dd4063812a06ba020c041010e086c03e819f00da00ac2578417005e018c34c81451cd6232ca464047812a0812020c09500fa01049929509082e067c03e802f230a07bc01582370aae523434c84cf11950106102803d010100ee279887d299e039a017c09502ca00eca38807d033e0594036802b010e13c401d823b291a554446888570082011c0bf8567025252bc05a802f0371011ea4688d110ae08ec257819b049a004c99182dd019d010643e81d48077025410d807d033e0594036802b010e12bc20b84d100c61a64023948d119622a42ad803b008200fc7bf95c302d101060cf806d0056523446a829311a2215c46989470066119402093d1001e570c0ad404182d2066ca378107019e017c11380e903561bdc0bb403b80fa067c0b2806d0056021c25784d100c6105c34c948d119622a42ad846504761e9c01d8f7f02d251bca318041030500ee03e819f02ca01b4015823b0f4e021c25784d100c6105c34c948d119622a42aa88d110ae1194278803b02fe04a400780b5005e06e4a37807301820106123884c805f0554017403b847601f40cf816500da00ac04384af09a2018c20b8699291a232c454855b0aaa23541498033008e11943628169049a066c009873b0076041c16d85d700822574132805f02ee122411086f70fda07e43f88215054106762b681eb0236034c0ab81e5167a18540f084f301ed033e060887d030500ee27881330182060c01d80ce827f08b48af80570449040e0198102827b0fec104402f805e540a009c465002504ce12b81f481af1b5406b4023862604fa00ec01d0045033e34c84f1095e105c26880630ab604cc09e80b7033a22a442d890b019d067625a819c840f1a64ab141f78a262374484855282df11944264165811601ea073c58108fa15ea06bd3591f4a037a01ec21b02ca021a015c159014600f4015409d84021194102403d810e11940af402b807a01ec98f812f00560254a57815a805712f4a229465198a00ac123809504aa02740fb80cd040a1a6410f8844813b511401584bd198a53bc073823b013a17dc12c409d82de077406b809d040d05be12e8211041a084c0ca85cb02dd09760ea8145010e040c04e818284b312f420392a703924b3c9ec932884ab519412384bd198a54f49eb879b0e960964285871f04a909660fb80cd040a1a644264255897a54f49eb874b29de1bdc3eb4103820e13d405b813b2ae221a44b740098012040a090c009024104d600481348223002408842538012580210fc009043d0036004800c84a300241d9424d801231a2124c0092545090e004923484830024b2b423d8012587a11dc009235d08e60048f44846f00247a142358012450a119c0091d8d08c60048eac845f00247a3422d801241aa115c0091ca902ce00480b2844b002495b421b8012478a109c0092561084600492b8841f00248a0420d801241b2103c00925410816004920e8407002491842018012489a0ffc009245107ee00492a883e3002495741ef80123cfa0f6c009227907ae004926683d3002493141e5801249920f1c00922590786004905883bb002492f41d9801238e20ebc0091c750756004903883a7002483441cd801241ba0e5c00920cd07060048e8e8377002480f41b9801241220dbc00924d106d600492b28363002495d41af801248aa0d6c009223906ae00490d6834f00248a241a5801244ea0d1c009218d066e0049010832f00248524195801243620c1c009213105f600490d482f300248694177801243720b6c009219d05a600490b282c70024916415f8012476a0adc0092339056600491dc829300248e841458012477a09bc00923c104c600491e6825f00247da41098012479207dc009251103ce004928281df002483040ed80123caa075c00925010396004921a81c3002472640dd80124a2a06bc0092301034e004917a819b00248b540cb80124562061c00923050306004902a815f002477040ad801237e2054c0091e11029e0048f40814b144c69a409d8c32095cb11403d801202740528bcf25363cf495492292aa251bca3192612556460c12384630079)))) (q (q (ReplayFast.packedGroup 6 0x25e09f81fa812b0214091822a811b119c3098d4280471e9426684af00465022045c06300d323ac504402189ea0082029c06900ed00ae0158076807300cc2279476805756840158013011616d4029802b09b6063ca2c8038811700ac125801280a7022c26d802b0026157c3f6802b030a136c0ba8052811717d420395048103033405080ae80a70a64af2404181420202015c11529ea00aa01cc7f30322022a00fd5512646007c05180cb022a004c0ea80c10032065c09d808705ba01dc1b393f52baa5194a57800b028a056c11180390262422c37884e3047e2daa01cc247016e04ec01c82dd07be014c078804110a2224c97982b928b65302029c4f502bd007e0ea819f010e04540af846500ee02ac0ad94dd001613d400f94b910ce05844c594f100a5007e0cb801980ae03041b3801f01820d9c2b280192aca003ca22401980320176493807680334c7c03b82e900ba044c060836726461594093811d097e17fc00c856d06ce11c49a2815112460d7c8a3808d0de20442046cb6f18b22cc461d82410341022e1ec94168113013c2408444810b494c0704029805201ea041c069016101f60a5814f012d0016b1c8144800700140014077800a04ba035c42d085612cc22580ec8027001400940679d9207b202bc005022a004a028c6990211011e258947a8083214c0ea8197007201da011d4e5004500be101816328e60332014c24f02b5008e2ab9478804311940104013825e000e00181588013027c0d240038026057c0178003004600a4174800900b500a60af8013005e008c0018029033e002612081130a0e00242389345166d00a60af8013005e008c001805b00da0a8c283800908e24d14059884f118a015c11d83fd2b86347c00582ff2a0e1fec2eb85f91a49008e00194af167a08ec01182e927ee016c23893450bf61764b25402380460524091810880472cf411d931d28de518c244821b004605840c28253028a032c2e080bb086a020a011c2bd282d000e028819f0006044c12085070012011c37b80408007135c011898b24a6013c10c8b3d007e08ec00180b9031200a4998946f01a1000e028898b02c252bc0a785d900fa07ac0ca9597000501464c5816100ce014408981bb09e6041c03596390a0e17ec0f685c1168901ae0dd908300d6079c0f140519316058402794af05d2541c2838009010a02244c5816105d202140c082192b9a013ca8384d7049a014413486f70bf2009409e85230e3e06a2044c253011208ec02886f727ca17e45e040898f4e42d4043408583d60654acb8e6280cf028c59e823b009e52bc10c82e92a0e5734aac85bf00ce050c0ca80cf0345019e129806700fb1cec043406783d6565c04440639d9208ca017c01302be01ec017803a80c3018404f811e80c3048c04f823480a707b40da810501e500ee04f80a2805f01f401d8063005e568c493807b00c2019c0a9808a805f018c01795a100f607540848061032e086c0a4855b10fa5954428402f80c600bc0e0823104a2036c0f7402f812a0184129805300ce021410980f3005e2144b2a81b4810b13ccaae8769121e071c0b64067839a08340e9820701dd014e129898b02c2021201dc03b07fa019c0bd812b00a5019e03e807b011a164c08481d5032e1bcc43e86b300cd0236046809582a605040cd408d896e02340b0898b01150236129808583aa070c0cb403b80fa04d401d95a3025602140e080ed03de041c22c81f703bd021625b95a3011500ee03e8135047601ec0428185031e59fc2df85f503aa065c09887a50075021604284b7011707540a2946d02910216ad0898b02c2094c0a28197096e07140ea407d807a01f41fe808502f63dfc029c0530391021603e83fd0432022c0eb80810346050404681b704d61bd410b85f903d24f94aaa808481170ff4232808a811b136caf2818500460a3cac1408b89e201ec0cb81930b7e1704a82814480fb01f401ec03d00f502262788033021642d42e087a7042501f6092812102121bcc043948d1196234446b92ff25c6019e0a281372b422c6c0a44047808e18045a240138026504a020c15708f22cda004c0090081019605580a28027004c015403185d201ea015c001010d004e00994710299004e0af80130476059c0008089036e020410281eb05d24c3c25a87a7034624fc4a280650ab6050c97f96550afa020c2e095a103d1004e00981670169004e084815f02ce032c015823b0026025c0ff80eb05d255441118459009205e404681ca802700ac018823b268a004c1748057810e07542118196806300acaa880a901da00c4111808100921164a4684f10272232c46a81ef11ae0a4c7bf960f00be08c40908537030d00ae0ac802b00f6135c02782e92b4212040cb8145131611140ea84cd0b8205842d040138476070409a808101fa004a015d55100f5005e47581ac800b057c01581150436025411d808b00fa005c002805700ce3dfc0ac80870f4e026c0cb4067897a4f5c03394bb018e1e6c34b824703b205bc0564057800a005c03e808b00ae0256002807d012a021c04e846501ce1bb40ad40e780a211e4073409da9de056a002c0950009026e2ad81432169001600b807d01160864002809b1efe51bc0b4820503fe156c258948d09e209bc468823b25fe469a04dc219000a141c137823b01361e9c0818205013a) (ReplayFast.packedGroup 6 0x13bc0208115006600d401c81ef046215740334039805610bc08a88f9009212cc01c85132c550106000802e806717dc28085030096529c3e389530ac608ec1b1815105d6259403a853280534c7c017800121164c7c000811500e2000425d858f0f7610bc0068043005601cca4a8115263e018c03091870c62074407a80290cfe0912014c6bd03f90036024802b085e0034025931f00820004019844f022a11c40af807703be144c46c88e1119a0a4c014806b09de422c06f810129ce017c65a804708fa157421481db030501ae015842f0002045447c844f0066012401c95ad00d611f405780670c2e1bc4053402980820004217800d02be4c7c03b851308e200ac08a88f9009200a42778ee901b200e423e806d0bee1bc4af7853280ef00ac01380a103dd01d6afa95ee80530104000800d02be12ec08a931f211600a43e9858f00e315540234029885e00340208001097600ac014852711ea05ca014c23b085e003402080012116525c0af84710976113c98f806d0aaa163c24c86bd021e00a4049406d80020454023c0470142019e01581ef04720b5411740478056009c01e82d500b501060068035a63e00be0208044801b0124217804708e601e40068067005e00d406981e500da5544020406d8192086a01ac049008e00bc00081152aa201c407e80a1014e01d411c402f806a01142578001022a00ba023c02b085e004ca9d8471008e1bac08a85f90c9e00040ee81e90a2601b469740038006022403b407f8006509403b407d810a01da038c003010100a6001802880df020c03b402f800600ba036c0e300ed01a6001820b00ed019e001811080c7000c0cc401b8006006a030c003039d016e00191aa80b35a1c03b4055a1d201da000c07700060002029d65f00ed0146001936b00ed013ea40807680974fe403b404789ba01da022c003040900f60018202806f000c1004035800607fa018c053013100b600181b8804f000c0d74023800606b200cc00302d1005e00180e4801b000c11f400b800602a2004c4d700ed001e02780768007000c0158006800700243798002800b11e40084003810e000c0cb84790012045400984bb0022002408a88f90292002408a815f08ca0014259800b028a004c016804903be144ca3b88d909de211c46680370c1e3fb411d824900e1002e0a28009022a004c25d815f000a000c006847902ae002c00b81a3033612cc71088cb11ae077c008816c802f057c002808700420752008c07700a6135caca942f291e262c0a3804a801b1bcc004400b826e01dc021800904ce045432e8479212644e403b8009022a1974849815f08da0514009800b00e61bd407d81b101ae05aa005c0770012045432e909302be11b40a28013000a01cc37a80d708ae01bc06e4009800a086c4758086800f00ec002c005002e01ec003821b0012032c043800b167a08ec0ac87a70006065c2ad800d048607ca005c003010e1864051819702b201540ea40098196000c0cb94ef04764c7c10d800901460754084808f0d3221644a38011010d0026a77823b04364c7c37786ed02620354051884b03a9001e002821b002e032c03b8005002e01ec0038003001605244c5948f02c20af4a318008800f01dc01594ef000e4fd2005c07b00ee00ac0018197028a006408486ef0dda4d9c0988137001618549fa95c302b208ec2e28026803300ac0a28003032e157433981370dee04c416a815e802f51bc03d4009832e032c0ea80872a1e0562003c07700164d9c001821b001223e40a2819701960524043844f000e59da004c0771316058411d800b26ce00fc0018109028a065c0ea80870d32133409d8417008d001e258841700a25312002c01f00f5000e002807b000a000c08a80ad04b601da001c077002e001c01d80bf006a568c03c802b000607540438159026205740a2400780ee001c00c817b010e01a400282190012135c055801589760052004c077003205ec03040078062006403b8017047600140bd8007010e0584084803d0046002201ec07702f606340028066806301dc00c817b000a016200cc01900ee262c02d401980ee005c0924007847a01f4119400580ee00c413282e90032005c11d80350006046c00380d5007a1f6c074800527ee17f40488d6a807b01dc01a80190006031437c40078032086a002c077010e03a408d8097014607540468467000e11cc00280ff018500c603b82e90032005c00194650fb608ec01a946f124e046c10d85fd012203a406a8d6a802f01dc01e80450062005c031405d931601da018c0770062005e03b803d04b600f404f811500da005c043403d806a000c37c8077007a05ec009805d000606ca02dc06100ed00f603b80130fbe00f426b80bd000615949f0803500b60ff49a68117068a57f437c403d80ee57c4009403580ee00d437982e90079016e03b805b000601742ff807f0139022ea478076806b00d4001805d0bfe01fc379808b010d0166001805880d3025403b4059845e027c0d340358dda004a001c0030dde004a001c0770006159404d80870dea02c4034808b097a511401a800f031604b4145805880d301a498f806281631bd4001808729de022a04dc07f0006026a056c0870157027c00b400380ee05ec20392eb000617dc0e4407fa9de01fa04ec09f00c5005e1518233002e083a04dc03b00f5)) (q (ReplayFast.packedGroup 3 0x3b4050801680070864002805d010e000401984bb022a0024006807d002a01440018229028e01bc2d4851d021a087434f4005802204540008035000a00440158007037e4e74b2181150002003403e802f007e016407c947f00990046009931f0082001401580070012003403e8219004a004418a8321064a013a008c4bb28fe148cad584e90061001601480570022011400084bb001a001400b4011802200e400680a101d9004601c8479008212ec0084039a63e00ca006c039001a002c00f8028801b0034032403980760036006803380260454014c001010d00360af931f00960034021802b085e116403984710052) (q (ReplayFast.packedGroup 2 0x2c001802d000a00640108036800b01140008115000a0024045807f008a000400f800b022a086404f802300aa014c1e8800f00d100162b280450002007c0058115007a027c011802b00aa014c013862b003a529c02d87e3008a000400f800b0036005c04f80230056009c01b84710149000e001800d0072) (ReplayFast.packedGroup 0 0x14801f00f602840228001022a004c0228001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34180 : (runProg 6 (evenMask 217) (s34180,get4 s34180 0) p34180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h68 h78 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34180 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3268,Z7162,(R u1 Z4 1)⟩,⟨Z934,Z4232,(R (R Z7625 u21 21) u85 85),Z934⟩,⟨Z1649,Z5216,Z1649,Z1649⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6402 u21 21) u85 85),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z347 u72 72),Z3510,Z7293,(R Z347 u72 72)⟩,⟨Z1147,Z4446,(R Z7770 u104 104),Z1147⟩,⟨(R u37 Z1879 37),Z5432,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2681,Z6902,Z2681,Z2681⟩⟩,⟨⟨Z565,Z3719,Z7410,Z565⟩,⟨(R u27 Z1364 27),Z4648,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2150,Z5680,Z2150,Z2150⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z6969 u21 21) u85 85),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z755,Z3881,(R (R Z7539 u104 104) u108 108),Z755⟩,⟨Z1513,(R Z5090 u78 78),Z1513,Z1513⟩,⟨Z2355,Z6032,Z2355,Z2355⟩,⟨(R u57 Z3106 57),(R (R Z7055 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3299 120),Z7196,(R u65 Z30 65)⟩,⟨Z989,Z4288,Z7656,Z989⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨Z2565,Z6470,Z2565,Z2565⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3572,(R (R Z7321 u21 21) u85 85),(R u8 (R u4 Z365 4) 8)⟩,⟨(R Z1200 u85 85),Z4502,(R (R Z7800 u104 104) u108 108),(R Z1200 u85 85)⟩,⟨(R u101 Z1902 101),Z5467,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2738 101),Z6918,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z622,Z3758,Z7430,Z622⟩,⟨(R u91 Z1388 91),Z4692,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2217 u108 108),Z5711,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z6993 u98 98) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z778,Z4088,(R (R Z7572 u21 21) u85 85),Z778⟩,⟨Z1537,(R Z5117 u78 78),Z1537,Z1537⟩,⟨Z2404,Z6068,Z2404,Z2404⟩,⟨Z3172,(R (R Z7082 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R (R Z7224 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R Z1039 u68 68),Z4336,Z7683,(R Z1039 u68 68)⟩,⟨Z1813,Z5356,Z1813,Z1813⟩,⟨Z2600,(R Z6548 u98 98),Z2600,Z2600⟩⟩,⟨⟨Z455,Z3616,Z7349,Z455⟩,⟨(R u120 Z1234 120),Z4556,(R Z7822 u108 108),(R u120 Z1234 120)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5496,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2797,Z6935,Z2797,Z2797⟩⟩,⟨⟨Z680,Z3811,(R Z7465 u104 104),Z680⟩,⟨(R u91 Z1421 91),Z5020,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R u121 Z2973 121),(R Z7012 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z813,(R Z4142 u78 78),(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),Z813⟩,⟨(R u27 Z1566 27),(R Z5158 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2436,(R Z6130 u98 98),Z2436,Z2436⟩,⟨Z3195,(R (R Z7105 u21 21) u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3434,(R Z7257 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1121,Z4384,(R (R Z7742 u98 98) u104 104),Z1121⟩,⟨(R u4 Z1831 4),Z5398,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2650,Z6702,Z2650,Z2650⟩⟩,⟨⟨Z509,Z3651,(R Z7378 u108 108),Z509⟩,⟨Z1330,Z4596,Z1330,Z1330⟩,⟨(R Z2032 u56 56),Z5588,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2850,(R Z6951 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z724,Z3859,(R (R Z7498 u21 21) u85 85),Z724⟩,⟨Z1496,(R Z5070 u78 78),Z1496,Z1496⟩,⟨(R u101 Z2307 101),Z5814,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7028,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z908,(R Z4182 u78 78),(R (R (R Z7608 u21 21) u85 85) u104 104),Z908⟩,⟨Z1622,(R Z5182 u78 78),Z1622,Z1622⟩,⟨Z2452,Z6304,Z2452,Z2452⟩,⟨Z3211,(R Z7131 u98 98),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3276,Z7176,(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z4250,(R Z7633 u98 98),(R u27 Z945 27)⟩,⟨Z1653,Z5249,Z1653,Z1653⟩,⟨(R u121 Z2525 121),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z352,Z3531,(R Z7299 u104 104),Z352⟩,⟨(R Z1169 u21 21),Z4464,(R Z7774 u104 104),(R Z1169 u21 21)⟩,⟨(R u101 Z1889 101),Z5445,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2686 120),Z6906,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u4 Z583 4),Z3729,(R (R Z7414 u21 21) u85 85),(R u4 Z583 4)⟩,⟨(R u27 Z1372 27),Z4662,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2166 u108 108),Z5688,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2924 57),(R Z6974 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z761,Z3886,(R Z7544 u104 104),Z761⟩,⟨Z1517,(R Z5096 u78 78),Z1517,Z1517⟩,⟨(R Z2377 u78 78),Z6044,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3118 57),(R Z7060 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3303,(R Z7205 u98 98),(R u65 Z34 65)⟩,⟨(R u4 Z1008 4),Z4302,(R Z7661 u104 104),(R u4 Z1008 4)⟩,⟨Z1735,Z5311,Z1735,Z1735⟩,⟨Z2574,(R Z6494 u98 98),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z369 8),Z3578,(R (R Z7327 u21 21) u85 85),(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),Z4510,(R Z7804 u104 104),(R u8 Z1204 8)⟩,⟨(R u37 Z1907 37),Z5472,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2771,(R Z6922 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z666 u78 78),Z3775,Z7441,(R Z666 u78 78)⟩,⟨(R u91 Z1392 91),Z4724,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2222,Z5758,Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z6998 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z784,Z4100,(R (R Z7576 u21 21) u85 85),Z784⟩,⟨(R Z1547 u78 78),(R Z5132 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2415,Z6080,Z2415,Z2415⟩,⟨Z3179,(R Z7087 u104 104),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3376,(R Z7230 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1106,Z4346,(R Z7693 u98 98),Z1106⟩,⟨Z1819,Z5361,Z1819,Z1819⟩,⟨Z2618,(R Z6564 u98 98),Z2618,Z2618⟩⟩,⟨⟨Z475,Z3620,(R Z7356 u98 98),Z475⟩,⟨(R u120 Z1242 120),Z4568,(R Z7827 u108 108),(R u120 Z1242 120)⟩,⟨(R u37 Z1969 37),Z5506,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,(R Z6939 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z684,Z3817,(R Z7471 u108 108),Z684⟩,⟨(R u91 Z1425 91),Z5029,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2239,Z5781,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z7016 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4152 u78 78),(R (R (R Z7593 u21 21) u85 85) u98 98),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1580 91),(R Z5164 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2440,Z6178,Z2440,Z2440⟩,⟨Z3199,(R Z7111 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3445,(R Z7267 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1135,Z4398,(R (R Z7746 u98 98) u104 104),Z1135⟩,⟨(R u4 Z1836 4),Z5405,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2657,Z6886,Z2657,Z2657⟩⟩,⟨⟨(R u27 Z518 27),Z3666,Z7386,(R u27 Z518 27)⟩,⟨Z1345,Z4610,Z1345,Z1345⟩,⟨(R u121 Z2102 121),Z5616,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2889 120),Z6955,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z733,Z3863,Z7503,Z733⟩,⟨Z1501,(R Z5074 u78 78),Z1501,Z1501⟩,⟨(R u101 Z2320 101),Z5840,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3073,Z7032,Z3073,Z3073⟩⟩,⟨⟨Z918,Z4192,(R (R (R Z7612 u21 21) u85 85) u108 108),Z918⟩,⟨Z1629,(R Z5190 u78 78),Z1629,Z1629⟩,⟨Z2458,(R Z6324 u108 108),Z2458,Z2458⟩,⟨Z3234,(R Z7137 u104 104),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3286 u56 56),(R Z7180 u104 104),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z4264,(R (R Z7645 u98 98) u108 108),(R u91 Z970 91)⟩,⟨Z1657,Z5256,Z1657,Z1657⟩,⟨Z2547,(R (R Z6436 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨(R u8 Z357 8),Z3542,Z7304,(R u8 Z357 8)⟩,⟨Z1184,Z4478,(R Z7780 u108 108),Z1184⟩,⟨(R u101 Z1893 101),Z5452,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2692 120),(R Z6910 u108 108),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3746,(R (R Z7418 u21 21) u85 85),(R Z612 u68 68)⟩,⟨(R u91 Z1379 91),Z4672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z5693,Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z6979,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z770,Z4056,Z7554,Z770⟩,⟨Z1524,(R Z5101 u78 78),Z1524,Z1524⟩,⟨(R Z2381 u78 78),(R (R Z6052 u21 21) u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3138 121),Z7067,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u120 Z3307 120),Z7213,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1022,Z4316,(R Z7665 u104 104),Z1022⟩,⟨Z1773,Z5321,Z1773,Z1773⟩,⟨Z2585,Z6526,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z373 8),Z3593,Z7334,(R u8 Z373 8)⟩,⟨Z1212,Z4524,(R Z7809 u104 104),Z1212⟩,⟨(R u37 Z1911 37),Z5479,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2777 u56 56),Z6926,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z672,Z3783,(R Z7448 u98 98),Z672⟩,⟨(R u27 Z1396 27),Z4942,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2227,Z5763,Z2227,Z2227⟩,⟨(R u57 Z2949 57),Z7004,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4120,(R (R (R Z7581 u21 21) u85 85) u108 108),(R u8 Z791 8)⟩,⟨(R Z1552 u78 78),(R Z5137 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2427,Z6092,Z2427,Z2427⟩,⟨Z3183,(R (R Z7096 u21 21) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,Z7236,(R u65 Z129 65)⟩,⟨Z1110,Z4360,Z7720,Z1110⟩,⟨Z1823,Z5375,Z1823,Z1823⟩,⟨Z2632,(R Z6618 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z484,Z3637,(R (R Z7370 u104 104) u108 108),Z484⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4582,Z7836,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1974 37),Z5529,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z6943,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z688,Z3823,Z7487,Z688⟩,⟨(R u91 Z1429 91),(R Z5058 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2243,Z5788,Z2243,Z2243⟩,⟨(R u121 Z2981 121),(R Z7020 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4162 u78 78),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R Z5172 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,(R Z6196 u98 98),Z2444,Z2444⟩,⟨Z3203,Z7115,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z272,Z3458,(R Z7271 u104 104),Z272⟩,⟨Z1139,Z4416,(R (R Z7753 u98 98) u108 108),Z1139⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5410,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2667,Z6890,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z544 91),Z3690,(R (R Z7398 u21 21) u85 85),(R u91 Z544 91)⟩,⟨Z1352,Z4620,Z1352,Z1352⟩,⟨Z2128,Z5670,Z2128,Z2128⟩,⟨(R u120 Z2896 120),(R (R (R Z6961 u21 21) u85 85) u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z745,Z3873,Z7507,Z745⟩,⟨Z1505,(R Z5079 u78 78),Z1505,Z1505⟩,⟨Z2342,Z5850,Z2342,Z2342⟩,⟨Z3077,Z7038,Z3077,Z3077⟩⟩,⟨⟨Z924,Z4206,(R (R (R Z7616 u21 21) u85 85) u108 108),Z924⟩,⟨Z1634,Z5199,Z1634,Z1634⟩,⟨Z2464,Z6358,Z2464,Z2464⟩,⟨Z3258,(R Z7148 u104 104),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3294,Z7188,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4278,(R Z7650 u98 98),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5278,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2560,(R Z6454 u98 98),Z2560,Z2560⟩⟩,⟨⟨(R u8 Z361 8),Z3566,(R Z7312 u104 104),(R u8 Z361 8)⟩,⟨(R Z1196 u85 85),Z4488,Z7794,(R Z1196 u85 85)⟩,⟨(R u101 Z1897 101),Z5463,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2703 37),Z6914,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3752,(R (R Z7422 u21 21) u85 85),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1383 91),Z4684,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2194,Z5700,Z2194,Z2194⟩,⟨(R u121 Z2935 121),Z6986,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z774,Z4072,(R (R (R Z7568 u21 21) u85 85) u98 98),Z774⟩,⟨Z1530,(R Z5109 u78 78),Z1530,Z1530⟩,⟨Z2389,Z6060,Z2389,Z2389⟩,⟨Z3155,(R Z7074 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,(R (R (R Z7219 u21 21) u85 85) u104 104),(R u1 Z43 1)⟩,⟨Z1033,Z4324,Z7673,Z1033⟩,⟨Z1798,Z5334,Z1798,Z1798⟩,⟨(R Z2591 u98 98),(R (R Z6538 u98 98) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3604,Z7338,(R u65 Z437 65)⟩,⟨(R Z1223 u56 56),Z4536,(R Z7816 u104 104),(R Z1223 u56 56)⟩,⟨(R u37 Z1915 37),Z5491,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2790 120),Z6930,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z676,Z3789,(R (R Z7461 u104 104) u108 108),Z676⟩,⟨(R u27 Z1400 27),Z5013,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2231,Z5771,Z2231,Z2231⟩,⟨(R u57 Z2953 57),Z7008,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z796,(R Z4130 u78 78),(R (R Z7585 u21 21) u85 85),Z796⟩,⟨(R u27 Z1559 27),(R Z5152 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2432,(R (R Z6118 u21 21) u85 85),Z2432,Z2432⟩,⟨Z3188,(R (R Z7101 u21 21) u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3418,(R (R Z7249 u98 98) u104 104),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1114,Z4368,(R Z7737 u98 98),Z1114⟩,⟨(R u4 Z1827 4),Z5380,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z6640 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z501,Z3644,(R Z7374 u104 104),Z501⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4587,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1998 101),Z5552,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2839 120),Z6947,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z692,Z3835,(R (R (R Z7493 u21 21) u85 85) u104 104),Z692⟩,⟨Z1470,(R Z5065 u78 78),Z1470,Z1470⟩,⟨(R u37 Z2281 37),Z5797,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7024,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z896,(R Z4170 u78 78),(R (R Z7603 u21 21) u85 85),Z896⟩,⟨(R u91 Z1597 91),(R Z5177 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2448,(R Z6256 u98 98),Z2448,Z2448⟩,⟨Z3207,Z7124,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z3467,Z7279,(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1143 u85 85),Z4432,(R Z7760 u98 98),(R Z1143 u85 85)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5417,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2675,Z6895,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z554 91),Z3708,(R Z7404 u108 108),(R u91 Z554 91)⟩,⟨Z1356,Z4632,Z1356,Z1356⟩,⟨Z2138,Z5675,Z2138,Z2138⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6965 u21 21) u85 85),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z751,Z3877,(R Z7522 u98 98),Z751⟩,⟨Z1509,(R Z5085 u78 78),Z1509,Z1509⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨(R Z3101 u108 108),(R Z7043 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z930,Z4220,(R (R Z7620 u21 21) u85 85),Z930⟩,⟨Z1642,Z5212,Z1642,Z1642⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6370 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3263,(R Z7153 u108 108),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3270,Z7167,(R u1 Z5 1)⟩,⟨Z935,Z4236,(R (R Z7630 u21 21) u85 85),Z935⟩,⟨Z1650,Z5219,Z1650,Z1650⟩,⟨(R u57 Z2490 57),(R (R Z6406 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z348 u72 72),Z3512,(R (R Z7294 u21 21) u85 85),(R Z348 u72 72)⟩,⟨Z1148,Z4448,(R Z7771 u104 104),Z1148⟩,⟨(R u37 Z1880 37),Z5441,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2682,Z6903,Z2682,Z2682⟩⟩,⟨⟨(R u4 Z576 4),Z3721,(R (R Z7411 u21 21) u85 85),(R u4 Z576 4)⟩,⟨(R u27 Z1365 27),Z4650,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2162,Z5684,Z2162,Z2162⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z6970 u21 21) u85 85),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z758,Z3882,(R Z7540 u104 104),Z758⟩,⟨Z1514,(R Z5092 u78 78),Z1514,Z1514⟩,⟨Z2358,Z6036,Z2358,Z2358⟩,⟨(R u57 Z3110 57),Z7056,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3300,Z7199,(R u65 Z31 65)⟩,⟨(R u4 Z1001 4),Z4290,Z7658,(R u4 Z1001 4)⟩,⟨Z1729,Z5296,Z1729,Z1729⟩,⟨Z2566,Z6472,Z2566,Z2566⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3574,(R (R (R Z7322 u21 21) u85 85) u98 98),(R u8 (R u4 Z366 4) 8)⟩,⟨Z1201,Z4504,(R (R Z7801 u104 104) u108 108),Z1201⟩,⟨(R u101 Z1903 101),Z5468,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2740 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z640,Z3760,(R Z7434 u98 98),Z640⟩,⟨(R u91 Z1389 91),Z4700,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2219 u108 108),Z5716,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z6994 u98 98) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4092,(R (R Z7573 u21 21) u85 85),(R u8 Z779 8)⟩,⟨Z1539,(R Z5128 u78 78),Z1539,Z1539⟩,⟨Z2406,(R Z6070 u104 104),Z2406,Z2406⟩,⟨Z3173,Z7083,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R (R Z7225 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R Z1040 u68 68),Z4340,(R Z7688 u98 98),(R Z1040 u68 68)⟩,⟨Z1814,Z5357,Z1814,Z1814⟩,⟨Z2606,(R Z6552 u98 98),Z2606,Z2606⟩⟩,⟨⟨Z459,Z3617,Z7350,Z459⟩,⟨(R u120 Z1236 120),Z4560,(R Z7824 u108 108),(R u120 Z1236 120)⟩,⟨(R u37 Z1959 37),Z5497,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2804,(R Z6936 u98 98),Z2804,Z2804⟩⟩,⟨⟨Z681,Z3813,(R Z7466 u104 104),Z681⟩,⟨(R u91 Z1422 91),Z5021,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨(R u121 Z2974 121),(R Z7013 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z822,(R Z4144 u78 78),(R (R (R (R Z7590 u21 21) u85 85) u98 98) u108 108),Z822⟩,⟨(R u27 Z1570 27),(R Z5159 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,(R Z6138 u104 104),Z2437,Z2437⟩,⟨Z3196,(R Z7108 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3437,Z7259,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1132,Z4388,(R (R Z7743 u98 98) u104 104),Z1132⟩,⟨Z1832,Z5400,Z1832,Z1832⟩,⟨Z2651,Z6704,Z2651,Z2651⟩⟩,⟨⟨(R Z510 u78 78),Z3661,(R Z7382 u108 108),(R Z510 u78 78)⟩,⟨Z1331,Z4598,Z1331,Z1331⟩,⟨Z2064,Z5609,Z2064,Z2064⟩,⟨Z2858,(R Z6952 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z726,Z3860,(R (R Z7499 u21 21) u85 85),Z726⟩,⟨(R Z1498 u85 85),(R Z5071 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2310 101),Z5816,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7029,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z909,(R Z4184 u78 78),(R (R (R Z7609 u21 21) u85 85) u104 104),Z909⟩,⟨Z1626,(R Z5184 u78 78),Z1626,Z1626⟩,⟨Z2454,Z6308,Z2454,Z2454⟩,⟨Z3219,(R Z7133 u98 98),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3277,Z7177,(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4252,Z7638,(R u27 Z954 27)⟩,⟨Z1654,Z5250,Z1654,Z1654⟩,⟨(R u121 Z2529 121),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3536,(R Z7300 u108 108),(R u8 (R u4 Z354 4) 8)⟩,⟨(R Z1170 u21 21),Z4468,(R Z7775 u104 104),(R Z1170 u21 21)⟩,⟨(R u101 Z1890 101),Z5447,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2688,(R Z6907 u98 98),Z2688,Z2688⟩⟩,⟨⟨Z588,Z3742,(R (R (R Z7415 u21 21) u85 85) u104 104),Z588⟩,⟨(R u27 Z1374 27),Z4664,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5690,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2926 57),(R Z6975 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z764,Z3890,(R Z7546 u108 108),Z764⟩,⟨Z1518,(R Z5097 u78 78),Z1518,Z1518⟩,⟨(R Z2378 u78 78),Z6046,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3132 121),(R Z7061 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3304 120),(R Z7207 u104 104),Z35⟩,⟨Z1011,Z4304,(R Z7662 u104 104),Z1011⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨Z2578,(R Z6496 u98 98),Z2578,Z2578⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3579,(R (R Z7328 u21 21) u85 85),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1206,Z4512,(R Z7805 u104 104),Z1206⟩,⟨(R u37 Z1908 37),Z5474,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2774 u56 56),Z6923,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z668 u78 78),Z3776,Z7442,(R Z668 u78 78)⟩,⟨(R u91 Z1393 91),Z4728,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨Z2946,(R Z7001 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z785 8),Z4104,(R (R Z7577 u21 21) u85 85),(R u8 Z785 8)⟩,⟨(R Z1549 u78 78),(R Z5133 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2418,Z6082,Z2418,Z2418⟩,⟨Z3180,Z7091,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,(R Z7231 u108 108),(R u65 Z125 65)⟩,⟨Z1107,Z4348,(R Z7696 u98 98),Z1107⟩,⟨Z1820,Z5362,Z1820,Z1820⟩,⟨Z2626,(R Z6570 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z478,Z3632,(R Z7358 u98 98),Z478⟩,⟨(R u120 Z1245 120),Z4572,(R Z7830 u108 108),(R u120 Z1245 120)⟩,⟨(R u37 Z1970 37),Z5507,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),Z6940,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z685,Z3818,Z7474,Z685⟩,⟨(R u91 Z1426 91),Z5033,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2240,Z5782,Z2240,Z2240⟩,⟨(R u121 Z2978 121),(R Z7017 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4154 u78 78),(R (R (R Z7594 u21 21) u85 85) u98 98),(R Z828 u72 72)⟩,⟨(R u91 Z1584 91),(R Z5165 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2441,Z6180,Z2441,Z2441⟩,⟨Z3200,Z7112,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3449,(R Z7268 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1136,Z4400,(R (R Z7747 u98 98) u104 104),Z1136⟩,⟨(R u4 Z1837 4),Z5406,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6887,Z2661,Z2661⟩⟩,⟨⟨(R u27 Z522 27),Z3668,Z7387,(R u27 Z522 27)⟩,⟨Z1347,Z4612,Z1347,Z1347⟩,⟨(R u121 Z2106 121),Z5663,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2890 120),Z6956,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z735,Z3864,(R Z7504 u104 104),Z735⟩,⟨Z1502,(R Z5075 u78 78),Z1502,Z1502⟩,⟨(R u101 Z2322 101),Z5841,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,Z7034,Z3074,Z3074⟩⟩,⟨⟨Z920,Z4196,(R (R (R Z7613 u21 21) u85 85) u108 108),Z920⟩,⟨Z1630,(R Z5191 u78 78),Z1630,Z1630⟩,⟨Z2459,Z6328,Z2459,Z2459⟩,⟨Z3245,(R Z7138 u108 108),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R Z7181 u108 108),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4268,(R Z7646 u98 98),(R u91 Z971 91)⟩,⟨Z1658,Z5257,Z1658,Z1658⟩,⟨Z2553,(R (R Z6438 u21 21) u85 85),Z2553,Z2553⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3546,Z7308,(R u8 (R u4 Z358 4) 8)⟩,⟨Z1193,Z4480,Z7785,Z1193⟩,⟨(R u101 Z1894 101),Z5454,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,Z6911,Z2693,Z2693⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3747,(R (R Z7419 u21 21) u85 85),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1380 91),Z4674,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2175,Z5695,Z2175,Z2175⟩,⟨(R u121 Z2932 121),Z6980,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z771,Z4060,Z7560,Z771⟩,⟨Z1526,(R Z5103 u78 78),Z1526,Z1526⟩,⟨Z2382,Z6054,Z2382,Z2382⟩,⟨(R u121 Z3144 121),(R (R Z7069 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u120 Z3308 120),(R (R Z7215 u21 21) u85 85),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1026,Z4318,(R Z7667 u108 108),Z1026⟩,⟨Z1786,Z5322,Z1786,Z1786⟩,⟨(R Z2588 u98 98),(R Z6534 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 Z377 8),Z3595,(R Z7335 u104 104),(R u8 Z377 8)⟩,⟨(R u8 Z1213 8),Z4528,(R Z7810 u104 104),(R u8 Z1213 8)⟩,⟨(R u37 Z1912 37),Z5481,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2778,Z6927,Z2778,Z2778⟩⟩,⟨⟨Z673,Z3784,(R Z7450 u98 98),Z673⟩,⟨(R u27 Z1397 27),Z4945,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2228,Z5765,Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z7005,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4124 u78 78),(R (R Z7582 u21 21) u85 85),(R u8 Z792 8)⟩,⟨Z1553,(R Z5148 u78 78),Z1553,Z1553⟩,⟨Z2429,Z6096,Z2429,Z2429⟩,⟨Z3184,(R (R (R Z7097 u21 21) u85 85) u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R Z7238 u98 98),(R u65 Z130 65)⟩,⟨Z1111,Z4362,Z7721,Z1111⟩,⟨Z1824,Z5376,Z1824,Z1824⟩,⟨Z2641,(R Z6620 u104 104),Z2641,Z2641⟩⟩,⟨⟨Z485,Z3639,(R Z7371 u104 104),Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4584,Z7843,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1995 101),Z5545,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2833 120),Z6944,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z689,Z3824,(R (R Z7489 u21 21) u85 85),Z689⟩,⟨(R u91 Z1430 91),(R Z5061 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2245,Z5789,Z2245,Z2245⟩,⟨(R u121 Z2982 121),(R Z7021 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4164 u78 78),(R (R Z7599 u21 21) u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R Z5173 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,Z6248,Z2445,Z2445⟩,⟨Z3204,(R Z7118 u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z3460,(R Z7272 u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨Z1140,Z4420,(R Z7755 u98 98),Z1140⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5411,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2670 u56 56),(R Z6891 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3691,Z7399,(R u91 Z546 91)⟩,⟨Z1353,Z4624,Z1353,Z1353⟩,⟨Z2130,Z5671,Z2130,Z2130⟩,⟨(R u120 Z2898 120),(R (R Z6962 u21 21) u85 85),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z747,Z3874,(R Z7512 u98 98),Z747⟩,⟨Z1506,(R Z5081 u78 78),Z1506,Z1506⟩,⟨Z2345,Z5854,Z2345,Z2345⟩,⟨Z3093,(R (R Z7040 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z926,Z4208,(R (R (R Z7617 u21 21) u85 85) u108 108),Z926⟩,⟨Z1635,Z5201,Z1635,Z1635⟩,⟨Z2465,(R Z6362 u98 98),Z2465,Z2465⟩,⟨Z3259,(R Z7149 u104 104),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3295 120),Z7191,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4280,(R Z7652 u104 104),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2562,(R Z6456 u98 98),Z2562,Z2562⟩⟩,⟨⟨(R u8 Z362 8),Z3568,(R Z7313 u108 108),(R u8 Z362 8)⟩,⟨(R Z1197 u85 85),Z4490,(R (R Z7797 u104 104) u108 108),(R Z1197 u85 85)⟩,⟨(R u101 Z1898 101),Z5464,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z6915,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3754,(R Z7424 u98 98),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1384 91),Z4686,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2195,Z5705,Z2195,Z2195⟩,⟨(R u121 Z2938 121),Z6988,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z775,Z4076,(R (R Z7569 u21 21) u85 85),Z775⟩,⟨Z1531,(R Z5112 u78 78),Z1531,Z1531⟩,⟨Z2392,(R Z6062 u98 98),Z2392,Z2392⟩,⟨Z3158,(R Z7075 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R (R (R Z7220 u21 21) u85 85) u108 108),(R u1 Z44 1)⟩,⟨(R Z1036 u68 68),Z4328,Z7675,(R Z1036 u68 68)⟩,⟨Z1799,Z5342,Z1799,Z1799⟩,⟨(R Z2592 u98 98),(R (R Z6540 u98 98) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3613,Z7341,(R u65 Z441 65)⟩,⟨Z1229,Z4544,(R Z7817 u104 104),Z1229⟩,⟨(R u101 Z1939 101),Z5492,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2792 120),Z6932,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z677,Z3792,(R Z7462 u104 104),Z677⟩,⟨(R u27 Z1401 27),Z5014,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2232,Z5772,Z2232,Z2232⟩,⟨(R u57 Z2954 57),(R (R Z7009 u104 104) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4132 u78 78),(R (R Z7586 u21 21) u85 85),(R u8 Z797 8)⟩,⟨(R u27 Z1560 27),(R Z5154 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2433,Z6122,Z2433,Z2433⟩,⟨Z3192,(R (R Z7102 u21 21) u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3420,(R (R Z7250 u98 98) u108 108),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1115,Z4372,(R Z7738 u98 98),Z1115⟩,⟨(R u4 Z1828 4),Z5381,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,(R Z6644 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R Z506 u78 78),Z3645,(R Z7375 u104 104),(R Z506 u78 78)⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨(R u101 Z1999 101),Z5557,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2841 120),Z6948,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z694,Z3841,(R (R (R Z7494 u21 21) u85 85) u108 108),Z694⟩,⟨Z1483,(R Z5066 u78 78),Z1483,Z1483⟩,⟨(R u37 Z2285 37),Z5799,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7025,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z898,(R Z4172 u78 78),(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),Z898⟩,⟨(R u91 Z1598 91),(R Z5178 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2449,(R Z6264 u104 104),Z2449,Z2449⟩,⟨Z3208,Z7127,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z298 u78 78),Z3495,Z7280,(R Z298 u78 78)⟩,⟨(R Z1144 u85 85),Z4436,(R Z7761 u98 98),(R Z1144 u85 85)⟩,⟨(R u37 Z1873 37),Z5425,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u120 Z2678 120),Z6898,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3713,Z7405,(R u91 Z557 91)⟩,⟨Z1357,Z4638,Z1357,Z1357⟩,⟨Z2140,Z5677,Z2140,Z2140⟩,⟨(R u120 Z2907 120),(R (R Z6966 u21 21) u85 85),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z752,Z3878,(R (R Z7523 u98 98) u104 104),Z752⟩,⟨Z1510,(R Z5086 u78 78),Z1510,Z1510⟩,⟨Z2352,Z5861,Z2352,Z2352⟩,⟨(R Z3102 u108 108),(R Z7045 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z931,Z4224,(R (R Z7621 u21 21) u85 85),Z931⟩,⟨Z1644,Z5213,Z1644,Z1644⟩,⟨(R (R Z2483 u104 104) u108 108),Z6378,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3264,(R Z7157 u108 108),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3271,Z7173,(R u1 Z10 1)⟩,⟨Z936,Z4244,(R (R Z7631 u21 21) u85 85),Z936⟩,⟨Z1651,Z5220,Z1651,Z1651⟩,⟨(R u57 Z2493 57),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z349 u72 72),Z3515,Z7296,(R Z349 u72 72)⟩,⟨Z1154,Z4452,(R Z7772 u104 104),Z1154⟩,⟨(R u37 Z1885 37),Z5443,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2684 120),(R (R Z6904 u21 21) u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z578,Z3722,(R (R Z7412 u21 21) u85 85),Z578⟩,⟨(R u27 Z1367 27),Z4652,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5686,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R Z6972 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,Z3883,(R Z7541 u104 104),Z759⟩,⟨Z1515,(R Z5093 u78 78),Z1515,Z1515⟩,⟨Z2367,Z6038,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7057,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3301 120),(R (R Z7202 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z1002,Z4292,Z7659,Z1002⟩,⟨Z1733,Z5301,Z1733,Z1733⟩,⟨Z2567,Z6474,Z2567,Z2567⟩⟩,⟨⟨(R u8 Z367 8),Z3575,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u8 Z367 8)⟩,⟨Z1202,Z4506,(R (R Z7802 u104 104) u108 108),Z1202⟩,⟨(R u101 Z1904 101),Z5470,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2753,Z6920,Z2753,Z2753⟩⟩,⟨⟨Z643,Z3762,Z7438,Z643⟩,⟨(R u91 Z1390 91),Z4704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2220 u108 108),Z5754,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),(R Z6995 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z780,Z4096,(R (R Z7574 u21 21) u85 85),Z780⟩,⟨Z1541,(R Z5129 u78 78),Z1541,Z1541⟩,⟨Z2407,(R Z6072 u104 104),Z2407,Z2407⟩,⟨Z3174,Z7084,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R Z7228 u98 98),Z88⟩,⟨(R Z1041 u68 68),Z4342,(R (R Z7690 u98 98) u108 108),(R Z1041 u68 68)⟩,⟨Z1817,Z5358,Z1817,Z1817⟩,⟨Z2613,(R Z6554 u98 98),Z2613,Z2613⟩⟩,⟨⟨Z471,Z3618,Z7351,Z471⟩,⟨Z1238,Z4564,(R Z7825 u108 108),Z1238⟩,⟨(R u37 Z1960 37),Z5498,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z6937,Z2806,Z2806⟩⟩,⟨⟨Z682,Z3814,(R Z7467 u104 104),Z682⟩,⟨(R u91 Z1423 91),Z5022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2237,Z5778,Z2237,Z2237⟩,⟨(R u121 Z2975 121),(R Z7014 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4148 u78 78),(R (R (R Z7591 u21 21) u85 85) u98 98),(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1571 27),(R Z5162 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,(R Z6140 u104 104),Z2438,Z2438⟩,⟨Z3197,Z7109,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3439,(R (R Z7265 u104 104) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1133,Z4392,(R (R Z7744 u98 98) u104 104),Z1133⟩,⟨(R u4 Z1833 4),Z5401,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2655,Z6884,Z2655,Z2655⟩⟩,⟨⟨(R Z511 u78 78),Z3663,Z7383,(R Z511 u78 78)⟩,⟨Z1332,Z4600,Z1332,Z1332⟩,⟨(R u57 Z2067 57),Z5611,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2886 120),Z6953,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z728,Z3861,(R (R Z7500 u21 21) u85 85),Z728⟩,⟨(R Z1499 u85 85),(R Z5072 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2311 101),Z5820,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7030,Z3052,Z3052⟩⟩,⟨⟨Z911,(R Z4186 u78 78),(R (R (R Z7610 u21 21) u85 85) u104 104),Z911⟩,⟨Z1627,(R Z5185 u78 78),Z1627,Z1627⟩,⟨Z2455,(R Z6318 u104 104),Z2455,Z2455⟩,⟨Z3232,(R Z7134 u98 98),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3280,(R Z7178 u98 98),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z4256,(R Z7643 u98 98),(R u91 Z964 91)⟩,⟨Z1655,Z5251,Z1655,Z1655⟩,⟨Z2537,(R (R (R Z6424 u21 21) u85 85) u108 108),Z2537,Z2537⟩⟩,⟨⟨(R u8 Z355 8),Z3538,Z7301,(R u8 Z355 8)⟩,⟨Z1180,Z4472,(R Z7776 u108 108),Z1180⟩,⟨(R u101 Z1891 101),Z5448,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2690 120),Z6908,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z592,Z3743,(R (R (R Z7416 u21 21) u85 85) u108 108),Z592⟩,⟨(R u27 Z1377 27),Z4666,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2168 u98 98),Z5691,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z765,Z3966,(R Z7547 u108 108),Z765⟩,⟨Z1519,(R Z5099 u78 78),Z1519,Z1519⟩,⟨(R Z2379 u78 78),Z6048,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3136 121),Z7062,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u120 Z3305 120),(R Z7208 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1016,Z4308,(R Z7663 u104 104),Z1016⟩,⟨Z1737,Z5317,Z1737,Z1737⟩,⟨Z2580,Z6510,Z2580,Z2580⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3589,(R (R Z7329 u21 21) u85 85),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u8 Z1207 8),Z4516,(R Z7806 u104 104),(R u8 Z1207 8)⟩,⟨(R u37 Z1909 37),Z5475,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2775 u56 56),(R Z6924 u104 104),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z669 u78 78),Z3778,(R (R Z7445 u98 98) u104 104),(R Z669 u78 78)⟩,⟨Z1394,Z4732,Z1394,Z1394⟩,⟨Z2225,Z5760,Z2225,Z2225⟩,⟨(R u57 Z2947 57),(R Z7002 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4112,(R (R (R Z7578 u21 21) u85 85) u98 98),(R u8 Z786 8)⟩,⟨(R Z1550 u78 78),(R Z5135 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2421,Z6084,Z2421,Z2421⟩,⟨Z3181,Z7092,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,Z7232,(R u65 Z126 65)⟩,⟨Z1108,Z4352,(R Z7712 u108 108),Z1108⟩,⟨Z1821,Z5363,Z1821,Z1821⟩,⟨Z2627,(R Z6572 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z480,Z3633,(R Z7359 u98 98),Z480⟩,⟨(R Z1248 u72 72),Z4578,(R Z7831 u108 108),(R Z1248 u72 72)⟩,⟨(R u37 Z1972 37),Z5508,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z6941,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z686,Z3820,Z7478,Z686⟩,⟨(R u91 Z1427 91),Z5039,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z7018 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4156 u78 78),(R (R (R Z7595 u21 21) u85 85) u98 98),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1585 91),(R Z5169 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2442,Z6190,Z2442,Z2442⟩,⟨Z3201,Z7113,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z247,Z3452,(R Z7269 u104 104),Z247⟩,⟨Z1137,Z4404,(R (R Z7750 u98 98) u108 108),Z1137⟩,⟨(R u4 Z1838 4),Z5407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,(R (R Z6888 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u27 Z531 27),Z3670,Z7395,(R u27 Z531 27)⟩,⟨Z1350,Z4614,Z1350,Z1350⟩,⟨Z2112,Z5666,Z2112,Z2112⟩,⟨(R u120 Z2892 120),(R (R Z6959 u21 21) u85 85),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z737,Z3866,(R Z7505 u108 108),Z737⟩,⟨Z1503,(R Z5076 u78 78),Z1503,Z1503⟩,⟨Z2329,Z5844,Z2329,Z2329⟩,⟨Z3075,Z7035,Z3075,Z3075⟩⟩,⟨⟨Z922,Z4200,(R (R (R Z7614 u21 21) u85 85) u108 108),Z922⟩,⟨Z1631,(R Z5192 u78 78),Z1631,Z1631⟩,⟨Z2460,Z6332,Z2460,Z2460⟩,⟨Z3247,(R (R Z7145 u104 104) u108 108),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3292 120),Z7182,(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z4272,(R Z7648 u98 98),(R u91 Z973 91)⟩,⟨Z1659,Z5268,Z1659,Z1659⟩,⟨Z2554,(R (R Z6440 u21 21) u85 85),Z2554,Z2554⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3563,Z7309,(R u8 (R u4 Z359 4) 8)⟩,⟨Z1194,Z4484,Z7789,Z1194⟩,⟨(R u101 Z1895 101),Z5461,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,Z6912,Z2697,Z2697⟩⟩,⟨⟨(R Z614 u108 108),Z3749,(R (R Z7420 u21 21) u85 85),(R Z614 u108 108)⟩,⟨(R u91 Z1381 91),Z4676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2181,Z5696,Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R Z6982 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z772,Z4064,Z7564,Z772⟩,⟨Z1527,(R Z5106 u78 78),Z1527,Z1527⟩,⟨Z2385,Z6056,Z2385,Z2385⟩,⟨(R u121 Z3149 121),Z7070,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3309,(R (R (R Z7217 u21 21) u85 85) u98 98),(R u1 Z40 1)⟩,⟨Z1028,Z4320,(R Z7668 u108 108),Z1028⟩,⟨Z1787,Z5324,Z1787,Z1787⟩,⟨Z2589,(R Z6536 u98 98),Z2589,Z2589⟩⟩,⟨⟨Z406,Z3596,(R Z7336 u108 108),Z406⟩,⟨(R u8 Z1215 8),Z4530,(R Z7811 u104 104),(R u8 Z1215 8)⟩,⟨(R u37 Z1913 37),Z5487,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2779 u56 56),Z6928,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z674,Z3786,(R Z7451 u98 98),Z674⟩,⟨(R u27 Z1398 27),Z4956,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2229,Z5767,Z2229,Z2229⟩,⟨(R u57 Z2951 57),Z7006,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4126 u78 78),(R (R Z7583 u21 21) u85 85),(R u8 Z794 8)⟩,⟨(R u27 Z1554 27),(R Z5150 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2430,Z6098,Z2430,Z2430⟩,⟨Z3186,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3415,Z7242,(R Z139 u68 68)⟩,⟨Z1112,Z4364,(R (R Z7733 u98 98) u104 104),Z1112⟩,⟨(R u4 Z1825 4),Z5377,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2642,(R Z6624 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z488,Z3641,(R Z7372 u104 104),Z488⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4585,Z7846,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1996 101),Z5548,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2836 120),Z6945,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z690,Z3830,(R (R Z7490 u21 21) u85 85),Z690⟩,⟨Z1446,(R Z5063 u78 78),Z1446,Z1446⟩,⟨Z2276,Z5793,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7022,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z883,(R Z4166 u78 78),(R (R Z7600 u21 21) u85 85),Z883⟩,⟨(R u91 Z1592 91),(R Z5175 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2446,Z6252,Z2446,Z2446⟩,⟨Z3205,Z7119,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3463,(R Z7275 u108 108),(R (R Z295 u72 72) u78 78)⟩,⟨Z1141,Z4424,(R Z7756 u98 98),Z1141⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5415,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R Z2673 u56 56),(R Z6893 u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3692,Z7400,(R u91 Z548 91)⟩,⟨Z1354,Z4626,Z1354,Z1354⟩,⟨Z2132,Z5673,Z2132,Z2132⟩,⟨(R u120 Z2900 120),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z748,Z3875,(R Z7514 u104 104),Z748⟩,⟨Z1507,(R Z5082 u78 78),Z1507,Z1507⟩,⟨Z2348,Z5855,Z2348,Z2348⟩,⟨(R Z3099 u108 108),Z7041,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z927,Z4212,(R (R Z7618 u21 21) u85 85),Z927⟩,⟨Z1640,Z5205,Z1640,Z1640⟩,⟨Z2471,(R Z6364 u98 98),Z2471,Z2471⟩,⟨Z3260,(R Z7151 u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3297,(R Z7192 u98 98),(R u65 Z28 65)⟩,⟨(R u91 Z982 91),Z4284,(R Z7653 u108 108),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5283,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2563,(R Z6462 u104 104),Z2563,Z2563⟩⟩,⟨⟨(R u8 Z363 8),Z3569,Z7319,(R u8 Z363 8)⟩,⟨(R Z1198 u85 85),Z4492,(R (R Z7798 u104 104) u108 108),(R Z1198 u85 85)⟩,⟨(R u101 Z1899 101),Z5465,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z6916,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z618,Z3756,(R Z7426 u104 104),Z618⟩,⟨(R u91 Z1385 91),Z4688,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z6990,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z776,Z4080,(R (R (R Z7570 u21 21) u85 85) u104 104),Z776⟩,⟨Z1533,(R Z5113 u78 78),Z1533,Z1533⟩,⟨Z2401,(R Z6064 u98 98),Z2401,Z2401⟩,⟨Z3160,Z7076,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R (R Z7222 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1037,Z4332,Z7676,Z1037⟩,⟨Z1800,Z5353,Z1800,Z1800⟩,⟨(R Z2593 u98 98),(R (R Z6542 u98 98) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3614,(R Z7343 u98 98),(R u65 Z443 65)⟩,⟨(R u120 Z1231 120),Z4548,(R Z7818 u108 108),(R u120 Z1231 120)⟩,⟨(R u101 Z1940 101),Z5493,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2794 120),(R (R Z6933 u21 21) u85 85),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z678,Z3799,(R Z7463 u104 104),Z678⟩,⟨(R u27 Z1403 27),Z5016,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2233,Z5773,Z2233,Z2233⟩,⟨(R u57 Z2955 57),(R Z7010 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z809,(R Z4136 u78 78),(R (R Z7587 u21 21) u85 85),Z809⟩,⟨(R u27 Z1564 27),(R Z5155 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2434,Z6124,Z2434,Z2434⟩,⟨Z3193,(R (R Z7103 u21 21) u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3432,(R Z7251 u98 98),(R u4 Z161 4)⟩,⟨(R Z1116 u21 21),Z4376,(R Z7739 u98 98),(R Z1116 u21 21)⟩,⟨Z1829,Z5383,Z1829,Z1829⟩,⟨Z2647,Z6656,Z2647,Z2647⟩⟩,⟨⟨(R Z507 u78 78),Z3647,(R Z7376 u104 104),(R Z507 u78 78)⟩,⟨Z1324,Z4592,Z1324,Z1324⟩,⟨(R u101 Z2000 101),Z5570,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2842 120),(R Z6949 u98 98),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z695,Z3854,(R (R Z7495 u21 21) u85 85),Z695⟩,⟨(R Z1494 u85 85),(R Z5067 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2291 37),Z5800,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7026,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z901,(R Z4178 u78 78),(R (R (R Z7606 u21 21) u85 85) u104 104),Z901⟩,⟨Z1606,(R Z5180 u78 78),Z1606,Z1606⟩,⟨Z2450,Z6272,Z2450,Z2450⟩,⟨Z3209,(R Z7128 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z300,Z3508,Z7284,Z300⟩,⟨(R Z1145 u85 85),Z4440,(R Z7766 u98 98),(R Z1145 u85 85)⟩,⟨(R u37 Z1875 37),Z5428,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2679 120),Z6900,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3716,Z7406,(R u91 Z558 91)⟩,⟨Z1358,Z4640,Z1358,Z1358⟩,⟨Z2141,Z5678,Z2141,Z2141⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z6967 u21 21) u85 85),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z753,Z3879,(R Z7525 u98 98),Z753⟩,⟨Z1511,(R Z5087 u78 78),Z1511,Z1511⟩,⟨Z2353,Z5866,Z2353,Z2353⟩,⟨(R Z3103 u108 108),Z7047,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z932,Z4228,(R (R Z7623 u21 21) u85 85),Z932⟩,⟨Z1646,Z5214,Z1646,Z1646⟩,⟨(R Z2485 u104 104),Z6394,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3265,Z7158,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3274,(R (R Z7175 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4248,(R (R Z7632 u21 21) u85 85),(R u27 Z941 27)⟩,⟨Z1652,Z5221,Z1652,Z1652⟩,⟨(R u121 Z2516 121),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z350 u72 72),Z3530,(R Z7297 u98 98),(R Z350 u72 72)⟩,⟨Z1158,Z4460,(R Z7773 u104 104),Z1158⟩,⟨(R u37 Z1888 37),Z5444,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2685 120),Z6905,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u4 Z580 4),Z3726,(R (R (R Z7413 u21 21) u85 85) u98 98),(R u4 Z580 4)⟩,⟨(R u27 Z1371 27),Z4656,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5687,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),Z6973,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z760,Z3885,(R Z7542 u104 104),Z760⟩,⟨Z1516,(R Z5095 u78 78),Z1516,Z1516⟩,⟨Z2376,Z6040,Z2376,Z2376⟩,⟨(R u57 Z3117 57),(R Z7058 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3302,Z7203,(R u65 Z33 65)⟩,⟨(R u4 Z1005 4),Z4296,(R (R Z7660 u104 104) u108 108),(R u4 Z1005 4)⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨Z2568,Z6476,Z2568,Z2568⟩⟩,⟨⟨(R u8 Z368 8),Z3577,(R (R Z7326 u21 21) u85 85),(R u8 Z368 8)⟩,⟨Z1203,Z4508,(R Z7803 u104 104),Z1203⟩,⟨(R u37 Z1906 37),Z5471,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2758,Z6921,Z2758,Z2758⟩⟩,⟨⟨(R Z665 u78 78),Z3763,Z7440,(R Z665 u78 78)⟩,⟨(R u91 Z1391 91),Z4708,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2221 u108 108),Z5755,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),(R Z6997 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z783,Z4098,(R (R Z7575 u21 21) u85 85),Z783⟩,⟨Z1544,(R Z5131 u78 78),Z1544,Z1544⟩,⟨Z2414,(R Z6076 u108 108),Z2414,Z2414⟩,⟨Z3178,(R Z7085 u98 98),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3373,Z7229,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1095,Z4344,(R Z7691 u98 98),Z1095⟩,⟨Z1818,Z5360,Z1818,Z1818⟩,⟨Z2616,(R Z6556 u98 98),Z2616,Z2616⟩⟩,⟨⟨Z472,Z3619,(R (R Z7354 u98 98) u104 104),Z472⟩,⟨(R u120 Z1240 120),Z4566,(R Z7826 u108 108),(R u120 Z1240 120)⟩,⟨(R u37 Z1961 37),Z5500,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2817,(R Z6938 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z683,Z3816,(R Z7469 u108 108),Z683⟩,⟨(R u91 Z1424 91),Z5026,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨(R u121 Z2976 121),(R Z7015 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4150 u78 78),(R (R (R Z7592 u21 21) u85 85) u98 98),(R (R Z825 u72 72) u78 78)⟩,⟨(R u27 Z1572 27),(R Z5163 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z6148,Z2439,Z2439⟩,⟨Z3198,(R Z7110 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3441,(R Z7266 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1134,Z4396,(R (R Z7745 u98 98) u104 104),Z1134⟩,⟨(R u4 Z1834 4),Z5403,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2656,Z6885,Z2656,Z2656⟩⟩,⟨⟨Z512,Z3665,Z7385,Z512⟩,⟨Z1344,Z4604,Z1344,Z1344⟩,⟨(R u121 Z2093 121),Z5615,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2887 120),Z6954,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z729,Z3862,(R Z7502 u98 98),Z729⟩,⟨Z1500,(R Z5073 u78 78),Z1500,Z1500⟩,⟨(R u101 Z2317 101),Z5821,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3069,Z7031,Z3069,Z3069⟩⟩,⟨⟨Z914,(R Z4188 u78 78),(R (R (R Z7611 u21 21) u85 85) u104 104),Z914⟩,⟨Z1628,(R Z5186 u78 78),Z1628,Z1628⟩,⟨Z2456,(R Z6320 u104 104),Z2456,Z2456⟩,⟨Z3233,(R Z7135 u98 98),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3283,Z7179,(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4260,(R (R Z7644 u98 98) u104 104),(R u91 Z967 91)⟩,⟨Z1656,Z5255,Z1656,Z1656⟩,⟨Z2541,(R (R Z6432 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R u8 Z356 8),Z3539,Z7303,(R u8 Z356 8)⟩,⟨Z1182,Z4476,(R Z7778 u108 108),Z1182⟩,⟨(R u101 Z1892 101),Z5451,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2691 120),(R Z6909 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z603,Z3745,(R (R Z7417 u21 21) u85 85),Z603⟩,⟨(R u91 Z1378 91),Z4668,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5692,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z6978,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z768,(R Z4052 u78 78),(R Z7550 u108 108),Z768⟩,⟨Z1520,(R Z5100 u78 78),Z1520,Z1520⟩,⟨(R Z2380 u78 78),(R (R Z6050 u21 21) u85 85),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3137 121),Z7064,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3306,Z7209,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1019,Z4312,(R Z7664 u104 104),Z1019⟩,⟨Z1765,Z5320,Z1765,Z1765⟩,⟨Z2582,Z6512,Z2582,Z2582⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3591,(R (R Z7330 u21 21) u85 85),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1209 8),Z4520,(R Z7807 u104 104),(R u8 Z1209 8)⟩,⟨(R u37 Z1910 37),Z5478,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2776 u56 56),(R Z6925 u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z670,Z3780,(R Z7447 u98 98),Z670⟩,⟨(R u27 Z1395 27),(R Z4911 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2226,Z5761,Z2226,Z2226⟩,⟨(R u57 Z2948 57),Z7003,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z789,Z4116,(R (R (R Z7580 u21 21) u85 85) u104 104),Z789⟩,⟨(R Z1551 u78 78),(R Z5136 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2426,Z6086,Z2426,Z2426⟩,⟨Z3182,(R (R Z7095 u21 21) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,Z7233,(R u65 Z127 65)⟩,⟨Z1109,Z4358,Z7719,Z1109⟩,⟨(R u4 Z1822 4),Z5373,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2630,(R Z6614 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z481,Z3635,(R Z7362 u104 104),Z481⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4580,Z7835,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1973 37),Z5525,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),Z6942,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z687,Z3822,Z7482,Z687⟩,⟨(R u91 Z1428 91),(R Z5057 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2242,Z5787,Z2242,Z2242⟩,⟨(R u121 Z2980 121),(R Z7019 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4160 u78 78),(R (R (R Z7596 u21 21) u85 85) u98 98),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R Z5171 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,(R Z6194 u98 98),Z2443,Z2443⟩,⟨Z3202,Z7114,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3456,(R Z7270 u104 104),(R u8 Z261 8)⟩,⟨Z1138,Z4412,(R (R Z7751 u98 98) u108 108),Z1138⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5409,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2663,Z6889,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z541 91),Z3689,Z7396,(R u91 Z541 91)⟩,⟨Z1351,Z4616,Z1351,Z1351⟩,⟨Z2117,Z5667,Z2117,Z2117⟩,⟨(R u120 Z2894 120),(R (R Z6960 u21 21) u85 85),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z739,Z3868,Z7506,Z739⟩,⟨Z1504,(R Z5078 u78 78),Z1504,Z1504⟩,⟨Z2341,Z5845,Z2341,Z2341⟩,⟨Z3076,Z7037,Z3076,Z3076⟩⟩,⟨⟨Z923,Z4204,(R (R (R Z7615 u21 21) u85 85) u108 108),Z923⟩,⟨Z1632,Z5196,Z1632,Z1632⟩,⟨Z2461,(R (R Z6350 u21 21) u85 85),Z2461,Z2461⟩,⟨Z3251,(R Z7146 u104 104),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,Z7184,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4276,(R Z7649 u98 98),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5276,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2557,(R (R Z6442 u21 21) u85 85),Z2557,Z2557⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3564,Z7311,(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1195 u85 85),Z4486,Z7791,(R Z1195 u85 85)⟩,⟨(R u101 Z1896 101),Z5462,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2700,Z6913,Z2700,Z2700⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3750,(R (R Z7421 u21 21) u85 85),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1382 91),Z4682,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2193,Z5697,Z2193,Z2193⟩,⟨(R u121 Z2934 121),(R Z6985 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z773,Z4068,(R (R Z7567 u21 21) u85 85),Z773⟩,⟨Z1528,(R Z5108 u78 78),Z1528,Z1528⟩,⟨Z2388,Z6058,Z2388,Z2388⟩,⟨(R u121 Z3150 121),Z7071,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z3310 120),(R (R Z7218 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z1030,Z4322,(R Z7671 u108 108),Z1030⟩,⟨Z1788,Z5330,Z1788,Z1788⟩,⟨(R Z2590 u98 98),(R (R Z6537 u98 98) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3602,Z7337,(R u1 Z411 1)⟩,⟨(R u8 Z1218 8),Z4532,(R Z7812 u104 104),(R u8 Z1218 8)⟩,⟨(R u37 Z1914 37),Z5488,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2781 120),Z6929,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z675,Z3787,(R Z7453 u104 104),Z675⟩,⟨(R u27 Z1399 27),Z5012,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2230,Z5769,Z2230,Z2230⟩,⟨(R u57 Z2952 57),Z7007,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4128 u78 78),(R (R Z7584 u21 21) u85 85),(R u8 Z795 8)⟩,⟨(R u27 Z1558 27),(R Z5151 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2431,Z6114,Z2431,Z2431⟩,⟨Z3187,(R (R (R Z7100 u21 21) u85 85) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3417,Z7244,(R u8 (R u4 Z158 4) 8)⟩,⟨Z1113,Z4366,(R (R Z7734 u98 98) u108 108),Z1113⟩,⟨Z1826,Z5379,Z1826,Z1826⟩,⟨Z2644,(R Z6636 u108 108),Z2644,Z2644⟩⟩,⟨⟨Z499,Z3642,(R Z7373 u104 104),Z499⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4586,Z7847,(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1997 101),Z5550,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2837 120),(R (R Z6946 u21 21) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z691,Z3833,(R (R (R Z7491 u21 21) u85 85) u98 98),Z691⟩,⟨(R Z1469 u21 21),(R Z5064 u78 78),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2278 37),Z5796,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7023,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z894,(R Z4168 u78 78),(R (R Z7602 u21 21) u85 85),Z894⟩,⟨(R u91 Z1596 91),(R Z5176 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2447,(R Z6254 u98 98),Z2447,Z2447⟩,⟨Z3206,Z7122,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3465,(R Z7277 u108 108),(R Z296 u72 72)⟩,⟨(R Z1142 u85 85),Z4428,(R Z7759 u98 98),(R Z1142 u85 85)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5416,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u120 Z2674 120),(R Z6894 u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3694,(R Z7401 u98 98),(R u91 Z550 91)⟩,⟨Z1355,Z4628,Z1355,Z1355⟩,⟨Z2135,Z5674,Z2135,Z2135⟩,⟨(R u120 Z2903 120),(R (R (R Z6964 u21 21) u85 85) u108 108),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z749,Z3876,Z7516,Z749⟩,⟨Z1508,(R Z5083 u78 78),Z1508,Z1508⟩,⟨Z2350,Z5856,Z2350,Z2350⟩,⟨Z3100,Z7042,Z3100,Z3100⟩⟩,⟨⟨Z929,Z4216,(R (R Z7619 u21 21) u85 85),Z929⟩,⟨Z1641,Z5206,Z1641,Z1641⟩,⟨Z2477,Z6366,Z2477,Z2477⟩,⟨Z3262,(R Z7152 u108 108),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u120 Z3298 120),(R Z7194 u104 104),(R u65 Z29 65)⟩,⟨Z985,Z4286,Z7654,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5290,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2564,(R Z6464 u104 104),Z2564,Z2564⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3570,(R (R Z7320 u21 21) u85 85),(R u8 (R u4 Z364 4) 8)⟩,⟨Z1199,Z4496,(R (R Z7799 u104 104) u108 108),Z1199⟩,⟨(R u101 Z1901 101),Z5466,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z6917,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z621,Z3757,Z7428,Z621⟩,⟨(R u91 Z1387 91),Z4690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2211,Z5708,Z2211,Z2211⟩,⟨(R u121 Z2940 121),Z6991,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z777,Z4084,(R (R (R Z7571 u21 21) u85 85) u108 108),Z777⟩,⟨Z1535,(R Z5114 u78 78),Z1535,Z1535⟩,⟨Z2403,Z6066,Z2403,Z2403⟩,⟨Z3170,Z7078,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R (R Z7223 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R Z1038 u68 68),Z4334,Z7680,(R Z1038 u68 68)⟩,⟨Z1801,Z5354,Z1801,Z1801⟩,⟨Z2594,(R (R Z6544 u98 98) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3615,Z7347,(R u65 Z450 65)⟩,⟨Z1232,Z4552,(R Z7820 u108 108),Z1232⟩,⟨(R u101 Z1941 101),Z5494,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2795 120),Z6934,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z679,Z3810,(R Z7464 u104 104),Z679⟩,⟨(R u27 Z1404 27),Z5018,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2234,Z5774,Z2234,Z2234⟩,⟨(R u57 Z2956 57),(R Z7011 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z810,(R Z4140 u78 78),(R (R (R Z7588 u21 21) u85 85) u98 98),Z810⟩,⟨(R u27 Z1565 27),(R Z5156 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,⟨Z3194,(R (R Z7104 u21 21) u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3433,(R Z7252 u98 98),(R u4 Z165 4)⟩,⟨(R Z1119 u21 21),Z4380,(R (R (R Z7741 u98 98) u104 104) u108 108),(R Z1119 u21 21)⟩,⟨Z1830,Z5388,Z1830,Z1830⟩,⟨Z2649,Z6664,Z2649,Z2649⟩⟩,⟨⟨(R Z508 u78 78),Z3649,(R Z7377 u108 108),(R Z508 u78 78)⟩,⟨Z1329,Z4594,Z1329,Z1329⟩,⟨(R u8 Z2029 8),Z5574,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2845,Z6950,Z2845,Z2845⟩⟩,⟨⟨Z697,Z3858,(R (R Z7497 u21 21) u85 85),Z697⟩,⟨(R Z1495 u85 85),(R Z5068 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2304 101),Z5805,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7027,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z906,(R Z4180 u78 78),(R (R (R Z7607 u21 21) u85 85) u104 104),Z906⟩,⟨Z1621,(R Z5181 u78 78),Z1621,Z1621⟩,⟨Z2451,(R (R Z6298 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3210,(R (R Z7129 u98 98) u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3509,Z7290,(R u8 Z308 8)⟩,⟨(R Z1146 u85 85),Z4444,(R (R Z7769 u104 104) u108 108),(R Z1146 u85 85)⟩,⟨(R u37 Z1876 37),Z5431,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2680 120),Z6901,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z560,Z3718,Z7408,Z560⟩,⟨(R u27 Z1363 27),Z4644,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2142,Z5679,Z2142,Z2142⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z6968 u21 21) u85 85),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z754,Z3880,Z7537,Z754⟩,⟨Z1512,(R Z5088 u78 78),Z1512,Z1512⟩,⟨Z2354,Z6030,Z2354,Z2354⟩,⟨Z3105,Z7053,Z3105,Z3105⟩⟩,⟨⟨Z933,Z4230,(R (R Z7624 u21 21) u85 85),Z933⟩,⟨Z1648,Z5215,Z1648,Z1648⟩,⟨(R (R Z2486 u104 104) u108 108),Z6398,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3267,Z7159,Z3267,Z3267⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34180 ok34180)
