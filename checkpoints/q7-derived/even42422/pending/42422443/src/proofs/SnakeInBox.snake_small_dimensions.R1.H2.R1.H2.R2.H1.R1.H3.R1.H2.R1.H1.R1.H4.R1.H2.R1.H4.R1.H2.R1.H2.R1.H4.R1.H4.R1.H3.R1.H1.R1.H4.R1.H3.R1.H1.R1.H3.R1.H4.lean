import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s28683 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 105015240155279) (lf 9371972895929856196636) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672278) (lf 11812372500) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 1135014318682636312) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 9371954890327439704108) (lf 3825639449) (lf 3825639449)) (node (lf 105181121517887267174711324) (lf 15973220462) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 7852564565)) (node (node (lf 1288081174635470874) (lf 878304193998700596) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 17114325151) (lf 9298239993616737894484) (lf 17114325151) (lf 17114325151)) (node (lf 107598678058756990325784612) (lf 127558247841886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 1148555360443547838)) (node (node (lf 125906229436549) (lf 1080990367493259366) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695939) (lf 14899634270) (lf 1695939) (lf 1695939)) (lf 108807751488355205487591464) (lf 3178789))) (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132504104607919) (lf 8855211866882985787432) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868617) (lf 120956211920916) (lf 16711868617) (lf 16711868617)) (lf 131407411994799)) (node (node (lf 10671546503) (lf 1144021518205829148) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 1441852) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 974951)) (node (node (lf 8191210140627843104918) (lf 1080971125435793466) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1859779) (lf 9298276031209849946212) (lf 1859779) (lf 1859779)) (lf 134705543946405) (lf 8389533793)) (node (node (lf 15503515811) (lf 9371657643955939688476) (lf 15503515811) (lf 15503515811)) (node (lf 15906611405) (lf 882790198889971738) (lf 15906611405) (lf 15906611405)) (lf 136904835899561) (lf 3391797))) (node (node (node (lf 4899282969) (lf 3359091) (lf 4899282969) (lf 4899282969)) (node (lf 1466531) (lf 9150548923247225389096) (lf 1466531) (lf 1466531)) (node (lf 1117010369560772760) (lf 11812421658) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 132507057856689)) (node (node (lf 10404369013426501156891) (lf 900827139132686376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 9298276008120105762874) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 13288128572) (lf 140202699612375) (lf 140202699612375)) (lf 16980599019)) (node (node (lf 8265006124671624773784) (lf 1008916280780783688) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217821735768159698950) (lf 16577200188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407277777095) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 9297933718055750565916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698602707) (lf 13154500676) (lf 14698602707) (lf 14698602707)) (lf 15906726115) (lf 3309885))) (node (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 9298239969427482083368) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 882795697656070180) (lf 14967070931) (lf 14967070931)) (lf 2023603)) (node (node (lf 4093878293) (lf 1026927928967725100) (lf 4093878293) (lf 4093878293)) (node (lf 4362592303) (lf 8855392028460266979400) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 130855037943876) (lf 6913040483) (lf 6913040483)) (lf 139104664527069)) (node (node (lf 55528894308389) (lf 1026938375871692886) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147973) (lf 107756703416371) (lf 128106595147973) (lf 128106595147973)) (lf 62129454243881) (lf 3375385)) (node (node (lf 11879686309) (lf 9371846795140289593372) (lf 11879686309) (lf 11879686309)) (node (lf 14295916693) (lf 1062977064938602600) (lf 14295916693) (lf 14295916693)) (lf 110016824881924623630434348) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3244381) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 9298239962830412316700) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 990873288056471572) (lf 14430134471) (lf 14430134471)) (lf 69826572574823)) (node (node (lf 7822230218758660702340) (lf 878300893853155356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 8855473077860397006892) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 882795691481989156) (lf 139103053766813) (lf 139103053766813)) (lf 16712114405)) (node (node (lf 122606352326811) (lf 963877534721294388) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115288670369) (lf 9150666047623862812768) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681093) (lf 130857453863016) (lf 130307497681093) (lf 130307497681093)) (lf 8523849841)) (node (node (lf 8412526037914533249156) (lf 1117024662070427760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 15838576691) (lf 1925315) (lf 1925315)) (lf 128108608659657) (lf 3326245))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 132504104607913) (lf 9297996775047603634216) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950549) (lf 130851816718356) (lf 16711950549) (lf 16711950549)) (lf 8855513644349823500462)) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 9371954894725486215220) (lf 12819325083) (lf 12819325083)) (node (lf 53332690034775) (lf 13288996934) (lf 53332690034775) (lf 53332690034775)) (lf 2023655)) (node (node (lf 88521357631641) (lf 900827140743299136) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953940561512800755778) (lf 9298276037806919712880) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9003056068993060733092) (lf 8121098305)) (node (node (lf 8486285992611741450374) (lf 7822176177757792567324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 882795696448110628) (lf 7449731143) (lf 7449731143)) (lf 136904835670185) (lf 3522869))) (node (node (node (lf 630829) (lf 3539315) (lf 630829) (lf 630829)) (node (lf 93091568025198314593337380) (lf 9150593959243499175976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376104027) (lf 990876586591354906) (lf 6376104027) (lf 6376104027)) (lf 132507124990128)) (node (node (lf 837756402579759250) (lf 1026927928699289640) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221912093) (lf 8855446067257749012544) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 15570108476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114816731)) (node (node (lf 1335331) (lf 1117002671837872200) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 98418103189540) (lf 127008023109831) (lf 127008023109831)) (lf 9076870068535266394310) (lf 3227913)) (node (node (lf 1044936280432255140) (lf 9371756723147742019612) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 51132995625029) (lf 1071964472984059972) (lf 51132995625029) (lf 51132995625029)) (lf 16846282987) (lf 3440961))) (node (node (node (lf 29138736029715) (lf 878288798956634136) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023609) (lf 6641611587432091074604) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 107762877497404) (lf 16846119067) (lf 16846119067)) (lf 1859795)) (node (node (lf 10478164998020038606868) (lf 1135014320024813612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228341791) (lf 9371954905720602493000) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 8707908145663846449220) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 139105000063196)) (node (node (lf 10773348927599370608674) (lf 1144031966183538774) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 630851) (lf 135804450734140) (lf 630851) (lf 630851)) (lf 66528037642341) (lf 3522841)) (node (node (lf 129754184655012) (lf 9298113862040845713436) (lf 129754184655012) (lf 129754184655012)) (node (lf 16443482325) (lf 7305604288900155785236) (lf 16443482325) (lf 16443482325)) (lf 139104127639781) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 110621361578709332567834702)) (node (node (lf 2080579607) (lf 954870333855924252) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 9298276000423524368428) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218701) (lf 8191237164420267802660) (lf 139103322218701) (lf 139103322218701)) (lf 16980549845)) (node (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115624206496) (lf 9372063005305799114848) (lf 106115624206496) (lf 106115624206496)) (lf 130307766132933) (lf 8523817057)) (node (node (lf 3154452519) (lf 1144050657881211000) (lf 3154452519) (lf 3154452519)) (node (lf 6241755205) (lf 15973376110) (lf 6241755205) (lf 6241755205)) (lf 132506789404841) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564880044) (lf 7822320299542938452008) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711852185) (lf 8707908119275567382548) (lf 16711852185) (lf 16711852185)) (lf 1974385)) (node (node (lf 10805780631) (lf 1080971123556745246) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026797) (lf 9150449853951027707962) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 15839133804) (lf 69825498701855) (lf 69825498701855)) (lf 16712114409)) (node (node (lf 123705863954585) (lf 1026927930309902400) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 1163315) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 57731273482279) (lf 14167666970339222224960)) (node (node (lf 97318121824421) (lf 8855193845887406506012) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165199) (lf 107763951845444) (lf 13893165199) (lf 13893165199)) (lf 9150634525732254580904) (lf 3473719))) (node (node (node (lf 113261375774854) (lf 3449251) (lf 113261375774854) (lf 113261375774854)) (node (lf 134702591025317) (lf 9150611973642008690728) (lf 134702591025317) (lf 134702591025317)) (node (lf 8255168603) (lf 108861986488346) (lf 8255168603) (lf 8255168603)) (lf 811091)) (node (node (lf 981886983952621714) (lf 1135014319756378152) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810925) (lf 8855464081656258527296) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 108864805060676) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 16577232932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9076870067985174806694) (lf 3244301)) (node (node (lf 128655344124076) (lf 8412553052910864777244) (lf 128655344124076) (lf 128655344124076)) (node (lf 64327135043605) (lf 1071965572495687750) (lf 64327135043605) (lf 64327135043605)) (lf 1941613) (lf 3178821))) (node (node (node (lf 46732801187861) (lf 878300893584719896) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 9150422824656682041388) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 13154648132) (lf 68725718605853) (lf 68725718605853)) (lf 2007157)) (node (node (lf 121506840682645) (lf 954870335063883822) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 8855473093253559795784) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 127556637229126) (lf 55531981545509) (lf 55531981545509)) (lf 8523735135)) (node (node (lf 99517413499043) (lf 1117015865977405536) (lf 99517413499043) (lf 99517413499043)) (node (lf 876623) (lf 1112510067393658948) (lf 876623) (lf 876623)) (lf 66527500738601) (lf 3277083)) (node (node (lf 166033638277167) (lf 9371909845535072895004) (lf 166033638277167) (lf 166033638277167)) (node (lf 16443416725) (lf 87970862825492) (lf 16443416725) (lf 16443416725)) (lf 132507057627309) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 6641602578033813061672) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150809) (lf 8707745989688981749780) (lf 14430150809) (lf 14430150809)) (lf 110621361574202983892762670)) (node (node (lf 10268893319) (lf 1080949679992627228) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9150449847353957941294) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 122056797306916) (lf 139103053717661) (lf 139103053717661)) (lf 16443416757)) (node (node (lf 122606218076303) (lf 900827140340645946) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 9298194966416557129828) (lf 581699) (lf 581699)) (lf 128108474179749) (lf 8523620417)) (node (node (lf 11745435815) (lf 9372026936926361485336) (lf 11745435815) (lf 11745435815)) (node (lf 761933) (lf 81373390405652) (lf 761933) (lf 761933)) (lf 136905372803301) (lf 3440943))) (node (node (node (lf 2751668231) (lf 3260783) (lf 2751668231) (lf 2751668231)) (node (lf 483379) (lf 8855337967672552390696) (lf 483379) (lf 483379)) (node (lf 16711753881) (lf 10738679834) (lf 16711753881) (lf 16711753881)) (lf 7584194665)) (node (node (lf 828750302635278484) (lf 878296496611885096) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504349) (lf 9150611983537613340730) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 13153894460) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2056315)) (node (node (lf 123708011454621) (lf 1135014321366990912) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 12013699092) (lf 1630279) (lf 1630279)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 128104984289445) (lf 7822194192156302082076) (lf 128104984289445) (lf 128104984289445)) (node (lf 1071978770998018190) (lf 1163324) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7449976939) (lf 3391803))) (node (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 9150620980841263448104) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967087323) (lf 129752707727386) (lf 14967087323) (lf 14967087323)) (lf 2007267)) (node (node (lf 51129237069845) (lf 878307491996762156) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 9298276011418640646208) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025212065) (lf 120959433146436) (lf 123710025212065) (lf 123710025212065)) (lf 8389369917)) (node (node (lf 1351717) (lf 1117009268907638868) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1441911) (lf 4899528773) (lf 4899528773)) (lf 57731273498697) (lf 3178773)) (node (node (lf 4094009381) (lf 8412616103305648078876) (lf 4094009381) (lf 4094009381)) (node (lf 12544308434414017740820) (lf 15838855276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 68726792429613) (lf 3293509))) (node (node (node (lf 99516071190675) (lf 1008913529116033048) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361316282518) (lf 9371909854331165917228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 14765260892) (lf 68725718556701) (lf 68725718556701)) (lf 8121131061)) (node (node (lf 1302559) (lf 1080971124630487086) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9372026963314640552008) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 122060555403356) (lf 64328745918533) (lf 64328745918533)) (lf 140204578693311)) (node (node (lf 125906229469349) (lf 1080989267981631588) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695949) (lf 13289021510) (lf 1695949) (lf 1695949)) (lf 62129453998121) (lf 3359007)) (node (node (lf 11879702671) (lf 9371954881531346681884) (lf 11879702671) (lf 11879702671)) (node (lf 9003002017000365523092) (lf 1044923084413141012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298240007368016167116) (lf 3473749))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 131404458762415) (lf 8855473069064303984668) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419007622332438) (lf 990888684977618964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9298240007367613317292)) (node (node (lf 6641530511650192507012) (lf 1144021517937393688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 8486529189186280128556) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715324264476) (lf 1044956070567280732) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 7852564533)) (node (node (lf 1288081174635470870) (lf 878307492533633076) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581121) (lf 9150621006130030886998) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 129757271130206) (lf 130307766132963) (lf 130307766132963)) (lf 1148553160883421374)) (node (node (lf 6641602578041397330052) (lf 1117019164512288870) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 16577708126) (lf 1794255) (lf 1794255)) (lf 108807751488355205353373736) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766697) (lf 9150359772062875484200) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430052505) (lf 122055723565076) (lf 14430052505) (lf 14430052505)) (lf 140203773452463)) (node (node (lf 14429708439) (lf 878294296917508126) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 9298239972726016966702) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 13154779204) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 974935)) (node (node (lf 8191210140627843104910) (lf 1116999922454822970) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 9372063007504822370404) (lf 1613893) (lf 1613893)) (lf 9003074085041039229124) (lf 8389533761)) (node (node (lf 11745419399) (lf 6346436651858344083484) (lf 11745419399) (lf 11745419399)) (node (lf 129757137707204) (lf 10335928346) (lf 129757137707204) (lf 129757137707204)) (lf 136905372803273) (lf 3424565))) (node (node (node (lf 1188989886728962054) (lf 3391859) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 1466515) (lf 8412724196293774934056) (lf 1466515) (lf 1466515)) (node (lf 1117015867253129368) (lf 990888685380272154) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 132507124990184)) (node (node (lf 10404369013426366930962) (lf 954870334661230632) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977645) (lf 8265042170506912530496) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 1044943972181000252) (lf 140202699579551) (lf 140202699579551)) (lf 16980599003)) (node (node (lf 1008911880453079196) (lf 1026930679290298440) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486189767) (lf 1466528) (lf 127007486189767) (lf 127007486189767)) (lf 131407277777063) (lf 3383707)) (node (node (lf 1044931881915957412) (lf 7822203199355556839452) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430134419) (lf 999906878946000964) (lf 14430134419) (lf 14430134419)) (lf 16846266603) (lf 3350935))) (node (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 9372026945722454507560) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 11007164452) (lf 16846151899) (lf 16846151899)) (lf 2056419)) (node (node (lf 6241361941) (lf 1035935128222482476) (lf 6241361941) (lf 6241361941)) (node (lf 4362592287) (lf 9150539933640156676168) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 8560280149878373056580) (lf 15504023779) (lf 15504023779)) (lf 1139548161054703836)) (node (node (lf 55528894341157) (lf 1080981571400237142) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 135802839924796) (lf 15638012103) (lf 15638012103)) (lf 66527500755017) (lf 3408153)) (node (node (lf 15906250925) (lf 8265096193911231774748) (lf 15906250925) (lf 15906250925)) (node (lf 121510330785989) (lf 1071984264193359976) (lf 121510330785989) (lf 121510330785989)) (lf 110016824868412175078228012) (lf 3260743)))) (node (node (node (node (lf 1161964990027153414) (lf 3277149) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 12819226767) (lf 9372026939125384740892) (lf 12819226767) (lf 12819226767)) (node (lf 14967038151) (lf 1044916484390223892) (lf 14967038151) (lf 14967038151)) (lf 62129856897071)) (node (node (lf 7822230220957683957892) (lf 878304192388087836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639529) (lf 9150620983040286703660) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928845) (lf 11006345252) (lf 123709890928845) (lf 123709890928845)) (lf 16712114389)) (node (node (lf 88521357582479) (lf 1008913530995081268) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194036617376) (lf 9298240000213807661152) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130307497681061) (lf 130857722298476) (lf 130307497681061) (lf 130307497681061)) (lf 8523849825)) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (lf 128108608659625) (lf 3375401))) (node (node (node (lf 581639) (lf 3195245) (lf 581639) (lf 581639)) (node (lf 864788446912544936) (lf 9150449844055423057960) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101239449) (lf 8560280123490093989908) (lf 15101239449) (lf 15101239449)) (lf 9372026984762365821102)) (node (node (lf 3825410069) (lf 954870333990141982) (lf 3825410069) (lf 3825410069)) (node (lf 16845856923) (lf 9372026952319524274228) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701915) (lf 14765391964) (lf 69825498701915) (lf 69825498701915)) (lf 2023639)) (node (node (lf 106113677910173) (lf 954870336271843392) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940565911115702338) (lf 9372063014101892137072) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 9003074083391570215076) (lf 8120967233)) (node (node (lf 1384489) (lf 8264898035527627112476) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 11007016996) (lf 7449862223) (lf 7449862223)) (lf 9150666052579048063176) (lf 3359031))) (node (node (node (lf 147339658756124) (lf 3252619) (lf 147339658756124) (lf 147339658756124)) (node (lf 93091568025198314593337364) (lf 9371954888128416448552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869907) (lf 1062934181703024666) (lf 6241869907) (lf 6241869907)) (lf 132507124957360)) (node (node (lf 981871590655615122) (lf 1035935127954047016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311917) (lf 9150593972437638709312) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 15838576700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17114816699)) (node (node (lf 2617548835) (lf 1135017070347386952) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093634) (lf 98417297031204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9076870068535266394278) (lf 3326217)) (node (node (lf 12550791341) (lf 7379535384781250838556) (lf 12550791341) (lf 12550791341)) (node (lf 46734814781461) (lf 13288718406) (lf 46734814781461) (lf 46734814781461)) (lf 1958123) (lf 3506497))) (node (node (node (lf 29139004497941) (lf 878294296514854936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 1310780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1859763)) (node (node (lf 88521223397525) (lf 1144021519279570988) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341883) (lf 8486529204579442917448) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 8781695121958818873412) (lf 1876069) (lf 1876069)) (lf 1139548161054703836)) (node (node (lf 10773348927599370633253) (lf 1026943873429831776) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 745549) (lf 1112497972765573188) (lf 745549) (lf 745549)) (lf 62129454227529) (lf 3162395)) (node (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 84672327663636) (lf 14832803989) (lf 14832803989)) (lf 139104396091621) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 131404458745999) (lf 7895981169550786134046) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101255893) (lf 8117450179329202356244) (lf 15101255893) (lf 15101255893)) (lf 110620845065368920025317422)) (node (node (lf 5838675991) (lf 963877533110681628) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 9372062976718496792620) (lf 12416622745) (lf 12416622745)) (node (lf 123709890863261) (lf 8707745998485074772004) (lf 123709890863261) (lf 123709890863261)) (lf 16980549813)) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 869299194036617376) (lf 9372081019704308629600) (lf 869299194036617376) (lf 869299194036617376)) (lf 130307766132901) (lf 8523817025)) (node (node (lf 6912548903) (lf 1144052856904466556) (lf 6912548903) (lf 6912548903)) (node (lf 7315497029) (lf 16577839214) (lf 7315497029) (lf 7315497029)) (lf 136904835915977) (lf 3522857))) (node (node (node (lf 13355901063) (lf 3162479) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564880040) (lf 8265042157312772997160) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711950537) (lf 8781695095570539806740) (lf 16711950537) (lf 16711950537)) (lf 62129856946281)) (node (node (lf 101715631349909) (lf 1116999920575774750) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026781) (lf 9298023806540972556346) (lf 35738222026781) (lf 35738222026781)) (node (lf 52232909938719) (lf 15973351534) (lf 52232909938719) (lf 52232909938719)) (lf 16712114361)) (node (node (lf 123708011454623) (lf 1035935129564659776) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 1466510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61029942616135) (lf 3162371)) (node (node (lf 128104447402149) (lf 9150341751067296202780) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 1441934) (lf 16040845519) (lf 16040845519)) (lf 9150666052579047833768) (lf 3506487))) (node (node (node (lf 113261375897743) (lf 3473785) (lf 113261375897743) (lf 113261375897743)) (node (lf 134702322458773) (lf 9298185926231953539112) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 120956614574106) (lf 6376087579) (lf 6376087579)) (lf 111830139851395718072385586)) (node (node (lf 1286173) (lf 1144021519011135528) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 9150666030031676768320) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 8117459212916736180292) (lf 6510338141) (lf 6510338141)) (lf 8389615725)) (node (node (lf 15235063971) (lf 1026937276360065108) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 107764153450564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1908841) (lf 3260685)) (node (node (lf 128655344107682) (lf 9150422815860589019164) (lf 128655344107682) (lf 128655344107682)) (node (lf 12544308438262509879364) (lf 14765113436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727060930661) (lf 3195205))) (node (node (node (lf 10182836931263069331474) (lf 878307490654584856) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 2023615) (lf 8265042159511796252716) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 1044942876427747396) (lf 68725987057749) (lf 68725987057749)) (lf 8389599349)) (node (node (lf 87971467575444) (lf 963877534318641198) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971973) (lf 129755660517446) (lf 59930430971973) (lf 59930430971973)) (lf 8523735103)) (node (node (lf 125906229436579) (lf 1135030264486920288) (lf 125906229436579) (lf 125906229436579)) (node (lf 876611) (lf 1044942877702815812) (lf 876611) (lf 876611)) (lf 57731139051561) (lf 3293467)) (node (node (lf 1360147564766552102) (lf 8855446047466539712540) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 134705007206597) (lf 882793497827508244) (lf 134705007206597) (lf 134705007206597)) (lf 139104127590605) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 132503030849709) (lf 8264916056523206393896) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101255881) (lf 108861583835156) (lf 15101255881) (lf 15101255881)) (lf 140203907735783)) (node (node (lf 14429659287) (lf 1080971123422527516) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 9298023799943902789678) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 127554355527716) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9298276040562678857908)) (node (node (lf 122608365592719) (lf 954870335869190202) (lf 122608365592719) (lf 122608365592719)) (node (lf 1614019) (lf 9371981942711529554020) (lf 1614019) (lf 1614019)) (lf 134706081079493) (lf 8389599345)) (node (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 893005) (lf 9933275156) (lf 893005) (lf 893005)) (lf 132506789388489) (lf 3457327))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 417827) (lf 9150485872852442087464) (lf 417827) (lf 417827)) (node (lf 1117015867253227720) (lf 990879889287249946) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 132507192107241)) (node (node (lf 1269787) (lf 878297596123529256) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9150666026733141884986) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 990899676335603772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523849851)) (node (node (lf 123708011454617) (lf 1144021520621748288) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 135800021286938) (lf 56630687899719) (lf 56630687899719)) (lf 108203214782563847118569510) (lf 3326211)) (node (node (lf 128105521160357) (lf 8264916049926136627228) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839167571) (lf 120955809267772) (lf 5839167571) (lf 5839167571)) (lf 7449960547) (lf 3440955))) (node (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 9298194933431208296488) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853203) (lf 130852219371546) (lf 14832853203) (lf 14832853203)) (lf 2007251)) (node (node (lf 4093878299) (lf 954870334929666092) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899516968988) (lf 9372062987713613070400) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321377) (lf 122058944790596) (lf 15101321377) (lf 15101321377)) (lf 68726792364093)) (node (node (lf 55528088969251) (lf 1135023667417153620) (lf 55528088969251) (lf 55528088969251)) (node (lf 7047028807) (lf 2023600) (lf 7047028807) (lf 7047028807)) (lf 57731273498665) (lf 3195157)) (node (node (lf 59927477723173) (lf 8855337961075482624028) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509764628) (lf 15973073006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 110016824881924623630630988) (lf 3342661))) (node (node (node (lf 99516339658901) (lf 1026927927625547800) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 8486511174787770613804) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983244) (lf 14899478622) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 8389566565)) (node (node (lf 52228882915351) (lf 1116999921649516590) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325179) (lf 9298276015816687157320) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918501) (lf 127558113624156) (lf 64328745918501) (lf 64328745918501)) (lf 140203773386943)) (node (node (lf 125905424130181) (lf 1117018065000661092) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679555) (lf 16577511494) (lf 1679555) (lf 1679555)) (lf 66527500509225) (lf 3473695)) (node (node (lf 16040468655) (lf 8855464061865049227292) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 7231862348601457147924) (lf 1761367) (lf 1761367)) (lf 9298240007368016167084) (lf 3490133))))) (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 131403519221903) (lf 9150620974244193681436) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248573974) (lf 882786895388966932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1957999)) (node (node (lf 7822122132367603810436) (lf 878294296783290396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 8855464070661142249516) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218715) (lf 882802294994272292) (lf 139103322218715) (lf 139103322218715)) (lf 7852433461)) (node (node (lf 88521357615255) (lf 900827139937992756) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441187619047702584) (lf 9150666042126304673878) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108474425541) (lf 130856782774366) (lf 128108474425541) (lf 128108474425541)) (lf 9408965512754617893054)) (node (node (lf 8412526040113757855906) (lf 1135033563021803622) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 15570722920) (lf 1925327) (lf 1925327)) (lf 132506789404901) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3539303) (lf 13221666949) (lf 13221666949)) (node (lf 132503030833321) (lf 8412499016312405999656) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868569) (lf 127553281785876) (lf 16711868569) (lf 16711868569)) (lf 9372026984762366017742)) (node (node (lf 14429642887) (lf 878300893987373086) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8265042163909842763828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 1044942877501489220) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2040055)) (node (node (lf 8191210140627843072142) (lf 1135014320964337722) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042054213) (lf 9150666050922397696102) (lf 55531042054213) (lf 55531042054213)) (lf 9003074085041039229092) (lf 8389402689)) (node (node (lf 15503581351) (lf 6862945485923151052828) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1310862) (lf 1695823) (lf 1695823)) (lf 136905372803241) (lf 3473717))) (node (node (node (lf 368669) (lf 3473779) (lf 368669) (lf 368669)) (node (lf 1482805) (lf 8486511172588747358248) (lf 1482805) (lf 1482805)) (node (lf 1117015867118911640) (lf 882790193923850266) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1085498367919587504)) (node (node (lf 102815008792731) (lf 963877533915988008) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 9371846814931498893376) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 14764703804) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16980598971)) (node (node (lf 1008911880453079192) (lf 1035937878545055816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023060679) (lf 2023584) (lf 127008023060679) (lf 127008023060679)) (lf 131407143526599) (lf 3178761)) (node (node (lf 1044936279962468516) (lf 8855220867485170778140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8043744303020015894674) (lf 1044942875219787844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1941739) (lf 3375425))) (node (node (node (lf 7748434236364146507923) (lf 3309953) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 9372062974519473537064) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 107763951992900) (lf 14967070875) (lf 14967070875)) (lf 2056403)) (node (node (lf 51131384569877) (lf 1080971124496269356) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523358271) (lf 8855446071655795523656) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 8707854102468317904964) (lf 15772475619) (lf 15772475619)) (lf 139105000128748)) (node (node (lf 10773132750418941878306) (lf 1117010368419266646) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15638012101) (lf 1466428) (lf 15638012101) (lf 15638012101)) (lf 66527500754985) (lf 3424537)) (node (node (lf 15906218149) (lf 8855392004271011168284) (lf 15906218149) (lf 15906218149)) (node (lf 121510330785941) (lf 693635710502256660) (lf 121510330785941) (lf 121510330785941)) (lf 110016824881924623227781164) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 9298275991627431346204) (lf 16040583343) (lf 16040583343)) (node (lf 14967038103) (lf 1062930883168141332) (lf 14967038103) (lf 14967038103)) (lf 69826572574767)) (node (node (lf 7822230220957885309060) (lf 878307490923020316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639513) (lf 9150666019036560490540) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 107763145932836) (lf 139103322218709) (lf 139103322218709)) (lf 16712114357)) (node (node (lf 122606352326807) (lf 1026927929504596020) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115624272048) (lf 9372026976508780085344) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909316706469) (lf 8781713156148537688168) (lf 125909316706469) (lf 125909316706469)) (lf 8523849793)) (node (node (lf 8412526040113757855876) (lf 1144046259834699888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053962173398220994) (lf 15838666860) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 136905372803303) (lf 3408169))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 8855301943827497320616) (lf 9298023796645367906344) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711852233) (lf 8707854076080038838292) (lf 16711852233) (lf 16711852233)) (lf 9372026984762097385646)) (node (node (lf 1261038683667218452) (lf 1008913529518686238) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004372998078618) (lf 9372062981116543303732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 14899609694) (lf 69825498701911) (lf 69825498701911)) (lf 2039929)) (node (node (lf 123705863954589) (lf 963877535526600768) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 9372081028500401651824) (lf 125908377247941) (lf 125908377247941)) (lf 9003074085041038983332) (lf 7584096321)) (node (node (lf 7046766629) (lf 8412471988117571960860) (lf 7046766629) (lf 7046766629)) (node (lf 14966972615) (lf 1044925283033743396) (lf 14966972615) (lf 14966972615)) (lf 9150666052579048063144) (lf 3408183))) (node (node (node (lf 95668115988614) (lf 3375481) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568007182266614972436) (lf 8486529186987256873000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255152219) (lf 107762474844186) (lf 8255152219) (lf 8255152219)) (lf 132506990739632)) (node (node (lf 981886983952629915) (lf 1080971124227833896) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311901) (lf 9298167925027583557696) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 15972810812) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16846119099)) (node (node (lf 10699552943005363372067) (lf 1144024269602144328) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7896134315035445444742) (lf 11006271524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076843046387410583718) (lf 3178765)) (node (node (lf 102266259734690) (lf 7822257242551085383708) (lf 102266259734690) (lf 102266259734690)) (node (lf 64327672045637) (lf 999907978457628742) (lf 64327672045637) (lf 64327672045637)) (lf 1925347) (lf 3522881))) (node (node (node (lf 46731190542357) (lf 878296495538143256) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 8486313016404165951532) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 120957017227324) (lf 1810525) (lf 1810525)) (lf 1728691)) (node (node (lf 121506840682651) (lf 878307492130979886) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 8855464086054305038408) (lf 4228243487) (lf 4228243487)) (node (lf 57731139264581) (lf 120959567364166) (lf 57731139264581) (lf 57731139264581)) (lf 139104597410012)) (node (node (lf 99517145063587) (lf 1035951072684589152) (lf 99517145063587) (lf 99517145063587)) (node (lf 876621) (lf 13154803780) (lf 876621) (lf 876621)) (lf 62129454227497) (lf 3195163)) (node (node (lf 166030416928806) (lf 8265105201110486532124) (lf 166030416928806) (lf 166030416928806)) (node (lf 16443416773) (lf 8117261028144852451348) (lf 16443416773) (lf 16443416773)) (lf 132507057823917) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 8264916051025648255006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150857) (lf 8191237155624174780436) (lf 14430150857) (lf 14430150857)) (lf 110621361578709332567638062)) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 9150422825756193669166) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 108862657576996) (lf 139103322218653) (lf 139103322218653)) (lf 16443547861)) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115221553312) (lf 8855473108646722584676) (lf 106115221553312) (lf 106115221553312)) (lf 134705812644037) (lf 8523751521)) (node (node (lf 6912598055) (lf 9371648634557661675544) (lf 6912598055) (lf 6912598055)) (node (lf 630853) (lf 1112519965414375528) (lf 630853) (lf 630853)) (lf 136904835915945) (lf 3359023))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564863656) (lf 8412616109902717845544) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101141145) (lf 87971265478682) (lf 15101141145) (lf 15101141145)) (lf 7584211053)) (node (node (lf 10805780629) (lf 1135014319085289502) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311931) (lf 9150485882748046737466) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 1071984266475061352) (lf 69825364451359) (lf 69825364451359)) (lf 16712016057)) (node (node (lf 106113677893785) (lf 1080971125838446656) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670170696942895236) (lf 1163383) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 61029808365639) (lf 3195139)) (node (node (lf 128104984289447) (lf 9297915703657241051164) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972559) (lf 127555161145448) (lf 14966972559) (lf 14966972559)) (lf 9150666052578913616040) (lf 3522871))) (node (node (node (lf 927837191354310790) (lf 3506553) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 828761849185206420) (lf 9371972902526925963304) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586587) (lf 122056126218266) (lf 6107586587) (lf 6107586587)) (lf 2023669)) (node (node (lf 1946378261) (lf 878300894926897196) (lf 1946378261) (lf 1946378261)) (node (lf 68723570745373) (lf 9298239982621621616704) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556818524) (lf 8560181070686570725444) (lf 193520556818524) (lf 193520556818524)) (lf 8389501021)) (node (node (lf 1368227) (lf 1035944475614822484) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1441843) (lf 1646665) (lf 1646665)) (lf 62129454243941) (lf 3293453)) (node (node (lf 128655344124066) (lf 8855301932278463594524) (lf 128655344124066) (lf 128655344124066)) (node (lf 12544200348022960848916) (lf 14899331166) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 62129722662957) (lf 3227973))) (node (node (node (lf 10182981046451145187346) (lf 900827138058944536) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1368215) (lf 9150485875051465343020) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 13288865862) (lf 53332555767837) (lf 53332555767837)) (lf 8121131109)) (node (node (lf 120957017759898) (lf 1008913530592428078) (lf 120957017759898) (lf 120957017759898)) (node (lf 17114341567) (lf 9150666034429723279432) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 130855172161606) (lf 59930430971941) (lf 59930430971941)) (lf 140204578824415)) (node (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 876635) (lf 1112516664463523908) (lf 876635) (lf 876635)) (lf 66528037642313) (lf 3326235)) (node (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 10738630676) (lf 121510330671253) (lf 121510330671253)) (lf 139104127590573) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 106114751783081) (lf 8412490009113151242280) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950551) (lf 8117459186528457113620) (lf 16711950551) (lf 16711950551)) (lf 132507192058031)) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 9150485876150976970798) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 129753378816036) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 991351)) (node (node (lf 7010483411371519295630) (lf 1008913531397734458) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630403) (lf 9150666049822886068324) (lf 1630403) (lf 1630403)) (lf 134706081079461) (lf 8389599329)) (node (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 14832738501) (lf 1044916486940721172) (lf 14832738501) (lf 14832738501)) (lf 132506789388457) (lf 3506479))) (node (node (node (lf 598041) (lf 3309935) (lf 598041) (lf 598041)) (node (lf 1482931) (lf 9298059825442386935848) (lf 1482931) (lf 1482931)) (node (lf 1008923978503880856) (lf 1044923084815794202) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 132507192107185)) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9298239979323086733370) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 1044942872669356092) (lf 140202833862871) (lf 140202833862871)) (lf 8389615675)) (node (node (lf 864779649745649816) (lf 954873085252239432) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98530627489893313900199942) (lf 12013748250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407277777123) (lf 3350935)) (node (node (lf 128105521225897) (lf 8412490002516081475612) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 127552879132732) (lf 14430150867) (lf 14430150867)) (lf 8255299691) (lf 3506491))) (node (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 9371981909726180720680) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 8191345245313766752282) (lf 16846135515) (lf 16846135515)) (lf 2007219)) (node (node (lf 6241361947) (lf 963877534184423468) (lf 6241361947) (lf 6241361947)) (node (lf 1564735) (lf 9372081002112122585152) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 127556503011396) (lf 15101304993) (lf 15101304993)) (lf 114852565098911132447113276)) (node (node (lf 29140078370853) (lf 1144030866671910996) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028805) (lf 127555362750568) (lf 7047028805) (lf 7047028805)) (lf 66528037642343) (lf 3227925)) (node (node (lf 7315234853) (lf 9150485866255372320796) (lf 7315234853) (lf 7315234853)) (node (lf 14832804051) (lf 999920073085534300) (lf 14832804051) (lf 14832804051)) (lf 110016824881924623630630956) (lf 3162439))) (node (node (node (lf 99516071190661) (lf 1080971123154092056) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 8855446056262632734764) (lf 4362543157) (lf 4362543157)) (node (lf 105180088500219139439820828) (lf 15570567272) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8389566549)) (node (node (lf 52231030431771) (lf 1135014320159031342) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 59930162274341) (lf 129757136912476) (lf 59930162274341) (lf 59930162274341)) (lf 1148555360443678942)) (node (node (lf 99517413499013) (lf 1135032463510175844) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794253) (lf 14765416540) (lf 1794253) (lf 1794253)) (lf 108807751488355205487820872) (lf 3490079)) (node (node (lf 97318524477583) (lf 9150611967044938924060) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641470535) (lf 90169885884436) (lf 52232641470535) (lf 52232641470535)) (lf 8855504637150434525356) (lf 3539285))))) (node (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (node (lf 11745419407) (lf 9150666010240467468316) (lf 11745419407) (lf 11745419407)) (node (lf 14967038163) (lf 9932603412) (lf 14967038163) (lf 14967038163)) (lf 62129856929895)) (node (node (lf 7822230220957885309074) (lf 878296495806578716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 9150611975841031946284) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 11812503588) (lf 139103053766869) (lf 139103053766869)) (lf 16980582645)) (node (node (lf 88521357615247) (lf 954870335466537012) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691323553) (lf 8855464099248444571744) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425509) (lf 129757942218856) (lf 128108474425509) (lf 128108474425509)) (lf 8523849849)) (node (node (lf 8412490009117514285188) (lf 1144040762276560998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 16577790056) (lf 1794243) (lf 1794243)) (lf 136904835916005) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 8412553059507934543912) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239497) (lf 129752305074196) (lf 15101239497) (lf 15101239497)) (lf 9372026984762366017710)) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909018) (lf 9371846808334429126708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1062957276011003972) (lf 1826911) (lf 1826911)) (lf 2089207)) (node (node (lf 8191210140077751713934) (lf 1144021520219095098) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868503918762827842) (lf 9372026979807314968678) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 8707908163813707907236) (lf 8121098337)) (node (node (lf 15503515783) (lf 7379454319987958022172) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 96768030261284) (lf 6375989319) (lf 6375989319)) (lf 132506789159081) (lf 3506485))) (node (node (node (lf 630813) (lf 3506547) (lf 630813) (lf 630813)) (node (lf 33538661720085) (lf 8855446054063609479208) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 10335256602) (lf 1794139) (lf 1794139)) (lf 1085498367919587504)) (node (node (lf 120409073901723) (lf 1008913530189774888) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311925) (lf 9298113881832055013440) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 14898937916) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17114816747)) (node (node (lf 1008911880453062808) (lf 1080973874818842696) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127007083520135) (lf 135804451291228) (lf 127007083520135) (lf 127007083520135)) (lf 131407143297191) (lf 3211529)) (node (node (lf 1044936280432255142) (lf 9297942725255005323292) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1744981) (lf 1062957273729302596) (lf 1744981) (lf 1744981)) (lf 16040943843) (lf 3408193))) (node (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 9372080988917983051816) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1441952) (lf 14698569883) (lf 14698569883)) (lf 2056371)) (node (node (lf 6241624093) (lf 1116999921515298860) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 9150593976835685220424) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 8560289157077627813956) (lf 15504007331) (lf 15504007331)) (lf 139105000128732)) (node (node (lf 10773348923201055662114) (lf 1135024766928781398) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127556839325892) (lf 2023484) (lf 127556839325892) (lf 127556839325892)) (lf 57731273269289) (lf 3490073)) (node (node (lf 130304007577765) (lf 9150539909450900865052) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804037) (lf 7231817312605183361044) (lf 14832804037) (lf 14832804037)) (lf 139104396091627) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 9372062967922403770396) (lf 16040452239) (lf 16040452239)) (node (lf 14430036119) (lf 7305793440084505690132) (lf 14430036119) (lf 14430036119)) (lf 69826438291503)) (node (node (lf 1237015) (lf 900827138327379996) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9372026947921477763116) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 8117450188125295378468) (lf 123709890928797) (lf 123709890928797)) (lf 16980549861)) (node (node (lf 105014166282383) (lf 1080971125033140276) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115624272032) (lf 9298276029010826690656) (lf 106115624272032) (lf 106115624272032)) (lf 134706081112293) (lf 8523817073)) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 16577822828) (lf 1679437) (lf 1679437)) (lf 132506789404873) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 1080961229026328744) (lf 9371810772940340330536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295834777) (lf 8560289130689348747284) (lf 14295834777) (lf 14295834777)) (lf 9372022478413690945710)) (node (node (lf 88520954929301) (lf 1026927928028200990) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 15570698344) (lf 53332690001951) (lf 53332690001951)) (lf 13872496543863466164280)) (node (node (lf 106113677910169) (lf 1008913531800387648) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172896167502018) (lf 9372081032898448162936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 14167666970339759226976)) (node (node (lf 10920940896786378440740) (lf 8486258964412544385052) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040714439) (lf 1062939681543258148) (lf 16040714439) (lf 16040714439)) (lf 8855486620552901755048) (lf 3424567))) (node (node (node (lf 113260302033030) (lf 3408249) (lf 113260302033030) (lf 113260302033030)) (node (lf 101716973625493) (lf 8855464068462118993960) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869851) (lf 8560172040397571784730) (lf 6241869851) (lf 6241869851)) (lf 958547)) (node (node (lf 981886983818403986) (lf 1116999921246863400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538661785629) (lf 9371954901322555981888) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 1062970465587003452) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9372081034554964132026)) (node (node (lf 11208532131) (lf 963886881576763476) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 12013830180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9076870068535266164902) (lf 3195149)) (node (node (lf 128654538801314) (lf 8264979100320919928860) (lf 128654538801314) (lf 128654538801314)) (node (lf 51132995510293) (lf 1044943974731415622) (lf 51132995510293) (lf 51132995510293)) (lf 2056427) (lf 3547567))) (node (node (node (lf 46732801155093) (lf 878297595049787416) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 9371756731943835041836) (lf 1564839) (lf 1564839)) (node (lf 51133398294557) (lf 127554087092284) (lf 51133398294557) (lf 51133398294557)) (lf 9224480056518695862450)) (node (node (lf 121506572230805) (lf 900827139535339566) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520101) (lf 122059079008326) (lf 59930162520101) (lf 59930162520101)) (lf 2089087)) (node (node (lf 125905424130211) (lf 1080987068958376032) (lf 125905424130211) (lf 125905424130211)) (node (lf 745551) (lf 16577495108) (lf 745551) (lf 745551)) (lf 66527500738633) (lf 3244315)) (node (node (lf 1360147564766552102) (lf 9150548916650155622428) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14295802005) (lf 8559982885914686996500) (lf 14295802005) (lf 14295802005)) (lf 139104396091565) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 97318524526761) (lf 9371720695450234617886) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 8560172037099036901396) (lf 16711868629) (lf 16711868629)) (lf 110621361578709332299202606)) (node (node (lf 10671562903) (lf 1026927927893983260) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 8855301942174068244526) (lf 12953526441) (lf 12953526441)) (node (lf 121510330736797) (lf 120957285662756) (lf 121510330736797) (lf 121510330736797)) (lf 16443547829)) (node (node (lf 105014032031887) (lf 878307492936286266) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 9150621013826612281444) (lf 565315) (lf 565315)) (lf 134705812644005) (lf 8523751489)) (node (node (lf 11342766243) (lf 9371756720948718764056) (lf 11342766243) (lf 11342766243)) (node (lf 7315628109) (lf 87970863497236) (lf 7315628109) (lf 7315628109)) (lf 128108608430249) (lf 3408175))) (node (node (node (lf 891803995751956615) (lf 3244399) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 434227) (lf 8486403086197690269736) (lf 434227) (lf 434227)) (node (lf 16711950489) (lf 882793498230161434) (lf 16711950489) (lf 16711950489)) (lf 7584211049)) (node (node (lf 12416458905) (lf 1144021518340046878) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 9371846811632964010042) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 891820483057057852) (lf 69825364418591) (lf 69825364418591)) (lf 1121531563521933496)) (node (node (lf 123705863938201) (lf 1116999922857476160) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172895966150788) (lf 2023566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61029808136231) (lf 3227907)) (node (node (lf 101716705222821) (lf 7379472334386467536924) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714383) (lf 107761669537852) (lf 16040714383) (lf 16040714383)) (lf 1925227) (lf 3359035))) (node (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 8855473075661373751336) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255135771) (lf 127553684439066) (lf 8255135771) (lf 8255135771)) (lf 2056437)) (node (node (lf 33537051025429) (lf 878304193461829676) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899919622172) (lf 9372026958916594040896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 8707755023276515573828) (lf 15101321437) (lf 15101321437)) (lf 8389500989)) (node (node (lf 1859747) (lf 1080980471888609364) (lf 1859747) (lf 1859747)) (node (lf 57729259987013) (lf 1466544) (lf 57729259987013) (lf 57729259987013)) (lf 66527500755045) (lf 3326221)) (node (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879316) (lf 15570419816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727060930605) (lf 3260741))) (node (node (node (lf 10182981059645553156114) (lf 954870333587488792) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 2023591) (lf 8265105209906579554348) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 990900780410830918) (lf 68725987057693) (lf 68725987057693)) (lf 8121131093)) (node (node (lf 120957017759892) (lf 1026927929101942830) (lf 120957017759892) (lf 120957017759892)) (node (lf 12819325103) (lf 9298239987019668127816) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 8707854103567829532742) (lf 57731139018789) (lf 57731139018789)) (lf 140204578824383)) (node (node (lf 125905692598437) (lf 1035953271707844708) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328519692063703106) (lf 1112519962998456388) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 66528037642281) (lf 3490077)) (node (node (lf 12819243183) (lf 9298167905236374257692) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206549) (lf 990879888884596756) (lf 134705007206549) (lf 134705007206549)) (lf 130307497500845) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 132503030849705) (lf 8486276985408123666472) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255833) (lf 8560181044298291658772) (lf 15101255833) (lf 15101255833)) (lf 140203907735727)) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 9150611976940543574062) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 130852890460196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1040503)) (node (node (lf 8191075032088930599054) (lf 1026927929907249210) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1728707) (lf 9298240002412830916708) (lf 1728707) (lf 1728707)) (lf 130307497435301) (lf 8389599297)) (node (node (lf 11745419427) (lf 9150296715071022415900) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 84671925288986) (lf 15906480325) (lf 15906480325)) (lf 136904835899593) (lf 3375413))) (node (node (node (lf 598057) (lf 3482023) (lf 598057) (lf 598057)) (node (lf 1532083) (lf 8855401018067335692328) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 90170288537626) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 132507192074417)) (node (node (lf 10404368998033204142098) (lf 878307491728326696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860077) (lf 9372026955618059157562) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 1071964470836232252) (lf 140202833862815) (lf 140202833862815)) (lf 17114833147)) (node (node (lf 1008894837821505688) (lf 963880284506996808) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217785703672605851654) (lf 1112510064575086618) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608643271) (lf 3514795)) (node (node (lf 828759099802173604) (lf 9150359765465805717532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698586323) (lf 130851414065212) (lf 14698586323) (lf 14698586323)) (lf 16040960235) (lf 3522875))) (node (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 9150666016837537234984) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 8707854079378573721626) (lf 14832853147) (lf 14832853147)) (lf 2056439)) (node (node (lf 51131384569883) (lf 1008913530458210348) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 8486457146985404858440) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095008) (lf 129755526299716) (lf 123709958095008) (lf 123709958095008)) (lf 139105067180253)) (node (node (lf 55528357437477) (lf 1008923977362178134) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 129754386006124) (lf 13490512069) (lf 13490512069)) (lf 62129454243913) (lf 3277077)) (node (node (lf 7315365933) (lf 9298059818845317169180) (lf 7315365933) (lf 7315365933)) (node (lf 14295916741) (lf 1062970467868835932) (lf 14295916741) (lf 14295916741)) (lf 110016382146554406048989228) (lf 3211591))) (node (node (node (lf 117110136316053) (lf 1116999920173121560) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 9150593961442522431532) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715726917660) (lf 15839002732) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8389566517)) (node (node (lf 10551960982613777399830) (lf 1144021519413788718) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 9372081006510169096264) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 130856648556636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1148555360443678910)) (node (node (lf 125906229502117) (lf 1144039662764933220) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 16577691740) (lf 1925325) (lf 1925325)) (lf 108807456308923179341512744) (lf 3457315)) (node (node (lf 131403519221927) (lf 9298185919634883772444) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641372183) (lf 882802293920530452) (lf 52232641372183) (lf 52232641372183)) (lf 9298240007368015970476) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a0601181869c770e7418d80d309ba0f9c252849d08be117462386e501aa1a3c71d8c068fbb0e4c18c84f306521f543e8884b10b21d443ee804b1d020cfa742c3291d07356c2ef4e8183ae07742998c8b199a39fe0a88e788e971f0c3a54e7d8d1e1b9273dc31b073a0f9c01383309cf3172c0fd81ce9cef1b6c23f4d3784be194c69b87ac831b06ec13c4185831a00440c24211805e08440284e75851e0a640414e73822a09e2738c45b0cdd38c671883a707523412737c299051e0222736c0db18711ed612f87cf0f691db642d876c9cd7083c7234e2d8b9a38b272fc4650232397a61acc6d01ba30d23a7c85b0e9d39a618f838c9ccf0f1c2224e658636009c1994e638daa32ea68fc23f1a3d3986497893b0e2224da405c80b10761f5a72fce410195317606d80e718b939760838e0c9cb71b243804c3198620f3c6744e59841609e2156c23f05f20ab261dc0e701b630ea72bc6630b9215343174e55805e0142729c23f055939462e581ce9c9f173c3374e4d82a2074a725c143027e392614c830c9087210c3294e478b9618aa722c017030d390e0688e41802a013a719c20f0b9638ca71fc20f00a51df640a877c8e8f1d1c3adc85b0eb538f607c80529c77009419b4e3990961d7271bc76b10b21f426f3c4591bcd38d62e485c70cdd38ce0ea801700a938c667a83ab19dd38be23280cc9c5b055c0ea4e2b8df6132a6b2c39d1ac938a6190866e9c4f172c1c64e2582a2060a711c0b702893886269847e9c3f09140b54e1d802e382a1b7c36f1bad386e3e187569c330f9c24e4e17802e014270ac20f00a1384e006804e9c2311642654e0f841e172c6b74e0d80ba1bb2705c5cb03a9382635586a70989381e136866b0a9538161028050865b0d9435a8445065a16aa3b8c83b0ee1380e0a881e89c0305440ea4dff905e2032694cd290bc137f62a08361069d37ee08884c69bf300941ce83f5066137de1d085c5071937d6085810f04f137ce0c985389be30e6c0258d290bbd20be409882e899b009c19a44c9899a0e0c2644def870a0e2c2634d8d8d4e0bec6c647018d4e1c026f6c6c50dc937ae11e807b052609626f4c26704c6049a6f3c4d909411fce3f983769bcb0bd4186474990961d22415c85b1055378e3458de18b4a376a6efc2f506250a9611c80bd0549377611c82a49bb71a9414e86b69bb304e41884dd780b202fa3e9c85b0fa5375605f8dd39a561d326e8c7570f861f6a3d1c8510f45373e037824a8f6f218c3db4dcd81ba2f9a2c8c5911b9706742a647c78f8e0c126e4c2710171371e281866e9b8b02541dd84029b0b1a9414e8d849b871a9c25e870104e210426e0c06b1083210412545a18d4a168435b4dbf8d4a36126dec3dd0cdd367634e82831b3936ee352829d0d0e169435b4db98b4a364a6dbc2ff0c5136863478da09b630a5c17a822906191ffe34e86771a461abc6d887fe9a63097c698878a8f53039c60547418e821ea2125c237049536d635386bf0df91fde42f87f69b6708f4147869304b11eae12f86af0f5636c6431884c8f2320fc3c84daf8bde1ba26cfc2c31b3d36b634786e69b571cfc42a425b847a096a6d4c6bf0dc9369e3c8883f10a5369611e828f04b1368e2f786e49b4317ac3724d9f85161a7411b867902ba367635782490f42213a6cdc3010239048e1f5808a823f047c138812297cb2f9406e8c089b331a4c37347cd8e821f323b2c8510ec9365e03380ac904720fc4114d958d4a1a246c782650d6d364e352868d052a1ada420cd9101591d0e3a188410ca536463d087629b1f138c2a6452d84be14b418247a190be1e826c6c6cb0e01362e3a187ab04bd1e3e428878e903f218c40f4d89815a361e12f8d310ec1361634386b69b07199c13c4d818d7e19ba3e2c7c5060935fe35382ff0e021c0c33381ff04f11d9e35f86e68e7f1cfc3b34d7d847e1a9c365866e84af08f412b4d7b85ce35e635e82a384720a8a6bbc8630ffd35d635f86fe9ae717146b74d7189ba02d407881469adf05440e7475f8ebe01d26b6c14f03511d7e3eb883b0ebd1bb622f80ca84ab08f412a46e98dda195c3744d6b8d221baa296cd310f89149e35481a109ce152a18ac5270cb214b2188c31504c60c42697c377009634bc3f44d69959e2c343948b109acf2b4c594870d1655359607883f50939358e02e80ca9ac31a542914d5f85ea1c026aec40b0699209e2bf87398e72209a6adc82d1ab3212c3ea4d57852e071c6aac26f0619101635184048f3707cc3ccc25f0f3221443d7434f863a0d3a0e4c83f0f35070e0e182650391354e0d284e30a951cf639e87e69aa307ec3144d4f862e0e4c27983289a9b0e4c27985de9a970a3c1874d4988fe351e3a98d459076202a6a1c317072613f41944d418d1e19ba69fc7d90f0f204c3c34d3d88c219ba69dc6db0bc534e614c83129a6f217c4214d3590b21f72699c25f0f3e34c643187aa9a5f21643a64d2d86021afc6904d2b90b21daa694c82f10261d52693c7510f0b212c3c24d2585be08e415882a29a470eec2004d218d4e12fc3804d1f85f61b2c1564d1d876e015268dc6a70c4634660d285509a2f345c592856d14b1345e2aa855b14bd34562aa855915e9344e0ce854a9a2309f411b816305860922687c1bd036a09e2581c6a10d462c0a54ac2df05c22a5229cc4e10a71) (q (ReplayFast.packedGroup 6 0xed46608cc7063211243f9476b83ba322c428876a9d3b053c0104e9b889e030274cc0e300953a5e01283368a4303ac701450d8a1a14843374e95879e0caa738c0231ce13a160f08186800f34ac2278007017d39fe0fa82789cd734ac22780c3000f001c3d74e5f889e397602c80c290c714cc19f46138c2620f43f2436f86de0e944318bb91caf044466383ab074e333466080311c2934561ce802507ea0cda431c36f0e772ee44318ca086df13746508d150e760dbc665839b16ca2d9c5dc810f020e311c31a8ccd1cae08444328df5180e0c2405981469bab114c6ea4e5783ae077473f8c8a816702bc05982789a2b1cec6658ca11a2a2ee4719c2051c570edc0294e23876200c402a4e0380ba02126fec543035137ce2e58e0b1c0607426aec541069d348e01887c286df32840698ccb073603c4603836f1a46012c3a68d2b01da311c02c8bb910ca35726e2c3b10062013a6cec3091c4535760fc8053009a0e141da801703aa331c15084530185348e0eb81dd191632840a88e791a2b18d4666436f86de3282432c0f9022237542298cc690bf0a841db8e32829b05343f5436f81a6332c1cd80f1180e217c025874d1a5603b4623873b06de03e45dc8863874a014c0278205006233341d48cc090bf332c0eb81dd1916328439d8151074a39e466683a9075633046638bb9022200c40fc805490b7197c72b48598cf23672428c1e11d29212e1d98e2a90931a8c6e248478d4237ca422c3ad1ab914e635085388a771a8429d4327862e0c9a195c31706550ca618b8328854f08e415344018d461002421c6a31a451abe34e86ae88071a8c201434186320d0219fc319067d20fe2ab8d14849308dc124424d846e093219ec319067920ce0758e5c902b0edc73547cf876a397a3e1c3af1bf91efe3e787be8f271f3c3c947698f9e1da23bfc8510efd1e263e187888eeb1f0c3ba47b390b61eca005c85b00151e0e42d87829007205440147fb902a1fea3bbc8150eed053641f814c903720fc40d481990be210a409c85f10311ee642f87b88f2b218c3ca477990c61de23f8c81310c91f0640987c08e6f212c39b47e190961f823d7c8590f5d1cce42c87328fdf216441946539092194a3f6c8470ca51fae422865286ef1fbc1bb47e98fda0dda3d9c7eb06ed1ec63f883768f5f1fa41bb425f8f66097a3d6c7b104bd1dfe3d7825e8e6b1eb412f414d8efe0532005c73500151cde39b800a8e671ccc0054e07862e0d7427983931d09372e3548dca8b231aa42c84d758d4e35d22d0c29d0b41133618d84cc9b2b161c6ca4d8f8d52363a6afc6a71abd354e3548d529a9f0d746a74353863a0d4a1a5c31d06951bf635386fc8e0b1a9c38246ff8d4e1bfa1e2c31f07891ade35286b686630c6c19847038d4e1c0a032c24300c9096611e82588a9b1aa42a64d198d5234622a8c6a90aa1152635485489a231a0c6884d138d52344a2a5c6a90a95153e354854e86a30c741a8434d863a0d32274c32109d10cbe18d832e866f0c6c19b433586360cd2199c31b06651046355841084230edc10846618cc2381a6fcc31b1bf135ce0f28d7296071a745814e9583f2041c02983851add1cee39d8cc11d233284747cbb91d1b00c41d8883b83f2014241cc839102320ec4084dd581aa01646ea804a9d0f07846b74e7184f202cc12780829c3306e40c3475789ba1d5a41bc3af07191d7622e8e708eaf0e7470c473b99422ee46658b6716ca1cec3ab80d30eba301c3eec4dd1ae202d41f58309027e37d401781fd00a21f561bc838309391d760698b6716ca035462384dd02851d5e0158cb906b23a443ee8cc907360c645b38b650eae1d7442587d50fc20ca4193833f09fa0f1c2978c8b0372008c26e8d71016a0c2409f80851bea00540fe8d6c8ebb0e6c3a8883700963a1c0ee876b19151d5e74883191d1a13ac27e8c8b0fba33240dc8c071d220e6c18c8b6716ca13740a18c470ed6016402587570ea21f0c42587db0fce1d74193833d078e0fec7474143820e1bb40a1801500c20c1c184804d1d2707f413c4e8d87360ca474687d91d0e20f6409883c9d231f74664839b06322d9407680f1188e301c02c8e8d09d613f464581b90ed6012c3ab87510f86212c3ed87e70eba0c9c19e83c707f61374747ce8f03c20612747c24500e602a421f86b10d6a09623b5c1d70ed53a361cd83291c761f54645884b03ba1d440254e8b8a0a14543374e89873a0c6c1f383369c7707843b5c1f902a207346b783850b9e0ab4029473b99961cec1ad8cc91c761daa39dce3b0e753a1e08386ed002a013c02683b7076a07ac6668cc70b72185637886148e77332c3b5873a9bf70ed422c84d91bf538f61db82050c511dae1ce831b06ca0f9c73d832f0662322c275800d03ba1daa39dcccb19921cec71e839d063613741f3849d094a0cdc22e8e7c8e77332c66480f11c7a03b4623839d09ba0f9c39d4e3d801a009c64581dd09ea1dae6f885b9199a1cf61db8e048e77301c02c831b19960e6c19b84eb0e76322c0ee804b1be21d341ba85b910b233343b583b7040a38f405f473b80562d9c5b2852103c21cec0db81b11bea1cf40a280b104f208040298231076e190a39ecdf5060e087413c802d00991cee39d822b046a0814321473b86320c2409a8da50d6e060c21f814907f6002c19e873d0e75) (ReplayFast.packedGroup 6 0x1d7433785c30719001e0038e8d1981001e3a48cc516ce2d9400386411df6333418c83a90fce32e41ac8c068fcf2d9c5b280070c823bec66683a906320e7c2888efc8e933a340038cc1063200ac78287e70e9232e23f3c00707423a02034cbb9104e1f9c0348ca093b3083c0ea40699d1a33146648069000e2d945b38cc100560d6c6658ccd0b7e0edc71982050c7a084477b8ebb020e37d43148cb9188e0c246c780dd046227640f384f719153aee18d839f0719332e18c806919960e641d48533067e1f7c3b68ef90f651f9e4138bb90fce3282663c64b0bf91f9e0348b6516ce1f9c26e8f008fcf332475d8007198200ac3f38cb9072a3b846458ecb0fa234d47028ccd0b7e0edc71982050c7a04443148cc70a5e0e9c19f4e0587523b223f3ccc119923aec0038e65191606b43f38e05199939961cf8e649d77001c1d0806916ca2d9c1ae8cb909ba1d5c1f384a508ba116c19786e11d753c1e00d81869ccb147c7324f0587420d6465c8e818a220f9c197408d9d020962043c08d001e021a781c45d08be394a748c5c503c6073a413ce91104d3c0601883b11b8a01440fe8df5061202dc0a34eff874214742858efe9deb119c3374827800e2d945b38bb91dea32e41b388270c76328477dce33040a0844087810b1bea343c18482329cd30e842fc8e178dc21b7c3ae8e690cdd209e660831906aa33341d48827198a3284603c3951df61d343e88329064e13ac1e78c071dfa0de41be837f1c2e012c06e8c471de3041c1b74e1783ae07e470b81ce90cb079c0dc8023030e006c0424827998200ac18c835519421d265b38b65000e01a426e8f0107420e5432087dd0286301c623805901aa209c6458ef110ca012c09f874d0ea202a439987491ab2010c0ad83289e030e8428785031dff1d74250849d0dbe36f277ac3651de93bf61cc80070c823bc477d874d1d32012c60380dd188e041c751836e9df701a466583991a563be43d74ef59dea322c003839f063633041aa8cc9035a1f9c66685bf076e0e347028ca11def0edc2df8e330c7a08141088111020e18a4315854d0d9219a42354e05800e16fc18d839f076e0e340348b6516ce0f9c26e84a50dc21d742848e89001a38123f3c02b063201a41d48533067e1f7c3f3876d0e96010c65080a91dee33146658ef907321eca77cc0691996001c2db81e303f207440e782a1002e013407c8107188e03740604ef780d22d945b3875709ba1f74223845f027e301c62380f91baf03546eb482783ce209a77ac0071dba3282779c5c503c63ac2778c1d70b8a17f2776c3911dd93bbe1d880509c2b0edc70a4eed879e0c9a775c2910d320962034c00700d2078c6504edf81f20c0c0a24e059c0a3282747c43f0b2610f23b9c0270a3e0cda034c069000e2ee476f8ca080d301a465c8ca1199a1dcc7478cc08e0b0bec36587048ee7001c2e2877301a60e5402587511ab21d3469a8b6516ce00ac1ac83a906520cfc2758533199219042fe83791dd62ee26e3c50f1b8d3b8e271854a8fd713fc40d87ea9db70de41c285fc80d332847478ca1000e3b6c64585c500d205240e781f9177101a60038eb1199233041cf877301a601a460380f1004a33141cc804b0eaa1e1c77187809dd7190477481bd036a37d40278053005a080413c4ee9846a08bc183812b061207f4773c04f005a09e2771c4eb0a22059c0d68cc88f030fbc19b406986b606b401583190ee6001c3c0816702ca13ac2fe863d199a0ea4299833f0fbe1f9c005874b00d2010a3c0c77301a61e043c287330ea201640258c47073203b46624ed58c8214a23b9cee30ee62ee40eb8007194217140fc81d1039e005c0ab804d00a204ac08382ad06f208c432b86c50c823b52771cee319413b961da84ca9dc72ee4770cedd000d3b7e719863d040a04ac1184edd83f235ca3f9c4530fe61dd405f4827874219040dc85130c0608d40c286e11b491dce5dc81d701a6001c1cf8ca10b8a07e475881d1039e33241508017009a014407c812b0222041c15683b7076208c41158cc7188e1b146668cc10c6206ac22986010a660304275835b104e1dca76dc027073e147c19b85c502a23af40c5818705223ae276cc5c30b823b5e1ef83ed0cdd3b5629486009da707dc13c4ed1867a3b3c1934ec989ee0d5c7644ecf9a6a1f42766c40f014d3b2e27b835d06513b2619485330fa234d419f4ec78c82144c2fe4ec58d8a0c1c72980ed0dcd3b0e0a481d29d830bdc7294ebf82ae19ba75ec39f0a36180434883369d7714243374eb98102096275bc6910dcd3ad610e81ce9d6711641d68df68e8b34d43a24eb1873e190428885fc9d5f016406c80be81431b34156409d813a02840104ead8a820d2a755c3b71c7d3aa60b5807709d60f1c19b4ea788160d2a752c1490542074a74fc1cf03a2052415087370ede030a72bc14905420752665c44f0892311c3e78cc68ed70d64193473b86c60d3a1b7c0eb1ac5001e5dc8007074a395c39d800799962ee43b5836f198a0e6c74f80f90222041c6638c47089203740038df38e9a012a3b5c76b1941001e1b78cc501ba332c1cd8d2b000e03042dc82a1199a083c70583b71be6005c7024e9f99960dbc6628bb919420e6c7198ccd0ed63a7c74c8c070096034c06e8c471ac63a8e1c18ea183f2014a74fc5b91c3607e402680530062))) (q (q (ReplayFast.packedGroup 6 0x3c3280ec35b10c5216e42d8e52a03704bc7dc462d875a0ecc2a446278c5a0e14313501980ba032274ec31d006a3a72292c529073e149280bc40d098d3dc60fd8f70a02b1a0c1254c35987630d2809c4af1f99404634c807f1e15403e1f5825890bb35dc42e500d8862020a805c093015940263db879ea00f06440d750058cfe092a801c28f20031a4c12b40f380f603ca7ffc6bd1bb93ff617f870282d3349c0b44ffb89b205027b0c63d1ec13fe6179830e80ef016403b4ff7852a09627fac2950d1a095a7f9c699010236927f8c39b00953fbe14d8de49073069410a44b98c2e20e425c4f97863a3e5a12ac29304a93a9e1d68ea69fdb0e240104feb83b2012a7f4c68d1bd50b2616483049c8b00347224fe787523f62309c3a90c263f62271c4e30a911d1e021874700e51d163a2804280c3018408280ca9fcb0a4412a4fe38a3a142c33745818d5a364c2c0857d035613ac0c24fe1825a37127a4c37d1e913f7e36d85b91a513f7611c82e90f6939360f28e4c8fd716e42de87ea9fb70e541934fb786ca0f9c7db4fd980560cfa7ebc5090a361d7424d4fd582a207327e9c5130bf53f466998f689f273e4c0254fcf82223712327c31d06be21121edc4591bed0f561ed864f07a93d8e1408f629f9b02544214e8580663a127e5c11901a13f2642b86ae9f8f11641d684c4867b0ea419e4fc5803600440444fc3802e07327e0c1af1b4f369c3574fbf8ade1aba7dec3bb07ad20de18e88369a6f138469b4fbb80620ec41a64ead875e3ab27dcc299061d3b260068ec89b930a646e4830e9f6f0e741974be1891a35aa5d7c4bf175b0c043814ba997c22ea45d684f3175d2f867db84f709fa2f827dbcbc709ea2f127dac69d051a02443bf4fa38a1a28ee0138336946f3e8c51d855d146d3d860f38f60824708f412181229ba701640618dd300953ece04a87fe9f63025c09345e5832a1e6a2eec5dd06da1792106c0f107ea009404542098412083413c4faf841e07ec5d945038a061d727d6c6ab0d4a10fa04fc09f00413eae12081570eb90be617e82f91c153ea63a086529f370d741ad8cd0946b3e6c51a4fa78ba627027d2c56514053e8e2bb856115e529662af85750af229627d0c38b07063e7e35486a70c493e76019834e9e5b008c0438085047a3cb27cdcf9b1f3a15e42b58a509f3b3e6c52f857316393e6e2ba857b0ade293a51aca351f362bb42b88af49f3715b42bb8aee946b28e451d856914693e66208834508893e5e01888449f2b037422780be9f27351c23e44a58fa63bb224fc49f06fa12927c8c2a905561bfa7c7cd45090512ee37884ba9a530e6c694804a9f1b03b43764f8b88ca04242634f89844a3e1e10f81ce9d5f113c7574f858b8a074a407c80b09011dd63ba880e9f0707e40264f81864e202c23e4f7f80560cf2301c183030e16646c945fb8bf60dfc3014f7d834a152a7bdc6bf097a357a7bcc6c10d860e32770c02506be3b827bbc5570a713dd6109810f00a53dce18d839d07193dc62e58e869edf19e43574f6d85de394a7b5c139061d3bbe0188eee9ed319f414382c71b9d3d9e17f861f1ae93d9630d87029ec701bc05640c5818a0ab27b0c5bf0bfd3d7e35f87009c4311247104f5d88b23d6e1d9838c9c33009c0a885191c313d663ae86df09353ce60138f388fc30c643f04f578afe1ce43f24e3b90a238ea7aac6c503a53d4e0f081510716117c22e8d6f03a607dc7294f5183ae012a7a7c6d10935384e1da81111c253d366f784c506021bfa3c6c7910f4913fe0d7878d09fd3d2e08881449df718fc77d47dd81e21f720a1c0ed02853d261c585fc9e8f03b422f849c8f1b204c3c64f45871612727a1c45f019d3d0605b80b104f111ee06e844f08f90dde1bb8d4508f5358e07581091ac5219628988649e7f1a942d64c478c0617f43608c469e7b06e40f382349e770ed4088804e8f131e2441847e190c616e43f04f398a3e3a2279bc51f03ce0cdc76c85fc9e6b113c3d94f3389b6131a3f9c0590fe53cc60888e329dcb04447724f2f88ca04924ecc5cb13b13cb602d82789e571b147294f2987de0d941984d3f9a7e059a793c46308c23c6a3d8c82f0f611fa6231838c865713f419547e18fc21fa2792c40f06993c8e1c983269d430ed408c8ea09e430d8c6654f1f863a0d8c4224f1d8d960bec37f4f1b8a12146c3374f1987ce0d7c1984f178a32062278ac4d709353c4e1d085fc9e2309140b24f0f9c36012a786c3ab0f5d3a4e0278e9300a13c2e1498258994332840254f0982a207940c34e59840e3962749c2fd1d2531ae077805d019d001e0038c6a9e0b0cc419985051dad3bf60fc81d49df309e435a85b48f7f1efc3294e73805a00bc13c48638752218a22bc1171ce5115622a845707ae3bde3fd87ec8ff3206c3fc4401877610041eb87f710013b861cf83ef06613b2600b818899930c746644e0381de380a742c03504f13a062e281e30c8217f270fc407078935760a88e8487ef0e8437083f7094533360ab84e899970ebc6ae4cc98b7e20da663c1f5039d331604186990109330636282ac99730fac0434ca19ba20ca2645c5c3188f17043374c078742331a5b3c083010a1a6412b4b658bfe0e3436884470901209e34b825a80d3060c0c3851d04b1001e4138bb900d2001c65047e7878e0c9470f80868e93) (ReplayFast.packedGroup 6 0x36c6944eed9dea0342727c0e71f7d38fe20583ad098d38b670d84b3009537ee28b8693030936f60598f2c9a9b0ebc2a090268ddb126c29ac3e91b7912d60ea8e2d1c9d12ae06a90c91be512a663f84fd18c5015e658839318ce015c6588395062e12d46008535095212ac0254535995e13cc1ca84a9212a328225acc6700ae0ec46588395062e14d4255804b1d321bb2255d02d195a3c8465983ab196216e4018873b0a5e1d543a6883d1e1a43243d78cab1882111c26e810701da388c06681eb0c3212ac25a81cb142914d61d88caf212a13cc1ca83290fb6436478744718b7218cc6a640579962015c1c9c1df000d015e6338cb1072a015c64384fd0a6a30040d98d430fb6386c02580d31bf632cc1c985b91ab61b44238823b195537ee70a8015001a43046fd453583660e546a184f98fb6115670d829f810e012a02bcc6719522d545ac8cb1072a0c5c0d98057196616e41d4829f180212a4025874d0ea234d43d78d591fb2111c1948fdb0a6a3bc427c8c41089e1152254c4a91bf732ac259c0e7000d12a6419800701b6310214fc395062e41cc65584dd010e012c3a68d350f5e3dfc1fd829f1bf632b214fd0d5188212a4259810701da2672043c0e1000d015e6338cb11952015c65781b316b62d5c1db8f7504223b9c7a082670d6a06ec0438c01049e0a7c70a80151ce204ac71f408784220edc5ab8b5b1eea3b9c35a8f41072a41cc86c8cab009613743a687511a6a35641948fdb09d60f1c222843f07f63dfc1d38cad1dda416202bcb5b16ae0e541ab904b0fa21f6c6958d351c36012c069906319660edc7ba82111dce3d0413390d91802008c12790c71ce2021c07c810700ae0fac6208f951955436683986ed81aa32ac3768c40a0970e54279904aa11703b4845423b89ba0fac24f414d847605320a0c0b509ba03c424f81412006021a5fbc0ed08be2fda860c0b507d6430286bc4531ba543561d390688b7b16f468441538642054c01050d3847a0222868c4fd09e6326a2dec35719e911462de84510f5d433e0d2854ea19b1a3c29547eb8b761faa865c28f04f11dbe35a844280eb1dbc71c803d00e943261d5906887270e4c18b8c87196632a46a190af0fa13bb610984db02220edc6fd8459081a1084265818d0c47187c31185ac9bff37fc2ee485f81f2217a23eceed101611f2863c04f002a020c147813c88fb113c1e780d908f9431635586a70991430e1079058a18303c4042433f867200ac7bf833f07f614bc21e843f06ce168c7af86268e770ec439d50bf8b360d9a85ec1071f1942ee80882590d26127a85cc2f1061942de80080869ab70e4c1948d5b0bc542d60418bf4a16716e478650b18542030a857c5b907521eba3d9c5b907521eca856c2f50e050f861f090ac9f1f3e3c3eb50ad80be387a855c15309d1030607c80c0a15300c4853c40b06a53bde1dd8ef71f7942962dc85e0a1470e1402850a190322084423509f876e1a9c354820f0b9618ba69fc4fd1a7d4276179830aa13705d47f2509985ce377202dc02100b6396284bc5b91d0531b61d88c6c9c870ed408c8e42a12b0d74657509385423a6a848c35919e506ce1ac8ca8831b06cc0c6508f88be128a846c82f0bc5422e22f80cca113083c777508786ba0d646784c6b88be31aa842c0e117e9420e100805305e608c2840c1851b6608d2783c00f1e0d41fe0738c78a0ab03dc82a80f4a0fb351c025507b9a3a0054068507986fa0e2c2ff4e93805e3a4a636c6a90d5600c41a94bf7820e03325f8cbf701ce038c5f84bf798da03845fb4dd18096374419350778402043c0264e379dda38dc7575075861206f411a50739dda374474c50718b8a078c2fe4c83893e021c370825697f3320c0718bf8a0df1aa41a9474987421d22836c3a10bf20e2c24d504186f24102835c3a91efd41a622987aea0cf0d7468050658c823f4a831c02b207d41862e281f903a1417e121823f019d39063c587958f2a07ca376c0ed020e3904376505d82a23b0277ac4691de93b060e98ec1039d416e1be838b0c0141661da811100a5415e009801f0305415602e80d0a0a70de41c28600a0a31a5c12b504f8cae198c2944ee79bea3b9a79fc6a91e7d41361178231052e071230ac3ab0c29412e1ab8328a09314cc823c6370de22c9a7efc68f0a513efe0ef8fde9e0b0d947824dd381aa374a52cc6751f7d28de52c8a369e7b190479e4f6b851e3daa763c1e71d8d216611b8858a0370bcc80d4e1983c23862794c0251e510cae1c9832a9edf0a0c7b74f75876e3dd270fc4611c3d3a661cc8e989cbf036472f48478ab6211a741c3931d060ca2822c3b502360bfc02a4e4d8b8a3932666c5cd1999410e3498dea8b431a242d05041870a17fa046c08d030940fe1ab88629d670c74759503d88be03b4250503b85e2085225dc4d3097540e634b8522908b0c744224db79b6e189281bc4d9093940d628c84cc9c1b03bc706503388ba3c6a78ac4591e2940c61d6838ca05f01e40104485890a0e32789c5c51e253c860188f20a05b00c478f4e29863e38a2815c5cb03a140a6018864ea04f172c31f8d50a04b0c6422483a70f5d1f861ad87e08f0300943c04d6388ca358a811c5111f6d1d5e22f80ed0ead40862e281ce8ee70e7c3b94f19873a3c62050c0c7014134fe69f8328a03f102c21e4f0d8892)) (q (ReplayFast.packedGroup 6 0x333a77ccf2f019d3a0629787ce99870f741e24865836e06c413c403980722f5a27cc1e71df100e66a188651e460e545cd803909d613e4194403999860e84740400182ca000401c80729e47350c43281d71df22eac787c1d9000d3be632081b90a2642048324c2d81c2333a606cc0d01ce30b277acf551d81353e34386e690cb21945eb4c8388b203c481b4865974a353c6a18c83072a2f4c00380e700961d446ac8327000e219476d8bd490cb0f1c1ca8d631746037402587511ab20ca427581e3016a136c5998b370c8241d469f8f490bf6219477a83070256405c687827903ea08ba77ac145046a044c0868d0e90cb219485b4edb872a3a0e073907d1c59391e3b480ac9c5b1b647104e0789b6407a641cba507d603c405a84dd1ae221941848c829ab70e2c2514d4f9a9e2f5a6a8c1d91935353e00381d91a862eac01181b90a2635726a1c02917b134fe3208eda99872e6c8398bd297c707840fb822e977f09e41018233177b0bd4315420383fe080a542c24321a51f7611e824103051f3e2e58d508407080c13c474b9a1e08ba19fcf3f067d13ce6878ef8867f06240dec23d2195010e0fd8e0a8053050c1ca81bd09e6353c3ec87db0f0e386c3a58ba50f9e0cfc0258c810e7a0054006802900863dc4631404381a606b40b58043048a01ac05490b48f9f353c3e88d35028607746318f711d1a32048318c74837b06f40a18c7c895307ec72342119a6a1d320dec7cf028617441ca8b45168608440d581b9036a06f463184a903ba34fc0a481f9204e32041db863f150908461088f7102861f3c1c98211190216e40fc87dd09d63a0c31881e1045d1f7610887dd0f9d2e4e21a849e84231f3c0a1839316862d141ca8c631a861f6c70d804b01a62e4c6408205076e18fc39e82110466014c00a800d005a0bcc13c8299051e001c04190849727050c1c985d10952409a542c05308ae11ba3f7c3b500a51f760f081f91d0e391485147cf82862e922c1c10701a111be1028e0b102a1b2c156437781ce036c629433f8b7213cc3198e8280bb03ac02e414386ee050c19f8e8d210d0dde0a1839306ee0cfc10283b71dde416471981071ee20e5418b90d106521f643e8882f1a6a11bc318863919e2340462b83a71fb241a429785b70c5111be86890dc86ef0e4c0a1833f06ee11bc68486391c0e16dc5df446f82860e4c19f85b90c6a409c2798e8d19e20ea4237800719f6436c77a8c251066315a1bbc5d10c860e54191831521a20ca481387d91a12327c41787390c7206b42c18a850446293a100c6d7212d050e19f87cf02860d647468cf516f62de477d4143972618d42dc87cf067e0e5418b839304021f741bb8cc309fa177c41487ef219218540f58eef06b22dec5bc8c51028633b23eec3591d1a33ba100d02d04020d645bc4201a0b2080426d8111218a3cec01783b50fb91f3e19f8e3b0f9d2eee0c98bb985163f020a1c4dd02852e4e71d833e8fbb3d0477383091e951f3e1ca87dd07261f3c6a18e2d0fb51f3e19f87dd07261f3c5dd8c9e8fbb0cfc5f18bb90fba0edc31f8bbd0b6e2e4c27e8f2d1ab52e4e3ee8bbb067d1f765f18bb9067e0e5464f8d430fb6386c0258cff17222e4c26e87dd028630a406a8c5a97730cfc0ee8bb9193d2f8e19f8395062e16e45f18393204e13f464c8cc3992e2d3c5a884dd0fba050c5fe84ab187d2f8e19f882d83f24162237c6d5072a0c5c2dc8635212e34a4414882d0f5e35642378f228f9f1b541ca83170b72409c31a909709fa34a441480d301ba3c3464c87cf187d2efe0fc8e86977b081482c8f751f3e18ac77d86670e012eee5a88b4f1df52ee60eb873d002e39e25d4c1091c7d2e761ac8cc28f8f1e843e3437787560dda3f3c6d5212d1e166c98188867f1e1419f835d17ad1e1619f878506b22f2a3c2cd4d17b616e43c283930c6a001c3f38ef51c9e008c86c47e78b723c3c5cd478587260cfc1ca8bab09fa1e145ed85b90c6a177a3c2c4fd072a20b441887851ab2386c195804b007e034c0b58071173602d43f345e19e82051a1bbc6d50b720e5418b84d308923c341bb8829064a176a238c53f19990cfe1ca8ba917720cfc27983290fb220bc2388f71177d0cfe5dc85e117520cfc7b88b9d17c60dc45de45e1977617845d44bbfa1be2efa2edc5b90c6a176a5ddc1df17520cfc1ca8bbd09e60ca43ec882f1ee22efc2ee86d10daa2eec568c0f1047517762dc86330bb5160e31c85dd0b062b4286fc6390dae17723d4c7a918551cce02c8732a12b1a9c31345838e3e160a5d4c3950ba20c8c19f8ba906521f64417909521ba18e45eb50dd9e5a1772738c0b501e20fac85b823a80bb017473850a583c2074a787c63521b50dc631a85b921b50cfe78790951e1e2eac27e902717b607ec6a68bcb000e0e545d58d430fb6386c02580d30fa234d427e902717b60c8c36b90a501b6039c6ad80b517462f4c1b88d6318d6137411d8d7107d60bbc19f4f0f9e1e2ee60ef8bb8a1b71b5c0708d289e1f17847ca8b9b000e038436b8f0f1a51178605a8f950bc23c3e31a8f0ea1b32e8c5e9805d218142961ca87db1c36012c0708b9aa12f18d4852509583ba2eaa825c4fd204f18d484b4fbf81c2012a7cac5b91e1f3dc45ed45e1872a3c3c3ec882f0bc23cb636b80069e1f008c79183c70a42001c5d18ef58dae) (ReplayFast.packedGroup 6 0x440e2b88565162929362bb855d0ad22932880c5731e93058464d4f279e4e3d2285dc025217543c6179830c9753136c2328ba88ebf016406a875f1fb543be1f48f14a0bb171482e508386fa1fa618d87e91e0934761bf90828427084c68e500f8522400253cc295201d29de11e829104f1285e0ba8ff4942b1c5c58944b5855612d2509ca1314ee285425b8a80942729e450984ad142d29e625784b114f1359e84e8d67218e2b5a86ac39d21dd427637790f0a10b009c84245db872e176a541c31b15051a1618c90d488fb0e4423e414187d60502308c12b21390936342824c84a3116c30841bb8376094227cc46709f142960a890a48e7700c439d506583ce419274ac3911d2912e61d584b88b03154c2c04f37873e3cda6b2c6c70719148622f802507ea38346b281310a4143fe01280b507de1482857c319215d202e194880b08fd420e2e48f048e971cf401682050c7e420c3a540a1876e02823e1c7c3001a42ea87ec3850bf1028670a85cb041e005c00c838d00a6028470550fb82a23bd26a4c0e31a923a6287cc0e71fd543de30f82ff0dfd43d68638d6721e7431c87950f1a1ea359c86390f0a1eb1c3c38b870915b143ce3918b2ea18f1ca438990c6a1e31c3c3838ad4a18f1c7c5964ee7843a0a5c85c40b3809e014c00681a30166431c773462188be03bc24e44e58c420694272423b9ae203c465c9003047540c6232831d206143be1fa8c829f1b04247c650ed8232132a875c2a11cbd139e0d084e70a99016e0a8805a9f9302447ee8fc8a1d3092c07487770f4d439e09d8fb906220bc4117424d850201bc12650a18d4213848504b3b81ba2cea4f9ca0b140e1c444f950e5a1ca439c56587171621439e38a872d15b5439639487270e1e2b3a04cc0970132013a7aec31b073a3d7217ec05105fa013a871c2f505de1b3a870c241047e07840e64f17804e06e478b50df80620ec41a74cb981e202d465c50d9847e090c08380eb0191421611e90d9210943763038fe6a1b3079c0dc8513030930e60768c38a19716fc1d08f5ca10b09b413090852196079c0e350bb873e42ea869c1d72145432e120823d0a3e062285dc51106c20cca001c46502120342000c003000142de013818a93b3090411f89d8a16b0e7c28885f8a147090411f8f84a13317d4295509784da09ac120823f039a074c2e582148087090411f8042a10b090411e851f03154206120823f03c63e1278bc241047a3c5a831c205076e16fc31e86289c8711947214c3988be417a3f7c399072a33622bec3a1188e1b842fd451783f2388a100c39b03be0802287c0271e311396272854a89f31024308425184a2145c0c2416982d2143c0038c7d203a1f7c3c1832309f215f463f839f0f0213ac28f8c63035a076483181668afb31f443186331c9e318c2be8c788a1f05a427c81f91de6386463f8c63000e07741cd85b9063234fc63c907f00961d348579025089e31ec3f78c3882d331c41ac802918fe3b745a2816918c5140e2878502a0c300941f7836506693b3e36286e69b07360c3f24e898a3e0e7c3c04d3f86ca37e2661c3e7093520ae767901c8fdf04643f7461180c6330a2eec293217513e627c8d3f06721774843802920c1177627c8d3f210215f61d48c7118fa14cc1ad901d0fbe1f94415883d0e723ce463f85b9073618cc3088e8909d61774383857c9d13009c744508189f2420463e8c790c66393c00350819a7e418676e8c7e9e9b0e1426b84071e9913e68308d3f06b200a427c8c7ea0d31edc84c50619a7e38646384f4f8eba3d3a81bc5191f6d34fe6318d3f06462d140b44d3f9a7e318a819cfab1db23ac275ec45b206534fe6388f0f17ea3af463c8e990e9a34d480e8c7d1a7e40da80ec02b203934fe5fa8c791d321d543e0874d0732038c18c85b9215e3c342278c7b1a7e30e275ec60520c231f429988631d7a31fa831c149150d3af65fa8007048e3af2830c3e717ea3eac63f8371000d40de7798c7ea03f171475d4fab873e0d94288832e9d7b2a1c0f185c50022149c5368ebd04b534fe08c800701ee1b6c1238e2f05420b620b4cc71203e05a463f802b072a38141ac800720fe3fac3a88d59065213ac63e81f9150e078c00b8d3f00a105a60b48c71203e3eaa7abc35909ee14cc0d68f5720c53eae0158c7f16860e547028fab18f915fe31b857e9f5719041d08359150e078c2e290710036055c2ff84eb0a1e1b7c1948fab0cde1f441f283c51a6a0fec835416998e205a41ac800717ea31e40ec907282d331c480f8c7f074200ac0038bf5072a381463e864103b22a1c838814909d605a280fd01f18e1409e0ed80068fc300ac1d487e08fcf0e5c3f345db8daa176a80fc3590051218e299863306b606b427a8f571fcd1d161ad802b035a1d144314fdf851606ba7e0c69304b51e263c485de87b70ed41ed4f7583c641827aac0db1fd53d2e1cc8cfa9e7f12b43084f2f848e2aa2791c8d502c22382667c4f5199d37c60ef81dd191105a6070824702d2012a624cd0706ae33ca543c1f91d212a0e190837b071217fc7ef85fc943b2a0c50e8565150d30b606a8c48981b30340718c2c97db13745864be597ca036c0738bec9b0720f43084ccf83ba16e43198df098bf197c6c1405f87ca017c0424a39946e2bd457885651471312e62580db01ce317a625cc4b01ba)))) (q (q (q (ReplayFast.packedGroup 6 0x195412980b9060e06f40d18a2894870a4c51ec16d0bba28e609d80b893d70a4c12c80b513d528de0d88e9d045e277c0bf83348b6706e42da85b302fe288a51ac2f1145307847ea4a23944608ba513cc3d01b631ba510c0070db21b5c6724a1d941228343878a10940b27cc50287210e1227e2502ca0d0e4e27da4f5c29313d63ee45f1825693d73ee417882090526095c1118fd493cb0c944f389e50e1e27aa4efd08719b9054e2a98d9302a5272e61a80cf13fe26de1c18e92935f277c4e582bf136d269650e8a39146e158c2bd8a56832f065c4d289af0aba26c24d2c5771f49065e4d98a070ac2281208ec2f30239054e0cb8209134a054c1138fd494070c6c2a7c5eb0a450d1e1a68d8e868b1a9c17a81bc840704bc728416d826a02e20a9c34502da080c0cb89a5045e05fc526817102fa28d40a981a70a9e066c6d98435140615dc1a34a03960e1c7458f454f919215dc4bc43478e4e290a0a9c6a9032e154c0de82f3060e0d1c6e4807902a6066c18e854c868f0d1c01b8e2b0a9d2696101816d043208845118a4d0d2e37ac4d285770aca2a240228a02934b26942ae89af008a287a4d2c9b1008a2882101c16d134a08845118a4d0d2e37ac1014a2385e21aa40d281bc84072694110821902da154c149823d0406289c5458a230ac22a32513ca5d144e15845754a27808a281a101c6a90406354a50eca39146e2c942b38a5e934b065c10489a1134a3f5208ec9ff023926b61798307203230d24d2c16d068a065c2a98293047a05c40bf822712f627f451a8a4d0d5226945a0819b068e15342a780370b8e0edc5df49a5868a082455c8db316420b0400349a1852604d44d0483f8caa02d412c4345868a05b61118209043a065c0b681cc8ad720fc2b58af30ad22bc22b6c4eb149e15b21a2c34509d6065c14980b900fa35723dcc0e117c90d161048197068a0dfc8524345826a065c0978307027613ac1049011052628ec1a282270442391478380c9016a09646d985dd0caa195c32c81bd1ada26b43dc84230aa60d9c2a386ff143a15c400382d585aa26944da82bf13450b562648c5d14260b5415e8a28943b28745488a0d15820af40034a1d943a28964df89d3057e001a50ec00705aa29c24d6c5730ade297451147b9831e26b43dc85470dfe28745738afb0e162bf23dcc5530a92181430d8a1d15f62a7455a8afd14ea1aec16a87b8943b15c4519871d147926b64d3857113b90d1609a812f060e13ac0cb82090526293435481bd034a053c0d3822f02fa0d141c083831682008406682590cb601921a2c19709d6293418386a9037a069411781e702fa04bc8178a3506aa404451d81350276154c14980b5135a09642ee865b0cae196437f85491d3a0d140328f8b000e28744cd89f30c6e341250ecd4313db039c0708c12935b151c1b341978526095c32c865504aa01ec8018ff520a2154c1048197037a0bd417889ed03ae28744d6902b0a9526b652d89ad162e2c643838b1a935b29442b28a27135a28945298a550d7a0af40ca860f0f71294655c8b2314a227f454f8b210d7a0af430781930f71296e52d855b0aae297602289b294b72bac2b88a5b0e0e2972575c0451409287614985530389157e50e855f162a15d458b455f8ac6157c58e4a1d95de2bac2ae8aec8ad715ac2b78b2493db0a4c2a981c504aa01ec17a829304ae19648018ff520a2154c4f6854d0a960ebc2548227205527b65268227143a27b400341978526095403c807d1fea41441049119032e2d04526822704423f0c12a829320a23fd4104911902aa066a4f6ca710aae15c44f64a71952226fc1608a7093ff3be406449d1987626f64ff89d1057e26f25a0c1a11681446600f8389223208740ea5119803e006488c81a90442293288cc1a5222f0e2468bc01f03a9293e2b88569119915b646789890ada25ea526ca4d1a2e2c745278b16968f0a4c11e831d1d0a066a23bc47908ee25425a0c1a703350826177820904aa27c605a8fb893db26bc50f82d514b5268603d80b884130bbc1048fb8933b2d1c0738b40841302d4104499b933626744f684b713f1267625884af13e1266e4ce899b095a2682817c02f03fa01325eec6c51ed9082614982590caa0bbc10481e1039605d40de812f205e069c5ee502f9ada00bc5d94209826a0bbc14982590cae19540de8f6d0d2e04bc8178209002a3c1c0cc8bdd809a2eca104c12f026a0a4c12c869705de19540de86571eda40bc32d8db302761774808823d01960e0c1be838b08ca18046b78209034a39640d1911717ba001c0ef8cb097bb284c0038bdd01ce26ec4e084731371445e211834f082140be0d881f51e0e35bc1c580ca9ca30a4c05c420985de0a3c11e86a70e0a06f40aa82091ca1066e03e902e832f066c0cb47b985ce07bc15187978f721e5a88ad0af1051444e36a8e20a2230fac64146078c0e3f62887c3950651119e2e281e51c9a05442fe85ff0a3a142c77a86c51c5219bc233838ca21b3d043b7502b83f640aa0cbc1970041442e36386fc82d7091c0b54799833208520f6c79903d93f1e1ae80289b37135c22c840b108a38fc7e380331b353d161bf8f44a213125437451078b8a0742366c6cd1d814416334866308d5402e146900aa207195c331852a8243025c25f8120949f15845284a4d949a440c527855714ad) (ReplayFast.packedGroup 6 0x1fdc280865107a507f60af8c9a83df09dc74941c986f60e24300406585d20a9201bc293006e3554032419b912e0082079c88f004101f60e481ee80cb01941048db280cb095c0cd806500fa03cc1a28079861601e40fe89f4861728444fb871114190b561cf8e9684af0a4c01b868d04ae09620cdc0370335095e05a8310841302d401b831080f31c743858a0e80cb0194179820900f20e2c4d080cc80f3268403c420388be126a03cc0790412019417990191c020952079c03701e6066e09d831082a715ac2af40f381a6019417980790412404414980f302a6406461a849f1e8a3804800415381e6394208ec01b03a903ce01b80b501e5037e06f80071806035c62140df800e039406f8bea81e7034c2ee84b3000e038460140c986f20df42654065852600dc0324079806e0a4c1788065861620fc0de4037833608a411082270526047412b867120063fd482880f3019201e401b806502a608248088435093e406c21180b51f720bd400389d105aa0cfc10189cf057e26ea19fca0d1382271c129c15f033d080e38e8a2483fb1c1c4fc41d183ea05547f681d4833703cc08e90031fea032401b8065086a02d47dc82f5140904760798209146a27c2079c0c9006e01940a9820920220a4c11e825504b236cc0cd81590caa19c43468697086a02e4183812f08463d04432818f205e03cc08e81d1141a267c4f789bf13fa27d44e985d90d7a404c15f847310ba1b720e8cbb9136a1c744d5411d93c6279c38e89e881e7056410c822703ce03cc4f389c3033e26a2079c0f3140e28344fe89f50ba611cc5ef40f381e6067c4e2871b138d03ce4d8871b1369032603c807d826a03ca03cc20900f201ec80d901880f30a4c05c829304b21a5c34686570caa36cc12a8037041208f409d8307025e04d44328e2f0e0203241138a04806f01940a98209052608f4069803700f201f408e825504b2080c0cd8bf90caa1a5c18388650191047603e80d304124064635812f023901f603c8153144e04ec05a80d30bba05c203cc0d3006e01e4104825300ca166c80d80c900fa088480881fd1e8a07420d1c0db186d066e21a85dc819340640648f0704a901f6149820900f2406c03e8221006e30d418381bd02aa073203ec0d30caa096480c807d16762da203ec0e701b62cfa03cc25301a60824149807d0d2e414428982590a3201e4139819b20363ee480c81a30286312a0d1cb6301ce2dc20cdc29304a601f4828869700f207f432f851301a64044372849e82e70dec1c3849c80f30a4c129807d0d2e0964828850702e600dc0699011047a01e43ae822f05e206f40d1819b06f6439c24e40798526094c03e869704b201e401b80d304120a4c11e822f05e206f405a89ca84a7034c032820920220a4c11e81b9201e095412b84350caa127c4d68d0e80fb019403e84390b5901f6511803781a600dc09d807d016a177203ec20902a601941aa8219006e04bc03e80b502e31ee45f280e3185901f606990112116033480c838306fa0954029817f147600e44f685b4806f034c104829304a60df401b80cf00f202e201bcc3504a60dec1bc82270432088c069806502a640441498a2703fa127c2ee900100fa05fc0b8819b08720d8c2d68b41067e00dc179805284a7094c2348c3504a6034c0329011172511a60699011211e047614980b901a60824149823d00f226b44ce811d0379094e069820905261a4c8008db303ce01e41298c6b019e11a4375425381a60a4c80081fd03ce1a4c8088c35093a1b0c37241fd886a01920cfc1911771053e0c88fdf051619dc6d340658526053c1048065044e08847ea8256829f001c03286550d261a5c2d9865b00fa089c03d9011066a094c03c822904420824149823d029e26b40de819f023b4064067812f136e04720cfc0650d261a5c2d9865b04a6082403d901100fa0cd411382210452053c05a8c34829f26bc0fe814f220e067a32dc221044e08247ea82548b6b32ec0718c048b670a4c51e90110d2601941108227041201ec0e8837f1ab507f64de83250b65067e6f88cde829f00fc4d1406582a6082480889eb0d261a3434b806504aa01f403d8335029e31ac24f813b033e07f45038a090e0e3ee417a8a0a83fb001c0fe82230bf626bc4de85b3064a323466f81d91f4d16ce4dc89cd057e27a20fec49f027616d463e419f893e04ec0bece6d000d05b625b8fcc829f019412a80b5029e019412a807b13d61a3434982091f720bd44d68a04829f27ac34b868d0cb21954104823d0276053c2da85ab043a088c68781b505e60bd420f84df02da0ecc1d6855082db133c1c581d0829f01940a9813b13d61a5c808825500fa0cd4639806502a604ec4f586972022095403e833500f601e434686930caa08240a782f1037a067c0fe81a3168e27fc0cd89df144e223a0a7c13b2022082403c807b029e26b461a81bd019e27fc1c18e54829f04ec7dc82f5143a053c4f289fd13f61c3c500414f93c21c1c4ee406593d60a4c1298a3913d61954349868d0d2e094c11e8293041205b42d98a432022133432b865b02a602e4183812f10ca053c783806503ce38bc3808a05181a050c67180e3182d053e11e82932022054c4f586550d261a341298a430b6602e418381bd10ca05b451481f5029e08bc0be8021146e33ec4478477129528a6149820913d6)) (q (ReplayFast.packedGroup 6 0xd5436f821302f600440ac89f31fc614d470f83c507f6102450d8bcd179e27d45e84a1b941e3dfc3ef87d3221e2f0c8248bc8941f2ed44fcc039178927d631b86f1208e298c2b28b2a93e709a41398277042a074c11a830f1d8a001c4fa8a7d008a27ca4faca1b13ea1c543938aad059e283a4fac9f90e1e01144fa49f995520b3c4fc4a1b951a29ec50d8a7f14d6064c2b0867917712a4e34785f50be617a4289851f0026428c006850b071a26b43ae906f06cd2a3638a8727152529f65468a8f0e2229f254fc3b106cd2a2e36f850b0d1e1a942168fe30eba10841e2422d906e0d9a109c23f0be608b40bd850b0bd217d434785eb042508b635f850b0bd217cc347822d0df608fc545422d82f600342fa85eb1aea0bd417f904504592a7611a8bb2842736d435f800d1516357c18082ff042608b61168bb2952309bc2a68db6878300341d7834d07823322545cf5f00261a9c37f833f1eb526b635586c3135929d67fa808894e714a40f38522948f291c2bd8b08823b047406749b983f226e2538c6bf0d0e1b9252ec4991d6d296e0378a0094af0a5c1148dde84971f1c1254a55851e294e11090b894a323f438f88fa88cb11941da90ec949f19dc3574a4d81220b8c6c54a4385e20874189478d8cfe0574124878d200d2106140806b0cfe0b4c4204a3d980203c46554a3b9936079c6834a3981263d8a4fbc09313ed28de0038ac515fa1c7c57f8a3713c20acc1628ab7154e1b1434987291b462be251bcafd158a28dc38f8aff092a1ca437485ef15f128de57e8ae90e562b1251ac093107d28a635785530c99289e3418248944b12546d740e99ffe03a43bb87bc94473a141a94a1d8d16267a508c6a304be200c2024a09810e03a24dfc0bd137d2816739805494030a0480249ff80e201b443849fd810e2fca4fdc6a1032a196a4fbc6791b8127c60488fdc93df3dbc6d580ac93db0a3c18640af815e00da4f5c625034a18aa4f4c39f0a3e17f24f3c4e70a9a0c8401049e58b7e18ec31249e382ee35ba4efc1d7039d277679581d4888710f46f1844290b7382c68f885a93b73e5c6cd49d388ba3de425149d196122c2c38f8ac8939f14cc6c1901c939b0d646a1434b8d561aa41a544e9873a116c22e8e8b065e0fcc1c1838b0eba14fc2748017069d272e3ae83e31c6a3dca125c0710495271e17782f103a92716219892893870554103902084b31a4c12c480b872217fc2fe86d109d6202a4e0c1950c1e14e212ac07b04a926fe1748ddd01fe26f63be87bc937729cc55282c3158526e685e8107002a01324dbc21b00a126d61cb86d51bfe444a4d9cef50bfd26c615481f703aa0e2c06849af8d7a01924d5c1991356071a266c51906ca1332293c5271aa640824d6c3c11fc526ae1318214935300d42a3834e8e970edc3a549a7872a381202dc02300b5268e11b82e31a662172242c491090926862468eb6933f0a6c35b40cd861e3fe417780cc912f19dc1dd881890bb19fc163824887b30eec03783d8907f09346c88f628fbb118c26240a58d1a3fda04fc0a5013d19ae8858db50bfd19862a986050c6e1bc46da8af9164e158c2b38b2b1bb6298a2c1c5f903ce14a2261c359007108fe11f885d16ad09061ac8fd8847f2d0c021889716ad07360838e3280872d5c5998661170a3c5c11e82431686160c59e804316fa083459c902301aa2e2c1cd87dd00961d34120823f03f23a340ea905916f216dc33540438b062cf4120823f0732130c06e9081008607e474681cd17162e445bc81d7215e37ca335c6851701160e0838ea30b051986599855316ae1bac335866704da09ac330820516863cc4777854d0e02189a330cb572102154c330883f17160e6c4cf4583847e090c2c1499f96fa267c261c4c308922e024cfcb790fc22e4241fcb57168630e411e8243041a2ce459e80d5107e010c5c8483fa10207e45c590e1199e2d3a40dd09d21ea2b723dcc133009d1bae3dc883f1036075c4d08b490dd6267c5a946eb8f721bac5ae881b03ae090411e8519216d26863dc883f16be409c40d499f80ae425a41fd0d310351bae40d81d72146154c37547b9a1022e2c3dc881b0fbb07740ef8b4a8f73206c0eb8241047a1f743208f1703722e2c0c18185001a166c2c281d7048208fc5b6802906b2074c3dc8b788fbb420440d81d70cd61974120823f047a1f74291883f03091f7640d81d7048208fc3ee481b96ae206c42ecb3304822a1c5c5481b9686217440d8631000e16e411e824321b6393c59c820d16f926761da84d90222384242ec85d103626745bc8b6d06b2412c5a7499d96ae3a34599485d96ae217478b8b43112f050c5b6485d8ba21bae37586428cc319841af90de8fbb009c3ee48538ab63d223eec7dd107f087c0e6481b8dd62e423dcc385069d1bae0218b56898708fc1218447089e3f2c59e40a389860c0405187010cca104232dc2ed0122362a260c4c11cb5194631486fe8b9f0dfc2e78f048bbb17744d989dd0af2281a2eec5dd134e15d44d845dd8af615dc4ed45b3863e0c6c1bd84a107f115ae3678e288abf08a42ce831304de0702292ced50a55141e18d837b0bfe14aa24fc2f104420c4a234c28b0af61aba211c6770ce62c021a2c5290a4a0cc219fc6c91a790c2e02b8bb2854b3e6c4ef4293909e1aba12bc12f009d0826429884f1036) (ReplayFast.packedGroup 6 0x1dd644f889b0e362272361c6c313161c9c4c746c38e421c744c4466d9282252c39089468cc308fc320838906f6007c18f81e303a641c43628dc68c5b242c38c89148be723ac472870f11cd15ee2bd87170e5226422f4c70f11fd17762ee87170e46264a2eec98d0e1a262a2bdc93b0e1e24da2bcc041110115d627189390e3624da271c7290e46263a243c72912e112165d7804e89070e6483e847e887715742b088ce878b1a4c0c443c180320e044db43bf8d32096a15fc979119215dc4bd42b1857e0ac415a88e8857f236415f8938877b059446c82b71205059615882af11a900160028164868f223448b82c112710d0e72c8a0484ef35e48048a00832f03847f54181873a0f9c1af832e817307ec42d409b830202e404d80230026003428f85130bd217cc2fa85eb0da213ac0cb8cfb04ee305c1a3834318e50d1e289851f17890d0e1cc8a9f009e3cec1c680f9020e339c2238c4f1c421dd46eb427787320d5488787d71a8a283c54f8b65079e30920cbc09b0046144c0cb80871855065e07187a88303065c0c085f50a3e02e411f851306ce05ec2f58b6f18e2328c1a18bc0830302e41aa84eb01360e5419487d71a8a06042fa851f047e144c0cb802302f6004c2f485f30bd61b4413b83bd18f22dfc1a38366877b0d2407183cf09022d942248a9f17a90d262698c2284ef02e41aa84eb01360e5419487d71a8a17d428f823f032e008c0bd80130a2617a42f985eb0da20d9c1aa827716fe31e41a3ccab17a60d0e54f8ee91e0109de259880b0906111c22483cf071a0eb461141978172026c009851f0a2617cc347819706ce0d0c7bc86e68427021c6e68c12832f02e404d8023001a147c289836708360d4c1c18a9f032e05c4069800f0136060426f817b0bea17ac24280ca832f02e4289851f083600341b38353153e10cc04d818109be05ec2f58197027217ac2fa817b1539060605c800d0a3e144c2fa90a304ee0d9c1d690a6817302e4109851f0a260a941ae8b6d0302437c5e040b98172084c011851f068e304205cc2130172026c0bd851f0a2617d434785eb047e06044d28349133e08d4655418182f6003428585130bea17ac0c0822f17663bbc02883b70a910d264d28429133e0d2411a83cf19450e9e4f58d8f0c49060628585131efa06940c08d8e842702e4011851f0a261b44275821309a20e646128cdd01c60f3c7c78e948427026c2898cfa8173026c011800d0a3e144c36884eb0172084c67d8c2519ba340407183cf0892121a109cbd71e7631f20c0c5e90be617ac41b8fa1077902e604d82130bd217ac05c8181074e18941db8bd2874f060405c809b0a3e13ac29786a916fa33641ca827706ba0ca467c87d11a6a0ef467683a71fb10ef62f485f3078220dc3618fe2830302e404d850b0a3e144c0c08cff077a3df46b943bd813600344228cf90d1e17ac330418189d6336467f8ced054a060205cc0230a3e02e460880b9068f008c28585130bd217d4275835d221e1f4469a83471852407460d8d6f1efa437c5cd434780462ce41098013001a144c2f485f30bd60ef41c689eb0c4a26b41a343bd876e2e6a0c0c82b221d02e604d802302f6004c006851f0a2617a42f985f50d1e17ac05c83f9077e0ef41c68181078a336c1da8bc0878b0f141db83b317a90f162758e950fa234d41e28fbb076a341480e8cee878b0f144228bd4878b1a3c27189f3134906061e2868f030205ec28985f50bd6134c21d44878722203c74a443b94662b942bb8ae7133e26ec00343c58be6008c347851f013602e41fc866d077a084c0bd800d0a2617d42f583c504ee0a941e08fbb1dc6099421d84870af615e42ba8dbf149115ee4f98a46890f121c2ee857b0c5a12b4595843100822662316c9f31609177653184ad147d121e2bc8575090e27cc5324487895a36fc520443ba0ce336a1e2c35105490d2656f8a310ac22b8205cc17b0bd60d241e7835d047e28c457080b90ac22b7c6ca86a502f6004c28985f30bea1a3c2f5834d1fc63de44cf84868693026c011817b0a261a3c2f580e308760d221a6c00d001e10241e283830699121e1d88a9c8877267c22285dd026a03da1a4c51f02f617d42f58235194509de35480130a16144c2f485f30c5a0e347bc84611fc508b62318fe2817328c4570857715c5026e2f585f30a2608b4243817b13ea29ac4d286a904ee1b7c01180130a1617a42fa868f047e1d741c685351dfe111421d809b0692153413280b9026a2a72535c2770a262f5a50dca7d151a2a043878a7e93eb09dc0bd85130bea1a3c2f589f3933e2a72243c27709ba2e92242c133153909de11680130bd217cc13b838d090a08fc243850b0d1e26b43ae83a58d4a10ea13bc5eb045a1b7c0bd850b0a260edc1d884e3047e09dc29a86a5134a2e1a13bc3b70a260ec427185eb045a1b7c0bd85e90bea1a3c13b89a5133e05ec008800f046a319c85e8ef484ef144c28f8383001e13ac5c38fe3078a0fec1528cdd221e1f4469a8cf120d63422116c0130a16147c28985e90be617d434790a3045a2a7c1c6875d18da0d9a116c5eb0bea17cc2f485130a3e428c36f817b001e2a4c1c18d73045a0e9424684dd08360f147f1826904e609dc187823504290e962f985e90a26147c5498383045a142c6b98f7d074a003c27585eb0d1e17d40c090a31516))) (q (q (ReplayFast.packedGroup 6 0xa3c0578b67027e21f4179830d03722df601d88cc96ef26345b9c711131116d658f8b5d0b6a0c320dac387036a0a741bd86e9093a1a4437286c5163e1afc6d98b731136243c4908b758572001a5b9cb1f053a0c6c5a785b5102a2eca2dac381095107fe1c08b1f16ba0a6c254830c836b2d8c58f8a65053a0e1c1bd831b003e006436184a10d4a0a6c05285b516e62d3c82f806116ba09e418681b503fe37f22dac31b1136262c48782d30b6916ce1c3868b0b652dce1c3837b06361284109889f0e4222525b8c013003a020c045813b08621b0a5b1c389003e2d940e78b1f16c60c4410e82f1119a3ee45b5c03b10f92d965b28310878b007c009868f07892da60b1885896c70c445b18b658fae2e925b1c29d06362d3c1888b5f803e39e25aec38907020bc45de4b5380321cf45d24b4f99be18d467048e18ba62382077c0ef061e3fe41779054969723a4473871b11c92d1e5a383109693187c3244b4780320e045a0c221167f01445d24b1f967e0e2400f8b1f13752cfe11389ba967b024441f4b3b9a3e075259cc61f03a92c9e25f8d8c964b0e2400f81d296470c6c58e89fd842613744fe4b1d80260074041842b011529961c4801f14ca2c74590c227163f08840e74a9186420c745484b1d853a1934532c29d06362c6c00389bb163a1f5c10c8223053a0c6c58f8a6513161b5c5e34a6587120c841c0831d14ca26042a4862b0d7e29c4372868f057d2c7e4dd8b1d0fae0c6c5e24b1d93760a741c483210636007c18e88e51cf2073c2a4821d1302299467481df1979299653283a712f21a244cf4b1b99be18e466e4b1991a2252c4be9101122515b64bc85d913150afe2b682be8b070c8418e8265052e15342c14b17962e2c644ba870712e52c66388871d13252c5e4c789910e1625c23dcc01907021ee258ac70f12f52c1e48789110e1e2452582c8a7014624b230ec321063a187468c4b01886e01044394aff817a311257ec03b10e52bee791815d02be2432579c92f067610744964af19afa074a577c92915d6167c2ba4aed95d615d42cf894695d7166c2cc884495d315e44a54ae795ca264c38c897295cb1c94386897495c71c94395898e95532aa44c7872b12e529ae0448a6a95c30abc0378c0495bf109c4ab4ac593221c344c74ac38d4a0e241bd832107021b1470b8d4e95732aa438f870d175e264255bc939126e1c1c38e893b175e24ba55ac8cd052e24d2556c71d125d2aa638f872512e12a9e43f871f10e52a963628d9895270e2400f90b915260c3254fc2a512512a767738d7295270bbc0ea4a918c361522546c2651aa92a2e190831d1266372c45f4a839482252253fc321063a25dc6e588c894fb0d9c4a54a7b91a21c344694a6b80de2ffa2b4c9830ad225da21dc38906420e0418e8a90874f10ec1d3898894cb15542ad88cc948f1a9c35f8e2894830c6c18e8366947f24dc2ab893090bb09f442e4a3392fa15644a5456786ce159a500c06f17f5159e2b2856712910a7614e89bb8636328a471c94912961c1c4a6466194a223b214ec01f13760a7410f8e90853b28cc4dd8a010bd617b418e866106420a742a4831b1462290452488e3197a0ac451f8a4711b21c7c4744a4786420c7c532892512720b0c3898913148e264a532c321063e0b4416587071206245c49d8a478d2e35f251fca4711cd238e4718a3f0aca291a524c99911a1291e4c782cb126d290600f82211d2128fe18d831d196e14cc65f4a33937628042f585ed063a1984190829d0a92007c5198e9094630c8418d801f002628c2519c3210636007c009821f04422354518c603141f1a242944a0193760c743308321053a15241c4801f141e28044bb8a3103923bd40e781d31f22087c1108987119624cc38c87130ae625b44c18433128928c611382250bde24cc46588d5130a15cc3928945086625b2507c31b19b928061c4837b1402078c3004a018cc226ec1c4801f0bde073c10f82211ece2804464893112fe15942b3871912f6250c219896a94030c6c18e85590ab627ce1b388c0937708fc1bd8661053a078c54189bb0702119a4ddc31d0642152418d8b6b16ea2ddc2998637130126de00f80131b2626b62d08182934b260c38789868b0726244c083a78aca233214ec66107120c6c1c0831d0c7a3e7c14e89b716e627cc4dd83a7134a160c36185750cae357c17a89ac93e719841c0863d06420c74132854d0f9d1ace1c4837b0bfe08642ba458387120dec190831b1c521afc2c185fe853b0e041c4863d1f3e0dec190831b063a364c13089f304ca0a74359854d1c5227d431286bf0b0527d61bd832106360c7c82b8529188d27ce1c4837b1b7e1adc34485f884c3098432e86b6936f0e0431e8e810cc20c8418d831d047e26dc5e0906306ce0a946e589490aee23024ddc37b0c7a41c24dbc381071218f47cf837b06420c6c18e89811b9615342b6826504de27ac4bc89a51ec21b0c2ba904f1abe26b626d830e934b0e241bd83210702385c35f8dac91ab23544c248e391ce238c2b288b8933322fc38f88ce91ab260c38f893290b70cec66a48459252252438f894a8cc30c6c5b7866090570e1c1bd8431086e126a405c389070e0a6c871830e8aeb15d44c589890e3e24d23ebc0190702086402846c38d8625c44b9871b12dd1986320838906f619843d4c1e30bfd) (ReplayFast.packedGroup 6 0x2bcc45f8b490ae20a2c476819119122d8427781611206095443986af109a213c32d889716091e6617f861f0f312bce11283d5053a07a2532c1b5053a0c6c3c28cdf0bb2236436b83d514ca22fc2d28a2094cb0c6c5798c888f0b0f5409484cb036a0a7418d831d126a1e1449c85750ba6335c6498a65117e2bce0b08ff5120529960da8935053a0c6c5798b1a8f0b12543c2892e87ab06d414e831b07aa299449c4bcd89c214021eacbcd025211b426581b5053a125424c892f12560f5449a87858e2a1c9c49d8a71126d0f560da893102b2007c00983d5179e24dc6c28784979f1a040da829d0e2224ec35f8a910dca24cc349855712061fe61048f6e87ab06d4498868102b20a742a983d5126e1c4449d82090d7e3dbc372869312050f562a989310d02056400f80131b7616340c48933014a138403385010ff20f525e6c129099606d414e832106362f3424a868f0dca24bc29186bf12761c5438889350b3224da5e6c1b5178f0a7449c8b85863629967968cde825304a40da8a65163e24e2579c5a50b2a16a449a893312521c845794a21844a1932094c31b053a28840944ae986360c7466b86d519a504a658f8129170a132a571cae312e604dc5744bc3931e1c4c4c981b50aea0e2400f8bbc8f1f05644c7871313260a240da8575053a0c8418d801f00260c7c468818703061a5c2918d7d0aa6161449288d505be0ac40c981af0f1e1f241824bbf975e22d25c2c98f0e26264c0da85750712007c5c28bbd9742073a5dac321063605740af891312fa1a5c2954ba18712007c87b86cb03a52e164c7871313262b8c4b981b50aea00641c08b85044a2e8417f861f03322ebc5d8c04f04292e860da8575170a089418d8019070201445d84b85931e1c4c4c98ae312e606d42ba8b85110204dc5c9cb8b17492d2610d8b48971700641c0804f00a2187c5d74b85807623425c0c57504aa26dc574c8d114eb00ec44049b7844a07a2094c4cb163e26dc1ec8ff507b20c6c009801d063a244c094885b1bb637842ca85a9131626144a5872d12e610dc214841d110229d44ad8967140301bc19d8c0e90b70a74535897d0636004c00e868b12b6216c4408a0114ea01bc60c84f50d62305a42dc32106360c743588439084a372c4a58967130a156442d412992260a74535897d063623440b08c8f15d20e1c18d8381086e25cc21284d31922318409484c695d328042168ae89403220418d8013003a256c53a8a0094d70c8418d8b8087b30a74190831b07b2168434488d10a4616642cf898b0e5a28ce4b9843715d10f660ac801f002625f45c2891303121a0c51989730852256c21b8881049a1e9c3fd841d07b2259a519c32106360c74396898b0b4a37842c882250d1626145358439084a252c519885b12cd29ae4ad89130636004c00e8a6b11012e166c981751fd223445b189730e5a262c2d18ae896c710cc57449b7963e0a7418d801f002623a45b189b712fa062c0c38d930b4a06e44c585d5194d26de0ac8321063e0c744db85a11b2a1a242a9859911a226142ee898b050a064c3508d7d0e5a06bc49289730f1608e416f8437083a362c440809312cd2d8e14e832106363fd45b18b818d1214aa5b1cb1f12fa23a418d89130586058c6444b1f853a1ba2570c437003a004c21489bb810a0292265c9bb0995299614e831b144126ee0da888d070e0c6c00c8381003a26ec532889d0e561c4c39488951142226c3538f671a5a1afc3758055019638a468f8693111622241578bb694cb06d444689bb053a299444a871914e22282532c1b5111a26ec34386a50636004c00e848d086e0214448886716da38a405286c511122b8444549bb870e0dec250889f09461c7c214889c89970a7418d86e91442227a0dac9bb16c606d409c801d070e04cc06584cb1a3e0e2400f81d516c606d409c801d070e04cc06584cb1a3e0e2400f821903a516d605e8ba089972d8c0da829d0996137437444cb96c606d409c801d070e04cc065801302762c7c14e831b099628844c5889f132605c438780850852263a265c13906f60e241c3831b0702128c21481ff169e18ac0fd8ca283ff26244c68707131506d658f81b514ca16d45c081ff099625bc4c684990e16262a5c0ca650b6a2c7c14e831b0dd228844c589730e2a264a265cb63036a04ac1c3838114ca16d42658135163e0c6c07880a503fe25bc458887d12ae243c4c6806f096230520ffca650b6a0a7418d81ff169d299658f8b63036a04d40958a650aa60a7436186e901e212646d98b8b170225c44858879115a2e144a84b9181222dda5c0c31b0e4e244443f8b8112b12e2e458887d1312255c4878b8581220a0c5bbc06f13dd16d61bd8381163e2d8c0da812b053a0e1c18d8a710b6a2d3c856898b098e288420b849a8b6b2d8c7f7823f053a29c414d82f506f606d409a812b14ca0e1c18d8013003a16d47fa8b77082e126c0448a21122622044ad8b8180de30425bbc6a7070e007c00c8381003a131c0538d7f04f2343c6fe45b59ee23fba0dacb63163e0a7418d8013003a06d45bb8b4f16ba16d414780af16ce3dc418645b5853a2c7c18d8b77169e06d45b18013003a020c0458b7105321a4437286bf0b692dde0da8b63163e0a74009801d12de2e04041808b16e210c434886e50d7e2dda5c0cb1f036a2d8c5328013003a)) (q (ReplayFast.packedGroup 6 0x3d1c59d43d984aa004c0bf801f03120f4c0c581b5053a0786510857482ff0f4c1ea8129099606d414e831b0ae615d466f83d9149205fc0f0871f0dae2b1454888d509c625ec2ad8cbc89c70c8418d903883c30f4c14e84cb02520f542b983d904aa0c6c3c78ae303c231920bfc3d907aa0f4c14e84cb025215cc0da857504aa0c6c00f801302fe1a5c0c384e315c61e62271c31b09960f541e981b5053a04a42b985751552337c38f86d7158a2e2c5db43d9853a0c6c1e984cb02520f542b98cdf04aa05e40ba8bc30e3e25ec2ec88e682ff154c14e831b07a606d4265812907aa15cc2ba8cdf04aa0564190831f14920a141ec817f0b0a1e3c46a871f0da6064c56288e71afa248c0d7878b0f6e34921ecc575003e004c0c38aa9063613743cc43d384aa0f54265829d0636007c00983d309c6337c301869b14e23cb41ec468386420c6c34486828d37138c34d83d50996007c12a83d30026180c51283d9053a2e1234dc01f04aa0f4c00984e30c060f5409484cb053a0c6c57283d90d0e1a6c0c480a501e21e6663283c117491a6e190831b0d07166429144e387aa04a4265829d09c61254538859594021cb438b897489c70f4c12a83d50252132c0da829d06420c6c00f80130b2a138c0c483d90d121c8c291882b10fa23340208aec8b2b0f542ee82550252132c1c4832106360c7c34680a51afa03c48528c6487a70f541c48321003e0c7c0d586830b2a17741e98a170d1a2bc21e9c68307aa06ac2ca85a104aa0564094846d0996138c1ec87230e4a0f4a341c25502520e1c1bd831b1b7636e46f084e30d16089424d84dd18c90f4e487896f12f21a0c42e848f083a1e9c4ab89630ff60eec1e944e3803e004c4d6818a84ab138c7fa84e307aa04a426581b5053a0e2400f82550e3e1c4c2b9857517022ef44c9425589c60f5409484cb053a09542b9c4950d2636a45794255853a06d44c783d509c604a42658255154e15cc01d89988ae70c6c2ba8cdf131e06ac7f287f901e21764632822511cd138e1ea8129099606d414e832106360c7c27184eb0ae62c142ba8aa919be123c34d89b7131e244456285d90dae35f44738b8b191205845248389003e1e624dbc57309c613ac58284cb02520f54554848f0d3606d42ba829d06420c7c38f87131226264c6be8925055e26da3ccc2250f3207524dbc31b191205840b188d1136e23a2582c57307aa04a42658495160a121e58d848712dd2c6e396872b13112c161ea8573099604a424a849909c60a74582872b12222c6c0b081630fea26dc4734b1b95e60dec18d8c89055e31844918f471a3d2c163758af30d4e1afc71486711ece242c4b888f5160a231c0b08571033d2c167b388f50dd61a9c35f8e290ce20a74190831d0b2225b40ca8321063a16444b6855704fa1abc426884f103e1e847bb8d110c0a2c1446f4af395e625d4389897095e71cac38c89908feb231c39588ce8ae70f5409484cb053a15cc24a86870fea29c42ca8de110b7231c38c88d28b2b0a7453884cb025212541ea838906360e0442d8a011b0a16543128b4e9403263438c896e90b7233439688c68feb15cc34384cb0252125427183d5053a1fd433386e48feb1a1c352831b1c5229c4362862d02c23224157891d0e871c64493457389c613ac1ea81b50e86244c13e86830fea252c42d88d1163205842b98a010b1a26140c984e10a022074535c793035d280618d831d11a2058427583210bba16bc68d82331909216e34183d504fa04a423684cb06420c7c535848f12b628042ee841d12ce0eec1e987fd0e82216c4158d7d110224941578dce94d70e1c1bd897309361cb43458de113151fd6094838706f610b4219849a8e87138c1ea829d06361c943a18cdf0dae29ac3fa890a94d70a7418d8cdf0dae138c219803f120a1fd618d816119111d0e271867b07aa1c94391812908da132c3a1890f12de1074247896312ae0eec1e987fd0e823da421b887c8e87138c33d83d50e4a04a423684cb053a0c6c66f86d3140222f44638237091e107446188c50d460eec1e987f50ffa1d0c3a084ef10b9280614e838706f616946f0868b093613743268b530c85138e1ea8129099606d414e83210636004c00e831d0cb6138c3fc8a6b12fa243446487230e4a25e44b58591091e10cc20e8977086e254c4a1896110f6022450047f9863615d452487f912fa1c7c4bd47f98b3a0c5232dc3210636125432d90cd0f0b25ac395897a8cb729ac4b5871914e225fa271c3d509c625f438f872512f625ac219803f1285138e1ea81b5053a0c6c18a8a6b09c600fc57643d5836a0a74190831b07aa196c295831514d61a3c57785750b3a00fc45f465b87aa04a423684cb036a0a74190831d12621e1432d8939092a1264497892b0d021fe445f85911b7624cc49b8a3f0e2224ec7b388ed15e606544818f6f109a082440f81630a7223643028b05844a19223fcc1b5126206d426581290cb624e424c892b0d02125449783d508da2bcc4818161160a24dc2b887f8960b0c6c1ea81b50cb624e42658129092a24bc579890302c232243c2829d0712007c34386e50d8a245c1de81d5043607a2579c1b5053a1a4c7fa86e5126e1afc532c7111275196e14e831b0f0a337c1ea8129099606d418e867b0dae1b4c2ec88d914ca24dc34e87070e3a24ec497848f1256) (ReplayFast.packedGroup 6 0x20aa0f0c17f0252034c14e838706f60c8418d8013063e00743468d931afa033c0d184a1041236e42c685a304aa084c042841703c20f4e440894b0573010446842558252034c1c3837b094205fc14e831b063a10c421281e112ce256c4a58973130a0cec23a8cd2841308244c5872d12e50826391872512dd07863928ae912be250419d896c834705fc09480d315c105fe09480d3036a0a741c3831b003a1e6412a80cf04120ae40d1892304720b7c159817f0aea2aa44c78cdf15221b5446a86a103c2019c5c580e9017a22cc1808baf097e3ec4093861f154e023c3308287032a14b20d1c2b904120f4c0d184cb047a138e3498a4687a70ae438f8209003a04a4069838704aa033c3cc81b5053a15d45548a9111aa0f4c2ab897d09c62c8a1e9c2b90f3206d42ba8aa904120c6c5c58bc48573082409480d304aa1e640da829d06420c6c18e8937122e1a7411c82b90aea24e41a38cdf152219cc36986d50e3a235449787f9114e2adc18080a3097e181430f892d0e02198432b81950a4624c451f84e10a723354673882107fa206215cc1b5126e082411f8a470d261d020d1c12901a6004c00e81a30f09082600e812901a60e1c12a80cf036a0c6c104893712761c1c49c83d305721b8c10942b9836a08241e98903126e24ec3838939103a04a40698013003a123404582b887a706d4104893712761c1c49c81a30b6908260da881d0af6007409480d3070e09540678799053a0c6c00c878f04121c4c493898d07a6140445b84d709ba193432183d58e7a047a1e9c3d30dc6132a1e9c01d0252034c1c38255019e0c6c0d1821284131e3c0da881d0252095449182b30252034c14e831b002600743748209091a244404583d312b1095609480d3036a0a7418d8013003a204c40e869b0f1e1b1412a8be10116132c4ac83d5122120ae1628c048d3706d4409881d0252034c14e8013003a24dc49d870712721b1412a8be11206022c34d481d95e63982409c1b506420c7c6be8813103a2aa449b8aad1271207609480d3053a0e1c1bd8691093a1ba2409c12901a61e4468f47998252034c0da817f0f3224dc49c87070e3a24ec49787911a3e04a40da879902fe24e449b870712760a7418d857519be1b5436986d70712007c3fc88a716722ada3fcc917017a01943de877714111e9e21588728f3304a4069817f15521e3c3c88d1f0252034c0bf8aa90f1e1e440da857500320e043cc8baf0c7e187c3d2c05117651e6618d87990e3e248c28088b28f330c6c492850111691e461c3801d019e2c9c065478f958a1c7c389899282ff04a4069829d070e0c6c00e817f0e8208f43498255019e291c0d185b513fa2bca2dac1b5047a1a4c523893b0e2224bc00e812901a60e1c14e8255019e078618d89fc83470a7412a8129036a1ba411e8693148e00740698387019e004c3c7893b122e1c44497848d010a24bc18d81e103460c6c00c83810262229c02785b483c30c6c62280bd03c2229a3c7c23d0d26291c00e80d3070e033c18d80130e262bcc493848d0566021428081e1116d1d0609480d3002600743a0878581160fac371c12901a6004c00e808b0d2206d414e86e3163a1afc5798a65125d1d060da829d0996240c34dc6e9057306d4094823f06360ae449d8711125e1234495807109ba2fca15cc6bf0d4e034c1c3837b063600747148691125612740388d2d180a032c15c8d1f122d132e190831b063e1cac389872909961a441fc848d15e625bc35386bf0dd614d2265c4cb163d159e18d8212899704a4069838706f60c6c24e84cb180a0b141598bf3122a240426c8d8c8997034c1c3831b003a0f6469680cb1a3e132c280890100e2246a280c2b315fd132e452807111550f664ae8071122905fe09480d3036a0c6c009801d126e05fc58f848d12b20824488808b07ab0b141e9c0711809082609481b5126e05fc2468959053a0c6c12a8923056608241e9887f00da30121e9c6931e1508260698013003a082404242558d2637b2104c17f01a60e1c18d801d019e248c1598c45017a22cc0f0c13118d105fe069838706f60c6c009801d15e625c435386bf16361bac71486910d2612740458959122211d40388c12825306d41c4837b0636007c265812907aa09541e9817f03c20f6424a849915e61a9c35f820912e22c6c3758f671c520f140dc869a841306d4265812907aa09541e9817f03c20f6424a8af30d7e12642a9815908da0a24395872912de254433b8da10f0a082435743d982b2007c00985751552123c1ec8a49031200fc57543d98aea154c190831d0b3a164446a83d9103a204c3a0884f0a02244442e898e8a031c7c7b7891287b30f6438f895b12fa138433b850087b325ec4c7867b179907860bf83d304aa05641ea81b5053a0e24190831b03c2148c32b868f0aea0f64488898f158a09f442e8a9121ee1e9446a8a510f22159c4f18a488acf0c6c18e8567200d0f6614e831b07a606d40f083210a461a3c2ba83d50cae19c412a81590e3e1c4c5e1899302ee2a4487b8a4911aa29442b2819e83c305fc1e9825507aa04a426581b5053a007c009818903160f640f087290e560c8418e8dcb063612543c2896f12da08942ab8ca487b305fc12a801f0026062c0c483d307aa04a4265838906f60c6c1ec849509322bcc4b886bf163643dc112869b98ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc742d08db90b4a376c2c8896b12161a2c4b6823704fa25443508195064a250421c81f110f101f603f807b02520c8418e817f086601f40eb819b039210a40af8db90b4a164421b82a30bb2312447788a9128a241443a86a1032a09f40b1809113450a8e4a988f7115e25dc486887b05c21a840ca823704fa07c67b480911a65057e03f807b085205fc03e81d7033610cc09481f10aa616340af8943119210dc12ac04110f5057e33d85d902be0c9412a415f918223bc0af894484ab23c4461895502bf0a140c8815f09c213fa0f8c07f02fe01f40eb807b033610cc094831d086e364c21481f1210e0b2c4a688c111de241454882850f1a156c4a241f192a622bc43d88c9121a02440ae883e833716842cc8a3082ff01ec3918321063e177447c88b108521074170895712c61a8c0bf89790b421a2446684371afa0a140c8887d124208e415a8a4d0f8905fe3918129064a0486219894680fb01fc03d8129003e004c00c801d086601f4443888f0202066c1928429112101f603e8054820317b434140ff915e0c94455407d80fe01ec09b807d086623bc01e886e80fb01fc03d8433026e01f4454803d10d101f603f807b086604dc03e8097910600f44a6407d85c20e2400f81d50d96363417d84a70dfe394c30280bb03e204043be879c80f71c7c181889d0aea2aa43c7809711660b8c03d89230d96363417d90f7094e12f437f866112ca181430d809511aa065472980bb01fe01f43bd411f8712007c4ef407b812e0c0c38f8389003e0a8435e82b5023e2a9c090828504fa2924488807b2136074a090c17f155208e4181878f024222cc171857500320e0412a82ff1ffa12f44b28095059a239c10d82a30f761dfc0c78bb0859b1e3c181857503ae2e8212acaa9026e015600c838100a905fe55481370f1e0c0c2ba80190702187c02ac0551749047e15a86bd04720c0c38f8aa90f1e048404b88b305c615d41438091023e1dfc092c1030c36187c46a81950cc1040e0c78321063a154446a81950cc23ff42538103137a0a8a090c57506420c7435086a311aa259430d8551097a09bc381411f8e3e025c45982b505c61eec6bc40978f1e2aa418185750e3e0c74180812d15722c9c25f80a31eca187c491896511aa2c0c3308a9504720ad40ca809710fe0a1c049877f0f763ffc05d80e99716047a04bc3030aea2aa43c784bf0602025c5c5812480ff1c9438f83030026007406982cd02fe019c12a83f10aea2aa43c7879100fe21fc0428d1f050e248c11c82df01d222cc1808ab9082612fc7b2861f12ca23545818661012606546c440e9812226bc3dd8765015901fe069872504aa0fc4554878f0f22019c166871f024222cc07482e300fe106448885b512ca09f48028923012a1e7c6c68779094e040a074c067059a256468f847912460b7c05e80e887e30fc421884370872132c4a043f180ce034c1908013063e00746628085085210b420b8ae7041221e4221895f1afa163414388c70d46024c48e896d032602b411c82df1b0d09560698013003a09541f88d9320190fc612a8067059a1c7c1818321063e15d4554878f1522235435083f10856104c6be887f12ca248c143809304720b7c05687610f6e362c4d781951166198430f8ab88b6b019c16680d300260074488808304fa40143cf87b7135e22cc090c301026204822d9c3011a410956069871f06060e1c1bd8013003a128c04580851b2615d4554878f12b22a4423c88d5063a10d420f80b5108a259419d8c7682ff021c0bf85b315521c7c12a84dd17e9095612a8413122210ac4b2887f012621022d9c0d3059a1c7c1c3837b0946256423c8c08899704a410489510b321096192896a87b304a42d085a5053b25e4192895682ff021c06984cb02fe0b3414e8c0901a604a418e847708f203744ae84330f2224f45f4835717dd0a7604380d302fe0b34391831d053a11dc23c80dd12ae25742c685a30f2210744aa893d17d20cec4a7429d81a6132c604425586360c7c0f0c69907f106d64ff890700d621da0d1c95700e2243a0bfc4290b6504a618d829d036a04a4069817f03c2068c12a84250996159c66f85b513261b54609842907b116d614e817f03c210942da85dd0d0604a40d1870d05ca244c4be827d058a1a6c440806b0f8e405234dc17f03c210940da84370acd16d609480d302fe109412a84cb034606d414e831b1272240c66f86d5182601ac0388873086224aa2b3cae7127624e4385892e8a5b165449d8715126910960bf868704aa04a4069829d070e0c6c00e86e50d8a033c0438c0501b62f9a12ac1a302fe04a40698013003a14b20d1c29d03461ba40bf868d0252034c1c3837b002600740528a79010a10dc24e41a382fe078409480d3070e0dec0d1856715ca109412a456783c2068c0bf85dd1b7229ec6c985a313261c645194255853a0c6c12a81a383c206d449d89390e16068c497452da01a022a0f0c1b50a5a07845e3452d82fe14063438213847e291a0f0c17f0252034c14e838706f60c6c10984310946095409480d30026078400e817f042610c4045837b070e128c18d891312b601c4609847512e61e442b34213842604a4069817f09960a7418d825584aa337a265c38706f61284212c4290945095609482cd0636398a109c12901a60784009801d01060c6c440891300d6) (ReplayFast.packedGroup 6 0x1abc42787a112fa16c40b08435049a22020ccc1210dde07c40ff81290b3a169c4be832511c5057e151891300f624e409086ef03e207fc0af81990381057e1518985122604844c786ef03e207fc18d88d102be15940c982b902b2057418a85ed11d10ae64898679177223420e0c07b1272048437781f103fe2c5c14b8229038205641888133027622d459e888083330e241c082b904520664317864a8573099400f801914a606a2151c121131e1bbc0f881ff02520c8418d831d0b220a8c4688585007e29f2151c321063a16444688913003e004c4be8189064a15c40b0894b0b1e326a142c03f11c507c63878709131d048609081f108520a141518129086610dc4a58881064a25f42d082b885471c2409081f1085204a414ac433086e251c43e829d0b420104466428592b61c244ab41f183e21c24385896e83e3262c38a8972824307c409084390866168c2168881084225cc6c9895b12ce244c256809300de0a044218e471009048608081f112fa04a44a583250242256c2d2843107a507c608086eb050a1bbc38581f112d610a416684370202243421989430852004c00e887b01120a542d2804111910a56214895310f601bc4a18129063a10744b0804114fe0cec1ae8c1e83e31aec385828505361bbc34f8129070e0dec18d80130702007433d81f1087210cc2d1842d10f210846c989510936257c262890b01120eec0378295185e30ac37884b708ee1b546188c33115a225431e861083e31c2c15182cb03e22544218868b10f2378402088c683e31bac14286ef08520b3421b8429083a253c009801d01120c8418e81f1118608a42d2859112aa156419d8c1f036a376444842cb928210a449e42a38d761c2c375828505361bbc34f8129078e0c944a082a30aa616342d2894511820b34482816104fe064c094832514d60b2a166c6a507120e1c009801d086e1a3471486cf05de3dac4dd42cb904a270452988ee854704a419283c70cf6004c00e84371b26107443a8905011224fc03783bb052a0a8c3fe8fbd0db2302a151c76914710a5611b84f709da3ea412642858dde01ec09489390ace1c242148935125603fe0808433126201fe192892880f704a4181807b0dde1c342b3878f0bba10cc21481011296256c192897c80f70c0c03d899300fe15d44c780ff12fa0a142a9855715222352142c07b132601fc181898f051203fc4be8675050a05fc40f884d0d5d0a1603d899300fe2aa4181898f051203fc4be8285108a106c4b386750d3a2ebc78e88b5124a0b8c11c80950f5615d4190831d031e07242a88a4911aa169c0ca864b043e1982142c98f025215bc192895b14b2213442b881f1aee05fc5d788b51e3a2494142841312cd0a1634e80951fba0956190831d031e154446a81950676198420284a71ff905fe2ba86050c3e186c33088d5032a14e207fc30300fe01ec4c98aa9131e0a2407f817f149200fc42242098b0a2a420e4c5750326064446a861d0cc105fe2ba8321063a16742c888d502fe0654330861f1742087c2f6864482ff263c422857506420c742c888d50ac60724104817f12b508262b186770d5e213440f8d77083e259c19d853b109218145df41c9931e21142ba8321063a164446a85630d3a22040bf895b149e215c220831d097a028c6c688b513e224920bfc59d06420c6c18f86951ac235f429485ed124a05640bc82b110b2244a07fc07f060615d418d831d217d01fe03d807f0b4204044688209086e2d8a03fc07b025225f403f82090866252c192842912b501fe03d897d025203fc2d285a311a2252c192807f12b503fe03d899301fe26143508d93122608dc13e8121129610b44ad815f1bc2108421c865712ce220487b809311fa3d8c17081951b0d057e489897d003e004c468818910a504866c9897d0252007c0098355064a256c3458de103122c6207fc58d152101fe218857880fb1a2c090407b8e4a01fc03d807d01fe2b9c10490f70cae37840bf4121852a3ae207fc07d00fe01ec094842902be0484219861d0336107417f861f21ee2ebc38186570d721b2c25384371bc2072407f82e3050a230c4aa8877129e095448d4285864a23244bb887b12c2247c12ac2850326024c19d823914210726460893d128621d449f8919128a0a140c9867d01261a8c1dd823905be34da090c15f0e4604a414e812082bf1c8c1818321063e0c742d086891b2a10dc08085dd12ae233443e8981083a35f433e82850d42064c4b189210776024c11c82df056a362c12f879f1006373c201890f06762bb46c9407d80fe01ec391812900fa057c21481c904aa1774219810103350956391812907120e0418e841d164e2ebc2d986b9086e10cc12a8d95020218a212ac60504aa251c460893d128624fc48c861b0cfa0eec11c90a112890956151832504aa2322151c8c303e3010443b41c982521684219819b0b66195c6f08ddb07b2251a0cdc94d12fe0c944ae415f8e4a04a4190831d15ce082447a80a305c2257c351815f0b4236e42d28ddb0b2225ac485868b12da08dc13e8951032a0c944a0843910f2024c7e8415f841205fc573407d80fe01ec392807d15ce082447a88ad02be05fe46381c902fe25ac080c1010335072610485a31282132c218804110f105fe27588c7003e004c6c98a910312242c429896c82bf0b8439281290642)) (q (ReplayFast.packedGroup 6 0x1c8449a8101126204a40f88d9300fa168c03fc07f125507c603d806b01a604944978721126a07440f8808883a304044988129086224ac1928439125102264818721126a040449881290026007443981d112560224239832500de24a42d18421185624b427b8a3483a31a2c21681d083e301ec069806b024a24bc3908935070e0dec24d84310d1610b443981d19bc206fe494815f808222fa092c07b01a601ac092813710e610cc098c03d12510496069807b00d610a44958129070e0dec44684a308f210dc446892b0026007418e8873010a01b460e843306b224a2069c06b02420e1c1bd80d3085204e42518139003a004c09d8085070e04cc06587b902e2029445088891122219c68f806f11160aec5cc40d380d60484069826b05ea0bbc0cc89270d1a2454086c2bb000d034e069806b05360c32069c0d302420704081830700d60a6c0098019003a049437f8703021a074462f410d870e0e040869016824b0e245af82191a2e034e09081c1020601ac094831b003e0e0400e831d1a3e363478e81fb1f1a1f3c74880d30cda164c1b34103931a1c844ba40d3800e1b6436b835919ed01ae1c4801f02be01ac0698103024a2c8436141258e360e2400f813b164221f2081c06b01a6057c38e871b0206049400e83870272032c00c8381009e07040ff88b10eea347c1428920824b0704361410382661b0c114803b118d034e035815f0e3a1a74090807b06420c6c00c8575127624bc0698873051a049448b823902062adc0968301097e16cc302861f0c3618fc31e873d0f22049c32b866111aa148c04782e7032a24c43d688231eed040e03d815f0e3a24bc0698873024a245c35e8239051a048449d857500d61a74453809105d204c40df81c9020622fc11282b0837f0ba411c85751f6a1eec01d88bf044a087c1588d7b0cc104c62ba86050c3e186c33085e511a90496090807b024a24ea069c15f0e3a01ec4978121127604c409b87911a3e02f2035c15f0e3a048403d806b127624bc069812589b63632069c15f0e3a01ec035892f024224ec2ba869d063a245c11c86bd01a62adc09680a30262187c30d8347125a21cc33088d501260a3417381950efe097c3da87bb10c21cfc42b82151bb9034e03d806b122e08e40af871d125e1a7445382e9017a04dc439828d0122034c15d82b1120604943b08d8b031e072445f829102ea06fa092c1f100ce426c01d8a4881a7024414682e90d7a15d434e80d30f7621846ee81250ec2213410ac1f1042a00f44224215851a1c74339812906aa11f436e85d1145107c614680ac824b02441748239024201ec49d85751b16040c30f861b0cc227ec46a40bd80f6229c48b86bd0e3a24bc446834700ca02f43dd87bd0eee282423c892b0f4e034e1748239024201ec49d8575012204947da406b82be1c7400c838100d6034c1398b170d86225417a812b009e445c30f8a8d0429034e0908387003a09dc06981330272032c68f88a081a71a7458b86c3121622543658f1d046e0a0c09a812b21ee186c43c88ad11ea25b404882ed032a07b2035c15f0e3a034c03582ef04ee09cc58b890b05a607c213bc2ef13d901ae0af871d00d609cc48e406b81a6057c38e8389003e0b040ea82f113da01ac58b890b03e307c4725406b8582034c0af871b02420c6c009831f003a04cc09d808300d60a8c05e89af04ee1eec3de887d10e21e8c3bb90f7050640145048657036a11b41fc42a3826622c430f84db215909de16086bd06360c7c05e89af01221ef44df8777094e28248568d5f08da11e430f865707f2255a035c2c1122a22dc441806b05d209da0f8c283063a04bc051887913ee257a0afc12100f624dc4c882f502be0a3c186807b126e07c403d89370242264444e81c10d8604cc3dc87911166347c4918285817a0b045cf415f80f624dc488867f02be07c444e82d3050a22744888121132201ec49b86c316e204cc09d8791116621fc68f8171050201ac491846d017a43a2142c227008a239a0f8c139026a1b0c43f82290076233a0e3c03b10fd057e03d89370242264417a815f1c9221fa0afc07b126e04844c882730d8600ec6d888ce824301ec3778121162e07c40ff815f0e0e24dc0e38b4704e71ee45d941c78452233c01d887f007e10d44a441c18712007c590415f82421bbc58b807b070e0dec009801d127207040e3843502be04cc09c80cb0946227c042817082bf048437781f103fe2c5c03d893902be0e2400f82731ed63764177822703a509ce09086ef00f624e40af828f162e071c0e0838706f60e0425184df08363fe426741c78382256c03d893902be0a3c09086ef03e207fc3758b170252238c192897d0d2e06647b581c702760c3a0e3c697002600740428da4838304843778b1708562204213803d11c506661c4838704e60bbc2b5415f8242263c03d89390dde07c40ff8321063a244c14181c10b2226140af85530b3a169c4be88e314b2213440f89c11dce23f20afc121131e1bbc0f881ff06420c740e08591130a2c5c0af895b084e238c2b1807b127208a414b89130cf20a0c11b8199031e071a0e0c15f12b604843778b17084e0a1446841998d3e10ac20986af1102259c42680930676207c6c586f30a75057e09089130dde07c40ff8b170546057c0cc88d10382166c14241c191a2263c14186790aa6) (ReplayFast.packedGroup 6 0xe0418e81eb0c16014467585bd1a8501960fe88d105161ab4190831f00320c7403d8121047e24e44c986a705ea01ac11082191a361b0c4c586b311d226142bb8193011e3f7c3c587930f6e215c0d490570d2e3dac3378d7d113e1e4435c8925057a019445a8133097e0f545d741a987120c8428386710d5d023e0ac8bb480d701ec49c812113260bd435381fd11a20a2c34e83210636007c00c88fd00d6064478e86ff124a195c11c82e704a61494113820902b2415c0d48985037a15940478d311fbd094e47e8121132601ac78e892505ce08e403d893905ea1bfc32b870311a206440fe828b0d3a1ab4190831b0d86262c1178baf097a29cc45a8967012a1e6c305803f130a16244a541fd91a20a2c356897d0ae207f447e807b00d6048449c899305ea1c0c2538253044e1b0c5d784bd116a259c04a803b0ffe2204215895a84a723444be85710cea094c47441fd91a225f42b886ad12fa2344190801f00260c7403d81211272264c11082191a3616b4474818703f906fe22d81be82ff42140bf425f89a214b212ac6771f7908a6353833e842b0e5c88941ff8d3229e20afc71702bd07c6343899e83c30ebc4d441c985ea35d2020c6d1008106fe3328f4c83330e447c0417f804e3cda0afc63121e504961cc8d48821b077c1b840ff8756114203fc3190f6501ae02088d100321cf403d8939025201ac4c5838906f60e0418e807f0bfe17e410c86291b2a263c2bb803f007101fe020812911a2006439e803f1a8501f601f894a80d70c6c18e863f054a29f2020c07d00d601fc02086c300320e045a0810c81d305844bf4041808201f40358b468083048403f80ff00fa01ac17a830f01d2010403f871b021a0d5403e812905320a3c092887d121e3dbc42787a102be0b445a587d70071057e52d8ade824b154c2c140e9821a0e241bd87a900820d54094801901d20e040288d4281d301fc09080ff00820d5403e8129064200641c0831d1a36260c086821d074e00e439e8484808301fc020807d00d600641c080e9119e0a5c5218b3e81d3010403f803f12910106074807d00d6048403f80ff05ea01ec38d8947061e0a6455a804110f9043603e806b062103fe4c8871b131903a603f807d00d604840948321063a1bac07f82970452295c2c88a4306262644471898711fe0bcc17781990d3a19cc2b18195116e249c086819b0d3224541418fc901d1043611482970abe167428e864c81ff01ac5c9807d00d6048407f88ff0207088418840ff824201fc47188d3132219cc03e806b032203fc14c830f05161a7417982ef116e249c20f896908d202547ee885681ff234c020888281d310ac44140d3807600fc43a407f80fe10a403e829b0d4a01ac090812910160c3c13582f51c521a2405ec4330335022657d88c9117a058c45c407f80fa0a6c0358121011201fc081408980fa0a6c035849f00320e0459f407f85ea0c3a03ec07b025201fc05e892f0e4224d408081d1126221cc03e832512561a2c6f0815e80fb01ec03f80bd125e1c8449a81d100fa0e1c1bd8929085a126c04440bd80fe01ec4e2807b085224ac09483251262168458088be810310a449580ff025101fe03d8121127601f4481807f1b1a043448b407f80f624dc38e892f00fa240c141867f046e048449d84a7097a12fc49688a7012a020448b86bd057601fc43980bd108a03a442180d281d301ec49b828310021e846e780d3884e24aa05ec07b126e08dc1418081122e025434e80bd100a200c7ee885503923dbc2a98563151502f603d8937012a1a742ba8121127604a4202833b06ae24cc7e4861b04a9020604a807b126e1a742ba812112760c8418f86cb1afa3c7487b86050c36198446a82ed032a1eb412f882310063ddc42189310d2a24aa03fc07b024224ec49b871d125e12f449684bf114e0254253807d12060a0c34e8575046e10ac49588430ffe20044028553112e3f74548853111a901f6090807b12760c8418f807d126e19cc38e892f00fe02046be80d3097e02f2069c07b024224ec035807d126e19cc38e892f00fe1e442ba80d301d2229a069c31f0642048403d893b010235f403e89370ce61c74497807f01f202f2040c07b00d601f449b86730e3a24bc03f888d024224ec094838706f6195c34c86970b6624ac2518931114e11e419288450836137c49684a7086a0254200806d10e501fe03d89370aea048449d8081125601fc422841b125a034c32b86970b6624c4453809502fe2a4446a8435147e21cc1468125149d05fe03d89370aea048449d85530b4e292414586af024b1ffc42684a7103e05fc37e40d3926e211420d892d0d3a15d411e86a706420c7c7148d7d0d72245c11c8a410aa62bbc2d3858f1262292446a84e10516225c149407f80f6020449589370aea048449d81290642004c1aa832500fe24c45488697068a23540ac81790ac629240e48bb881030c6c18f8081091e078203fc07b02520c94498869700fe37ac439407f8aea16740208a4880fb01ec09480d300fa24d4390892f085210dc219892b10e624a419289310b42057a03ecd93025204042d1807d00fe24c2069c07b1b262b844978721126a168c494807b03a236e40af887280d701ec1c3837b00d6034c092892f0e4224d40e8887303e212840448d931b72168c0df41f180f6034c0358125125e))) (q (q (ReplayFast.packedGroup 6 0x6ac00f801303060c8418d80890d1e14ac2f5890f02ba2392014c19d044600a421b843301a503a60208139092a03da014c0290aa606740208223047e18c4074811f038e244413f81af007621fc09d8fb8835f0c8418e826f05ba0bc45ae82f511f615440c881fd1c8206ba0e3c11f033a010411183c7032609c401b81c6832736cc009801d1ed6352c09d8084823f01040ce8223047e00a42a980e90c620f1c14586770e1e047c0e486931b66400c1478a47029e2ee4146818f03260bc44d28f6b1a961aa46de41c9922a0bd47af8d2d1ef6129c14b411f8082088c387819d047e00a42a980e90c6206ac1c4837b06420c74126868f0b5a07240eb85fd2212047c68d88a1059e21620e4c5530356086417a81c91ebe3dec31184a70cee3dbc0a78bb9109a23cc12e8d77108508664758f6f029e213c10c828c849b1c3c33b823f01d218c45238f6f029e0a8c427828d11d608663d082f10432093414288828547291c3878321063e2ee442c8193056e269449386a90d8a19ba074c63106420c6c0ac900304ee03a4347852b148e17d4583815d0be509de0ac8321063624440b0815d12f6239c3479098805306740208223047e18c40d581f104d600a40ac900304ee1a3c074891102c225ea074c159200618c4145870f01d20bd47af8d2d1ef6129c14b8161115e3ecc4b04297914a3ecc48440e981d22c1a13bc1590c620c8418d8a470a522c1c0b08b1512fd00a6020819d035618c4111823f03e209ac14b802884d70c8418f8277057e1aa411c868f1b0100a631880410252085c0f8823f19360f14523899104d608e44d28609196a0104523826b172a04a400c8381005200e468682fd0f721f5c6a589f4852f18c40d585770cee326c1e28a4704722eec4d24223833a010411f8223052e0a8c387872712e90a8e33b857703560724523868f0d260f14393896b1216058464d8623033d0a5e111819d047e06ac0208019052e0724523868f0d260f144bd891102c2321c39e8baa852f088c4b88715132108e6190831d04d61522111c19d047e01043438a4704461c5411c894d087200ec4414239807e0672111c631047e1a1c52381f104461a94190831f0cde1b1435c897512da24743048239052e167c01f8940852f25b40f881ab0b5e25ac210868121420eec4af422382520f1c18e8d950b26066c38a842512810676111819c851b17a447c42238712007c111828c83fb0a5c0fe898c852f18343078980851b0a5c549419d80820c8418f819d11a61a9c35f81c9051a0ac4375861b054619bc465881f0d1e1a1c349884d1192233c45e85571edd0ac64638041119a1c9c28088ce8547181435f86a706420c7c3758f670c3619bc45d88cb0d1e1a1c0ca88c91eee233a146c041033a234c69688a31ef6231404a82f51ebe129c15181a90aa610d4219886b119e0a343ff42a38082067446982f51ebe1afc09488c1064a135c6d688c8833b01040ce88c70546233438788cf086e21ac219803d11810a8e0d48041033a231c03e88cf078e004c00e8553168e04ec099813910d602144518885051a01b40488db313de22f2081c0190702040c028407d82520404219807d1191067609487110e2a233c466810103e223242d1807d864a230203dc03f1251019618d831d06ce2a7a020c19d00ca010403d88d1007601f414c8880852732bc6548533196501f66f2807c833f25c40cf88f4850b04ec69c4277874e232c4c08577130509ae1c4801300320e0400e831d13d6279c31242539b96094a10ec21d1312094e10e89810aae25e210ec5690aaa15744bd420999520d64651419d833a3b9c03d419d80ca0e0400c87a482ef06742cb854c82eb0bdc726406b807a21ca032c06b00ca04861128389003e3e1a03dc07b008224e203ec0410242264a035c06506420c7403585531b9605d40bb807d0aa6085c104855d1505085e18e908680fb05dc0ba831d0642019403585531b9601f48438553041215545208942841329044a24177863a0c84032806b0aa6372c4c0821d131201f44bc8559042d01f61c4837b06420c6c03e868902ee082210ec31d0642019403585531b9626042b182179482251a0bac31d0642019403585531b960e241bd831b14820a944a389450aba15544a4894302ea1a2410b82098bfe148a0bac945128e0e041c4831b00320144314817511dd01ae035812882eb182c5e4406b841205d410e806b00ca06e41c08019042e01445d584fd008225f20bac06507120dec10485f9003e094c0ba822384463ad2129c31b19bd05d61c4837b041217e40ba806500d616a42ba417580f60c74848892880d70e241bd82090bf2341c0328253041201ac4c58979042e0e0400c805106362f141118935063a43440ba890f058e2e7401c406b87020e2418e832100ca372c12982170c5208241bd85f904d625dc03588f684d70c7419080651b96174c4c2806b11f9094e104838906f617e4683821d843a23a447088e4843b15b42eb85d512f90826032838906f60c8418d8381063a01ec02081211272264c111821d05ea17fc1048dcb0a4618a432b86fe84130e2418d83810372162c881865083fb182c4c341bd8d4a2562032c04100c906a618d831d054a27ca047c31b063a337c6248d4280fb0c8418d8a0e80cb01944c788d100fa10e453a407d80fa2342035c31b0032) (ReplayFast.packedGroup 6 0x1c644a640cd81321bac041802900820334523812110b622fa066c099010600a40208321003e004c18e868f0d0e1a4c0668931117e240c112859111b2062c4998163147e326c06fc6410dd1033602086870fea0e2400f80991f12020a062c029125e02640418041019a242c06786710d1e1a1c4b580c5118e058406f40c5844a087c46f88f505c2031206fc9710ae2367c0cf821b11bd033e014892f04fa1bac0208321063e291c4ba82e5006e19bc362891d055e0c143e487a3103a36ec08088c712d6058451340cd81321bac041802900821a4c52380cd0c82364c40e40cd8dd20102062c27d06420c6c16183050f921e8c688824912d605643478524813308fc046c0290082024404680c4810700a40208389003e020c40e80c51b5e0262065c389003e0104014881d01320316243892f126e1c9c49a40838052010434380831b761d9c048408380821a1c11f8a4700821a1c0148037018a24bc45f808315f903163438321063e08fc33786c50b2a03146d78ff5000e18b4161816511ad03166dd801f002636bc30140af83a2029e57e88be8123097c2ca892e81171ab40148041103a024452387270e56022a04ccf67039d0246014892f008220744b88a470e521bac4b7408380520104041881d126e291c393808b8dd624d2041c0290082074412f8b57148d00de35286a7103900a61c4801f138e022c0148273062100a60458311011600a40418951006e2574186829b0e22256201bc037010605cc0148891011601047af830d1c96042405380de810700641c0809904ae024404c8041006e029c009801d010604fc5b3810717ba39341f5810b047a0e0400c8051008235ac32f8e58814f004c00e8e748133022c5d9409181162ecc18d831f00821a441fc804101160dec1c4832107022d5c094830d00ae09a470b408b8712007c590808b014e024404c87150e1e25c204ccb7312dd0246053808b012210c421680af0e2a026443e40af90f200f44a040a7811608fc02080910d22291c4ba898d0e4e2644218842d012d0246045823f005201044a881c112ae1c54393895d12b202363438a46811700dc014804103820234045895d11220bd43c88193120e2f745ba891a811707040468129047e00dc020838906f60c6c18f848d0d220fe45238b1d084e400c045894c811b02343878041014e024437440a7806e00a40208387091a2564448829b09ba03340be4091847e00a4020838906f60c841c08091091a06f470b4091847e004c01b802900820e1c00e809112b2224421b8ac3010a033c0b84091825200dc020838906f60c6c18f84290d220fe42138b1d1292400c7638216811b04a401b802900820e241bd831b063e255c246869107f2109c58e89472006022e10b8ec70dd100de01b808b164900de020803700320e0436280c501dd022e01b8b648113220c01d88d2806f01040958135027200a401b808912de254443c88ad1fe61a4424c808d0122242c0338237050202b43b086e70d8a1afc48e897505d61a7c045818f1b15022e020802912a21a441c08019009e0074373870f0cbe199c4b8829b082e029c5d9830704f1022601b81350052022404587150e2221f44c4842d013300f44a3408b8e2a255a044c0290082022411e8ff30d26291c4ae4089808200a4044890701162452044c041005202244ab898d01171afc52e4089827204ac09a804100520e1c1c0872701121da404586bf05ea3d7c52e84c710ee2564210803d1279022e4ae88b711061a4404680910502365a044c129025604d40148041100a205c044895d132222dc4418417085a02444b4894d095e0d6420240898d7e0bd47af8a5d094e256426a868708da1b9a01bc041026a04e401480370d221a1c4a8887712b21c444ae8db1011100de02086eb026a04e40148a47006e02344a8895d0e2225646dd808a811b0c6c18f849907f1022e43b80898076230a01bc0410712007c07580f1027500a6020801f033a06ac01480890d2636cc801828f006e410c04580f116d636bc37485eb0119022e00c80890702022c52a8b3e811706740448041006e410c0148b6a806f01040448db3078e004c1c0801d010a00dc05780991749022607483c70082004c00e808902e6022c07a80cb01ee2fc41c4801f111201bc4338299093e36bc0e740f7819603d400983c7003a02240458103172d032e02080f5078e03a4044817307120e1c00f801d01ee047c444806f10ce04bc065813b9b5e3bd208fc0f700260f1c00e8089011603a40b98387036a04bc065817081ef03d400983c7003a022404580e902e600a40ce804100320e0408f889501ee013c0838170823f010407a8013078e0074044808b01d205cc014819d01ee006479d8349184103d600983c7003a022404580e902e600a444d81a312de11d4610408981ea00641c0808916820c42044c12b07020064027819d0356004c07a80290082007c04440f78356007c00980899766089c0c18089175503d6014819d16d604d480d8381003203be0278ba481d30f1c02083870026007407b8139092a03a407a8e6f01dd03de1e380410026007407b8db303260214138803681ef004c014819d078e010400e808b023e03dc009801d01160e1c09d8133019613746d78171113504ee188822716d5047e09d8dc881ef03dc01d886681ef00ec022886c8113)) (q (ReplayFast.packedGroup 6 0x1ae1e38065025201ac036819b064a1c4c4a44081806e010418f831d0d7e370a03ec065009e1bac020868f148e00f403dc9490e262532038c04f00821a3c041859d0dd6291c01f88d280db019414383c7009e1bac094803700820c6c18e897b12861c4c152819b0aa634b452388af172201b2037c067078e013c01b8041088236ec069807c80d721d4192887a80cf019401b8433083610d40338287051221fa033c065009e00dc020806700d61a3c036897b10f6258411b8713012628e44bf8b770ec234b47b38553115e23dc54889fb12ed01ae032804f00820c8418d806b0e2625ec2f5859b0a4501ae02786eb0082291c035859b12fd01b63478693121901ae02786eb0082291c041897e80cf0c6c18e80670aa60d9a033c68100ca013c01b804100d6019c038806f10ce21fc51286af10da213c3d08d1080cf01ac03384eb009e00dc020801f002601ec488887f0d2601b444e8a2504b2096c148818680f70194389808100ca1c4c03d4081809e1bac020887109c6220a03dc04f06360c741b385a70076013c3758041117a138c469406b8d02013c375804100d601ec35788550e7e020452386931212402c438408180ca1c4c4b4900b110501ee032804f0dd600dc020891112ca21fc3498093148e02b44c887610ec61cfc1728d770fee1f2c421816d1f7a129c459846d09be04b444e8daf0592239a035c04f00820914035896510fe024c41f816304ee239c46785ef044a169c326406b8d020194027803700821abc42788550f421fdc39f8d11202a0b140358893144a2372035c04f0082095451c846d1b5e21b2032c04f025200dc0148041010224dc04480650d221a3c349892b1262240c19282831252106c21a892d10e6024c5bb40658052013c01b8081126e0194035859b126219d42d388bf0516163c49986eb0082291c49d8089084e106c21a86af125624b4439884d0126207c3ff86f1108d01ae0328029009e00dc094892900f622fc2ce8931064a24ac215806a80f700a403d406580520192044c04f005200dc040804106420c6c2a980890d1e153a044c553126e28fc49885711515020e02780410642280a027c029011224d4020804f010602244c4808b0e26084c4c6408b8aa60c8418e865d0d1e094c13540898106013c2a9802900820c8418e857b047e291c135868f1b960872041c04f0aa604a401b80410d0e10cc1308ddb148e085c0d48239128e15844a2404f825200dc0148089009e24c4041842912560c944e240838052020c0278903046e0224498808b025200dc0208389070215ec49b86bf1a5a1a74141808d114e24ac1928929083624b404a87ff094e3dbc6da8701109a0b7417f843b1b6e362c4768597032222fa027c0890116020c094803700821ca411f808f0d7e34b4523808d0d0e2564488897b11660c9411b827d05c6252420d89650d46025404880971306029447d80a7009e058c04c88e6814f244400f8013031602660e58923055e001a027c041025208fc523868712f60c941c08019006e34b40278039013102960ca860b0f35026602080371a5a0e0400c804f174d025e190831d02ed02460458729008200dc0418089011e34b411f8a470d0e25ec48883810032013c0148321063a0f144678161193616b468d8233174d023e38b8129006e00a42bd842901790226045803700520104347823f148e15ec21b85a1014e1c5c044408b8052010449a808b13121c4c4c6808f0d1e084a047c029126a010401b808b13121c4c4c68d2d11620b8c35f8083121e09f4094808d12ae0a744a3841b12c602543ff8f6f094e215c6c687cd12420abc182408d806e2684020408b825200dc2148294810700dc0148041047a1a4c5238083126a26343898989085210dc6c9843310fa251c1ec8b7c81070104349823d148e00dc014857b086e10cc0418717012d020e01b8437005204c443940378052023402080990dd6020c40e89370d7e291c7b38da10d221a4c47689311256240c01b88bf0ae205840a74037811a00a4094804101321bac041881d148e1a4449583210d7e3684498832512521a4c48189371ece23b401b831d0b22169c4998a3f032a3dbc426881f1eee1814321408380821a1c014808d011624dc01b804114e202446dd80ae806f020c014804107120dec1908381006e08fc70b408d810600a4020838706f608fc046849d0d22291c40e81ff019d02361908389010600a401b838106f6010411f8e17011a007c00c801d011e032c052881d1ece01440ea8d8d1a3e3e345d240a58106010400f80131b761a0c0c480a501e2319a065c08f06420e240418029006e0e041bd8041000e08fc70b831f03d2037c06583bd0d0e29c4337862d0d8a0b0c46b408f86420e240418029006e0e041bd8041047e385c04680cd0cb6037c067881d070200640208f6700a204a41c4801f03aa3c7431f90d1011d033e1908389010600a401b838106f60104003823f1c2e023418f868714e219bc31686c5055e1d0c06740df9fea15ca066c3210712020c014803707020dec020823f1c2e023400f8013003a03341e28a47103a1a0c3018189078202948608ba4819b08fc090808c818b25644aa855712a5020e0418041013203340628687035600a4020881d1ece36bc11540c5818a026437580830082291c06f802906360c740328367054a) (ReplayFast.packedGroup 6 0x54c4fc416f808a14747678e4c8267281c3888a0a811733fc2698d04808b01148328bb280d317140f285fe808b01a40228a8d00ce40ec6b94045808a01a40f385fb0a3e019c28e899f215a022c09b89f88117079c2fd851f06ce019c09b808b0c6e2f6a045caf515f21c1c57b406983ca01a203cc637196501a65d9806900ce08c47fe813a80d317ec28e8189176501160e0806702f605bc820808b02be003400b8a9d04d2197c83c8067215a01a47268f6d06de03ac0998a1b008a01e2045c5fb0a1641040bd8067037a355c183808a837b2ecc0bd8309060e17ec285904100ce08bc7be8a23081e39fa0b7cd93133e196428e85fb037a079c5468d570a963b240b7417b82f61a94353813a82f705ec0e0c1e7176506fe38186fd04c6195c35b41bd86f243f20bdcbb30bf61474285904100ce08d40db8ddb011609c409d8d7f046105be1a98421069d022e0b781b71a2621940bd808b144502462038090836b0794784818500463692085c5c5021501960f2806480830e5c02041af8752273a035d09f00d5068633281a081230ed40484195801e06520b1c72102c50586391816083570e546e841a980663b3204fc399013d00be746802e80df0e2c037412784da049a04ac3a10129034e28580d2834f0e8470b41a38d463bda0d0c65f0969067e0338c06833b0d84274412784ea07ba046c08d024d066e7268aa502b902460888f3280cf019c048419995aa27541608aae832b0f0c0ca413786aa39941524091826e02446544189933e06220cac08b0821063e0c78c7a82ef2c240bb8b0a83271184116416d8e4205b20c7c4d318f106262d08234830732ac2698cac82fb2c34585870d159105e67428f2504f104de033813682ef1c1c58641418282001a0b9c9eb18bd05b6393872d15b105964e88165161e1ca45664167821e328a0b2c7230e421c6c56541638e5a1c5456e41618e121c845674147827e43c40a3401f8602007a0afc6ab20dd05760a881e50315053e1bb80068283039c0708c20827b43946b48b090e262b2209dd09d1036359c0af871b15b5019e7b880668273079c28e81791b4a08d2098c1130df61322097c3011ebd019e0978091195202440978bcb025e02440988b7b16f2019a098c091025e32a4097809102622f2a097c1391e422ecc790823f0c760ebc2df85411b6e27947cf87c30aa604bc5e0803906aa332c7568f9d1d0a13046879075106e17dc2d74139826e0ebc31e81e303f61f3c2a3904c826f42245d9413580220cc2094cf1b05a9043e6558edb195902460488c67067204a40878131a0c6139c543412981222e92065c4d308920f3c0cc409181960edc2df820f014238540298017020e02442f8812881972ecc0878339019504ae1ca8ca0821f043c095812f974a081431d823f009e01aa087c5bf025618ec11f810f0aa63bcc08f412b8256319a096c399089e03747c9412b82562ecc0838eaa825718ec5d98129841e205470a8d1f1c3904867b88bb2823f130c5e0410f876e3e7c77d410b82a2079477a85fa82071ac422041018742096c34c86e1094503de089884a81eb0f2c1e8881880bf32bc0d68c86802703c405a8027073a0fd402f84dd1f5a1f540098fa2804300842a840f387be0cc2077ced70dea1f72074c3e30ee5037e25287de81a7170485540cf86ca3992066cf1b065d00be1db873d1c66005c0178107021e02e204cc3a107d6188404c40cb8c7a07ec0f18e79205608c427383070f9e189c1d986cb0e0103160fc81e30b8a3a7a05ec365088902c675f8ef4815f078c05740ad8c7e02b2057cf75150e07e400b8051009a41040838cc0815b08140278efa814f0c643d78d350c0d029605b80b10685027e0738e2c813b1ac4114406d9dae3eaa002c783000a01b2032c15100c9026688881411bd239c202ec06100b9024e1d080950125025e22c83b500f5025637090ee812706fc6454091841e073a047c08108d5004e00989d2811b004c04e408b8026027a02dc01300b5022600987488107004c713408180263de203ec0131bed01ee009838c80e33a9472f400980120dcc3c4816680df1b340e9406d8eb61e0c754406b840a0edc029873d002e0be42e581d5005a18fc68784a908de08cc36581191abd019e0f1874a80cb17144d9405580260f6a027c6a9212901060738e76807f03ac80c40378b8a0752014c0131e3a432c6c64021802606840d38020803f004c72d8d650e01007635583a480331af416f8ddc8027019402786eb006e00a40208013003210cc213843512b21c4c4ae8d2d1716291c3478693174a254c48384db027a36346da8a251236186c46d8165018a2da200cc013006e134400c8429086e0b2c01e88768033004c032804f006e010418d831d0032256449e871312ba2e2c0374019809e1bac01b80410d2210ac5238019007a01ec032401980da0192009c3c700ca04a401b806700d610dc01f801303361c4c4a4832512f5004e0338041006e01ac21b8065009e1bac00f8013003200746968f67148e19c43498071129222a402a890505120b8c09b80f3058a092a038c037009e2e2c020831b063a01be5d284db1b6a0a9431f8bb2807f013c37580410d1e291c01f8071129900fe02780410d1e020c2ce80650e26252401f88ce80d7019c032803700de1074040806b00fa01b643f87131105)))) (q (q (q (ReplayFast.packedGroup 6 0xaa478140bd8d6a02f20b7c1590475059e0ef8fbe8127135c704809282c70e144ee849a82c30424845415f86da06ba0a9c34d0a12146c1f3839f003a3d6478d40d780b2035c1238746827b201c0e98d2b21d504e60138fa30a1a105419940cd873e170c76c80cc81df009c6b9851f03ca05444d58186806b03bc01a41319efa13948828eba806b04c401a411383c61714013851f1ae6044c4f440f39dae0d341af80f28227087c6ae403586be0eb4327840b09b63a9c00680351dc6152c199866306fa38fc26281130dfd04c61b083ad0c9e102c26d834b006a04c4089910d02f104de1af8fba826707e45438017009900be056802e82630eb426d864f081638fc0068def210502de05b876e81df0ecc077835f069503be1af81e1075e136c2058ea7026215147a080ef1c0d04960f1910682171904057410581f2424a080c6db072213f419581010fb20dd484641018722203c1954073848e038403940e98c9a019c325409b813608ea053c1751071022e64b82471841020e1db808280f3006c0ca4065873204f2021c00100ca408c03c818301161b4403c800100ca32ac224804303ae144483081251801010e000806500f22d6c0218511073e01b42fe408b8002019485a807900862d6c036c5c10b8601b203cc0011de60192034c6a90d4a16aa032c00100ce019403c808b00d21bc40538db51e72070c02f8a62814f019c03c810f00020e7c0bd86fd0d92330a045c06700ca01e403486f10306043a034c0671966019604581050de2029c0f1800101d2001c37080671b6a01a40f88a1b1e72400c6a8863715560b3c15b8133157e3b1403240e9800e1b840338db50002010c2e8810f0c6e2e1c07481e70bea28ec68a8c2504b63cba074c39f01d2354408040a7820a1bc4000808b0086042c09b86a7014d04de0bd872102c61c9c0a98b2e82170004021806702c218dc5c380a6820b019c64080af17b5029e1f3816681170004033808b0de2029c6da810509a62dfc67d817f0c6e325c0f18f0f151d041603380a701161bc4087863703c6019c000839f0202001c0858d50814f022c3788001073e019c05384d316fe33ec0bf8637000e325c0ec8138814f000403381e3014d022e000839f00ce33fc04581370cd6029c03481f11436019c0af8f0f193d01a6034810482bf042c00041378732019c0f38007027a327a074c39f0a3e03a462340a78bf6146c1cf866b014e04dc4cf8176814f17ec28d839f0cd605bc053899f02bd05ee59687250e3a2b5c0a98b2a82df0e7c33585fb014e2c4c28d871b133e2c420b3c39f1fae41b20b0cb0b021e04dc38381531611057e384870f161d054e50e899f0a3641b209cc1e302a5043e58690ad1b6a043a09bc17d021f06fc0b240a782c2285456640699b0a08d2000c001014d019600383a1168a2d0c033815303b2318c789846700d2147476e80650a160ee436f84f90cdd04063358a80814f319c033809999022e940b48e8d18e90116776801b034100060228001015e32b2022c101014e026409c86f10002019c003804501da20cc5fb8c011e3a038450540458272040462084530756328c1ca8317000202640538045000e0e8403386f100ca321c7aa874d0f5e16ec3a88d5901fe34d469585c519522d545ac846d04123dfc7ed910f07fa13ac34085f90fda068c6da88031bae404c5f6404596b60e84236823f0de2019c1d8800708ce171403e8c8708ba117c37e8c4101b6282c0788a3d0912091c02285f8814f04046518cab0306026409c86f100ce001c08786d9013e04dc4068c870fe23934398872f1e3a0b0c8638aa515550266000813902be059c0b7823f0de2019c0808b5b00f2029c076845f217a041c5fb82ab05520184007806301323f8c0c68f08814f0e5400383a107563104032845301b6321c7f5874d19520824053416f98da0ec411f8067015e01e42e2807d0a0611c47344167800e059c0af8317027200041ca80af195232ac04f88071a6a3c3410490dc82cf001c00083b1006208fc0b780af02ce075c0ec8c871c9a3f4c6b989c30d8a082c37381bb00b905be03380af00f1057e00080af1945054e3358a8e8273000403380af1965040605780008133117c0768007190e019c706908b0202300478e80e1048e2722000c001176501164138aaa800304e411f804517822eac5ea8067000e07641ca83a1047e01145ed86f109ba02645cd824701c2065c3aa87510f0e38e4000815f174640f46da815282bf0e540cb875100ce2f6c0ec831708a6374c2558059054216dc39b81e31d85026626e809882a703b422f81011391051e3828ffd220d04f60ec8e8282732f545e98bc1047e01145d58007026f076476d407980f232ba085c77313d21b0475b4105a1ca04f4082872b0e322caa082c13d21ca2b5c3888ad2808b01145d9409b81e2137465c80b5049e051a02ec36302be05e2022c0450216041404d80f103ce05442e28d7303ea07dc7a98ef5166e017204dc045021604140f381510b8a35cc0fb8f531e263bd404d813901da38940308b3710c9042e0f3851303723cf46fd81b4820b05bc082839f20e104160b78045020a008c0cd410583ce05bc02281051b662a740c24105808a019c0f3816f046208d46c281b1036e393436281f70336042c373800f0caa196413c8f411a2604140d4813706ce) (ReplayFast.packedGroup 6 0x39204acf711c323e545ed821317ad00a602a814317b207dc0108d6317522e6c5e5802b01be130a010c055013a2f4c01081f717b62f642e58f5d042d008602a802117b2085c02a90d50161008630280551d660e846b98095000e44445d581d91736096c1238bb31d2204940f1801b0022055c0148a69004229bc3078a6c816306c45cd409d80aa2f4c048800700aa07ec5ed809d01622f640a1810d178243545cd40b180aa07ec5ed8b33166e07ac75985c503c62f2c0588b9b01c203245e08eb102262f5c8678bab0a6606b40ec8a89043e287a064c055166e2ccc0f180b117363acc5e5802b09860d640848f57207e14cc5d18bab0fbe184c02c8e4d0eda0dd4858409d8c6a18dc5ec8bd71d663bcc08f8bca81232ecc02ad0c3105a32cc02a846d01221fbc7e790c3105a136c064823f02220ed46548ca303660ea408d90731802358c05a8c4101ba012c0d5812b0e9a0f1c2758d35048241ac297829307f63334263809d087d046e861882d0122046c0648f1d03ae17140e980171e75046e02b8ca28123430c41684db01921a9c377823f02220ed481480910cc6118c0e886c70df23aec80b8649014a0d0c1328551065a32a40f08cb08123430c06483b50235015606486a721860ed402a812908b23dcc36386ff208a00341ce8459076a3dcc11f809107ce3c540dc8e7d066d015602a8129905a32aa02ac82d00aa328a064d0c3133a136c7728463047e04448628091105a04a432480e91b8e154c06484c908160fec1c5846519562d646598ca918820c6401583a90732037409c8ca303660cf476887df079e0f341e4874f0fa63004025832900b63c3c0e34139847e044426d90c5076a384c3f44129a186267408884db0992102c7728447019243144168091047e32ac6598ca90272321c0948cb1072e42bc41490270fcd04a6861899d105a08fc048811109b643140648ee50716118c26483fb081632ac2328c41195200ac09c8185194632cc0948f1b1e4e30042fc81d707320a7c3a68d35203a3adc7d58cae830b32a4659805703660e4419e81bf0fbe371c06e874f1ea217f209cc463071604e46518057032606120f0ccb303c232ba10ecca91882300418c873284370e641cd8cfc841f083c2e588151b1a38020f9c1f30e4a1c6453341fd9c863c74232411b8dfe046c0fe416b9a4e05aa10cc3190b7234ba10bcbc102862eca109c6331a5103ce1af850901e63c6a104cbdb07322f2c0158bc106b22ecc26185530c6e407429980df1eae0d9c3ef87e517362eac3e98739016a079c3b585811ccd07fe5ea8d030286015a0fec2ff00a507de0338bda83e728bc3858a2c82ff1e5c0f9412782fe0e742e3818c817331b45bd406b876e07e40938e8d107601ac0298017017102160428d0283eb05247888fc483e303a400041ef8c7232c207bc1e521463b745ad80f7194502866338e8d014205a40338c7e81430c8c2e883a3014207a6746816883b7144c02d416b83b605aa0e4c38b0b82170c2f386ec834b072450c40a789ba35cc72682f702a2079433480d30a1607a42be80a7034a03b411085e083d3198c2e68ec083c316e431981ae83a3118c363807a839714cc22483970b7218cc36d90af00fe201c3ef883508fe3cfc1a0403384ce09c4019805c836f16e40db41799de605e2042ccdb010a308a0e4cfc1104e18020e3cbfd169a358c3f58f35187d07063c084eb0afd04a61f78128837f32cc6578e05190d06f622484ba83770e642dc81df1a7506e604a8c8a836f18d430a401d86ca0e7426e8fb707ce13ac2828515003a3d3c2f140458cae198c1558044836b016472f8e570e6d06c60868006832b3d4c87d849a81bf40fc1ab80de82fb039c0b940c787623dd428b80c7203d05a663a8169190105ce0ca808c82c338ec05781e31eea2a1c0998641002e041c0be413f873211ea07bc7730a3e009c0f28151027e016e011805b005a058205ec3ef09b602d47d68025150a0d9405e8d1d087a10341f78025016a2a1426d8fad07c20ecc1b28f2920c211141be8e8b0b3203dc37a81728353409c6434085810a32620d1cc7d1f8e319a0d0c39b053d010636d81df011a34a43a983751a8a01020cbcc39032d066e31c89b4832f0e747a3818d0b8e05fa0cacd470081063622f807a811f023c03d418988be01f20c3c639195d06160f285fc82731aac09c40eba10203aa01fd0d9007d00261b480088307079482e4043894e010a035c9d900d505560aa8cc681231184048412784ca049a0bfc3f31395059e6da86fd0d92126a09fc1871dd6062a080c39921f103ae2e281e32042331c76940e58f7e0a9a058cd63016102ce1cd8166811b077c7f8408583b60f3c072810080df13740788d7107d602d411d8023010a04fc701801b05e6023201fc107007e3bc407582a9070602ca030c5c500de07941c1905321f603b485e8061001e05860f28e4d1ae63c240ae89c305ee29da05cc2f90171040e1b183510a7e14d4081866e821305841548f8d0036136408490c501da11640308e9103ea3d0413c83091ff502c62e283a108b203c464183f71bce0f9436f80b082fb3304156883b209e414a02ac0550615016e0118d7302ba093c02d417b870a014a0bcc6410001024e1d083ad08b20d8c049903113b505de7b88baa82eb075c707406f82a20794726807d00de)) (q (ReplayFast.packedGroup 6 0xec0838e33205e000c00380170c8600f40a0821b03f221440268053209a00541c181d701a2012c15087550ea61f046a2805500321b5c16c810d048e327a01ec7570077008474680210076117c1ce808302d100ee010803b00ce031c0b4403b807600f463f403b804213440c783b5007500f600b800720fe31f463c8639008100e66e28020805b309c00ccc23042a308200bc021005a013c00c800700d208fc083902f000602547a09077002a005c4d8402d8042001c0468069047e0064056804f020e000c04a802d028a134401c8cf919fe3084045810d0de233f432080011f5640cc0368365216a10a41df83ed0ece28dc01e89968073008400c8003009e01a40038095011a08fc08386d902f207e40228053009a0de41c2800d002e3c140e7808503ae112401c402d80420064001804f00d2001c04a823f020e40bc184830704f200b47c1409596fe2e0c0328b50811b00840348019009e000c01f8b7f170602045a840698042214400c405599fa38b4681404f804226e400cc021003207a200dc491003500d67468020803f3bbc010401980423c84010863f040a027c22f8035003220546c6812f015100660108035047e081431f804f076e023404f845f0032007c1bf862b1c7a36342a185870b2602a408b8054803f0084102863f0032013c1db809f047e06342e485c7003e0084102863f009e027c11f841d0d62094404a40198042027c22f80190105007e29a82028033008401a8019040a18fc02783b7013e117c1bf862b1b1a357c054806901460a6400f80a7092e10fa053c45f0239007e01084931e86005439e4019804208fc102863f009e0edc0468605013e117c2a980bb014e04ec6c680a9022e16cc00f8d0f0d7201a4249848b04f600640588a9b158e2b645168ab30cee02ca058c27b01621ca42118abd14c22a8c059c6af05ce06443ca884c81632b0450682b3000d0066058871f0e462a545508a5f1576064415a817f003102c6058871b0ce61abc5578199152e41a442640b19532275c5588a2b05ce0b040c8817f1bb902a683d8020814f05940b680a70e4a1c7456940a782da2b543958b28813f008404f81191c66027c010902d02d1027e26f809f0c82010c63d409f831e31ec63c8449000e039c0b98c7e80d30084363823f076e38f437b854300d102760488c70812b00843378e350a7a38f2048c1a318fd0236010826704e20454502406f9b8a05a2034c02108ae281202ac06909e500ee08c8053040a07f201cc0e7090500d67508021806a2ecc5d2803900422f4c26e8091015200ec5d690ad028900ee048802117a6023401c83e717820f1c5ed839500aa2f545d284dd008619045eb835d064e1f6c70d8b3716660fa41ee8c8b0de201bc5cd800701c23fac01d8bab1d0e029c110821f0a6a292c36f81f2812300845e9808d00720f9c5e0805517aa2e9426e80430c822f5c1ae8bdb0de201bc5cd83c707421d7c5d180ed207a36d400380e113c210bc4ca408d976600845e9805507422e9426e8f47000e01bc5cd808d03ae07645d585c5032901be5d2802100de2f4a046cbb3174a00845e984dd00aa001c1d08f47174600e45ed80db17aa2ccc378804302f218c45eb808d0e9a012c1b68395035e2f045e58f1903020d7c0a9408d80aa00845e9817917ae17140f181550072051c5ea8453174a13745ed8b33166e34ac69a8e5d1bae407415080f9179604946ce8a13081e3b4a02acba517b2085c01c8bdb17b216e45d2802117a6001c0ef86350dae04346948b9b01b6023201ccbb302ee00e45cd8055174902362908ba280ab00840b78bd2807300e40908baa807300e45eb806717b200845e981dd176607ec6a68bcb139a2f041ce80070dae02cc07082470eaa1f0416c82a11c160d941f381348073019c5ec8121175606b427a800702d602ca010cba500062f5426984490042019c5ec817d000d00865ed8039004212cc046800680431d544178020807301545ed803907562f641cc8bd709a61bc431b800700ca027c36c8bab101a20245d9883d0fe235640f3872f0b8a02446b78bc103d60d7419485570c2d024608980ee80ab00e45ec809100aa2f02048c0cf17560206032800680ab2f6402a8641176501561918bd90072129c000403997aa00d60018ba48053114c6ea885f1ba500861008006803702046a04003800e008402a83991666039c0018bd903ee006c01a8bcb01223bcc0898bd7175640741088fea803701540018bd90042039c1cc8bc100362eac7f587511ab23b2c5d9805517ae171426d8b33166e078c0aa84c300722f2c1aa83ad08163c7c01980b7002e03aa00dc0551782000c5ec806709b6008472680910052060c68f8209075a102c3ee400380aa17440018bc102860c2a001c00300aa077c01086db01ce02545d9400380aa008426d80031ac62e8c04e82a101ce02343a98d450db60e642278481078e1d543c3882f03be006c3f38bda813b039c04686db016a1d3469587550f82077c16b8edf1d35006e02a8bab1766172c05a8055028607ec5e081d5017a07d40d68bd68007015401080e7011a1d3469587550f8220bc3a881df0db62ccc5988b3517362ecc0a18bc1006a2f2c18c802b012a2eac12382db05b20a8416f809d17b6172c0fd81b503aa2e8c00d8002813b0e6485781bb089a113c22584ef09f6) (ReplayFast.packedGroup 6 0x4dc01040b3800a07ba058c0f7004102be0ed80208137001404d405b80b60082056c005035102a60028186814f4224010406180c20082052c1750041028e854802080bf001402f40a1814a008204fc0050365027600282928133348c0104095a1be0082048cbf7004102367dd802080af00840028056811742f401040858e760082041cf21004101fe711802080e73bc4010406f9fc20082035c005033d0146028802080d30edc0104055800a32c2029c00501d1013e0028ca2809b0014659404b800a32aa024c00516b1011e0028b54808b00145ad4043800a3002020c0050c8d00fe0028cac807b0014633403b800a310201ac207004100c60028cae805f082c010402d800a32a200ec005038500660028c86802f014c0104015820e0082006c3b1004100260188020800b0084016823f005e00847468007002a002462d801719fe037401680031a0a114c00e800502021d34695800c802f00840048cf500560c6400a8c5b005a000c6828453000a00740ac823b1852021c00c4009800a007400b802d0006005400481ad006a3154628802b134e407462687df073e1d3c01d80071fd61bc431b815e80770054628901d0fca1ce4299835b010e07045f54035806a036c00340358042007400b8005001206b40ac802d000608fc01a80b919de00ec1c78399072a33b466884dd04760f9c60d800702ce076412386f1008607240f189c3034a29bc14881c4807700b40018cef08a600343b88753007d00d600e8017000a002480e87df0e9e00fc00b801d000a002480e87df0eda0dac006c0211eea04cc15080c0801300840ac802d000608fc00a8c571a022e1c6788453063200ac004800d071e3d2c26e823b184a016402181c903f2078c74f400d80420564004801518ae00b40018d0108a60034612801980b20312006c159001200b400a8c57047633ec006874d007d0036010801518ae34ac7ba81050265002600a8c57005a021c06e8c25047633ea002c01d02b2005c01680031c62005401a80051a0e315c6808cf1073616e40ee8453063201fc10c84ab0fbe0374612823b003100160108035003a056401680031c6200540d680091a06316467984530056269c80e8cdf0fbe1db401d838f0436011c024823b184e001c1238dd7000a03e40068f82807740743ef874f002a00fc62c4009835a00541cd88630c6616e40ee84f519de31442ef800908a61ec201ac01d02b2005c0168003002a316c6828cf51a16342418c839b03ba13d40208c29047633fc06e819a803b0084016801d1c76327a00ec035003a005c0168003002a00ec64e8c3f1932325464d84530fc100ee0108e3b005900d6010801d005a0e6c01a401d80423b740108017005a000c718823f002a327c61f8c99192a2d4464d8453203a1f7c3f1876d1022078c4e1813301f237d46eb81bd06122ff46b88c96802f0084016803b015e008400b801d006a00b201dc021002e00740168641006b38ec64e40178076007401a8b8f002e00f40034017804207e41b2802d047e005400b403d803a00d467e8065007900ee010801d005a00ec0858d0a8077008400e802d002a00ec0858c58807700b40018e31003a00ec18c803d000e076406d803517122e3466f8395212206ac7f5812b0e9a1d4434084f11a6a03fc71c82411efe14dc1ff83fd0ca61fb43fd8edb07ae01646ea90d700e602ac7ee403b80420074016810b19e50076016823f0736050c01d8373063233440228c9503ba012c69f801d18361154418404b80760c6467a8045192a077400a8c51073633b406e804b0eaa20bc3f34045805a050c70c8cd080770084016803d000638c400a803b008a013471d8c3e809b00840168143009a38ec646404d87360d940268e7b1a7e327c5fe85b9072612aa026c453073601341f79061099a13ac64f8c97222a176a026c02108a600ac1cd801502e207e470c8c9f17fa16e425580590fe6075c07c817b1d3d0116010802d1c76325201dc02d02860e6c01e801503ba00ec6288cf519a216e425583652192306c6fc874d008a33b201dc1dd005a050c1cd803d047e005401d829f0eaa1d3441780410b7212ac8598c4d003a314a020c021002a0a7c3a8874d0056316c02c90d70d0a1cdc15085b702923bf201dc1dd005a050c01e80150082316c6708c2908a634fc67f80dd09a600ea020c1dd02b200b40a1839b002a16e40208c11189a08ec3428cd90e9a011606e804a808316e41cd801500822fac8308d3f09d6314c81288290bb501061cd802d047e005434288290e9a00740a7804a807b008401680031c6208fc00a8c551a0a33bc18c803503fe340c66d839b0b7238ec64c81dd007a00fe7aa8006807b000c3aa874d105e1ebc00e844f19f100ee36a8482806b0084085802d806a008400a806b02d1005e26e839d07ce3edc19885050a2a0034008875d00a241dc0b14015802a005c0168067013a0734010402d804200540038017007602640018107137240bc3f78141007a190c0fc8851209a075c02587531a8a01540168143021a338201ec021002a058404c403b804200f400a803b020e31c400b803f07620624048403f804200ec0838168807b008400a803b020e0284638403b9c1a00ec0378020807700840038003007e214404a4015807643fc010803b020e04cc00a401999f6407467640158042))) (q (q (ReplayFast.packedGroup 5 0x74c12282a100ee39ac3ac400b809e00040218013009600f4001803f008a08fc1cf800b0a220d947d5806d06660f1c00884d3025a04fc0eb813c8017004c025800100860164002804d0062005c0eb801b005a0c64015901d0fbe1db400585c500e1006e00b81d7009e0e7c0028013017600f40018045047e00341af80b7012a1024066808f0a4e180200bc04f0062004c0258399000a02ec026803d000600fc00080431d3237543a680f91a6a4074016800d06be01fc09880948027013c022823f073a004c02a8017001a006c284851b01121994079401b802e06040274017809e00f4001803f08a6004c02a80170062006c000804301aa0164002804d005a0c64015901d0fbe1d3c3b6800b053e02fc061836d01f603f41508f39029200140268031007a00b480e87e5107a0274001803f0756000402180470092006402f801d0e8a052c05581ed006e186426e90cf0962291200dc04f00260154022823f03ae006c016800d00fa06742e2807d1d7a01aa00dc1d7002601540008043007a0354001803f08a60164002804d063200ac00b8031203a1f7c3b6800b018605241508f84802f408c0274013809e00f4001803f08a60014026839b001e077400c8013005a1f8481b80308027143c027400f8736001402685b9007a000c01f8001008612ac6ea81a1063203e43aa802d107a01fc0f581b6800b013c01e8003007e00040218045047e019c02a80050096004c1cd800f004200ea007c39d00d2022c076845f032e049c0c6800f00c60cdc25185c70035001603380550002010c01e8003007e0e5c002803b0042004e0338055014a02b2002c03d00d2005400b4001800a00f400980830002004c04d8363011a0fec042804b000600fc224804d0a5e002400684d30de2008c25c40018052013c02b8631000200f2014c0132176026402a8635009900060018000804b02a40598d06804707ac02840138026015c0278023014e0016002802c8047001401683ef004a0034004835f012a0cd46a98050802700f400280c11dc200b2002c03d0046004c0148003000a013c1f790ff099a053c02980bd00060ce47188007002600ac025803f00aa01340e58030800b3a240028b6d16de02ba011c01300520c8c02b80c10a26008c0ae8e4d03ca08f4552805b20b6197c0398182802700a400980b5009d004e0408012816b03c4014802300060ce4191805701820fac26e80b515a243040918f450faa3eb40d380791d1e034a060c003000900a611d80288103090c11e820c8053000c0258019010200fa00bcfaf002d00860148020812f025c01040bd841e0082002c00503e102e6002821c816f) (ReplayFast.packedGroup 4 0x2e406185b71d49001e005803b000a015c0008043072a002404f802d007a000c01f8453005601640438067009a011c02483170e9a1d446958d350d0a03fc05c8d59017e41ac7f385bb0ed60ca407d80fd07fa14dc34080f5029a1cd4003815b0156035a004c01f001600ec007803f000a015c033804d075600340008043010e0e841ca831700120a7c01c80f90fe616dc03d845d03063c3c00c4009800a015c0008043001600ec007803f007a13742298009001a016404383a1072a019c0268045062e08fc3a687511a5643246ac80bf018616dc07c82a100f6117422d8e4d005e00d400c80a11d9600c4019808500ba040c29f86b50a6a3e62007c00d000a015c1d08067047e000c04b8093003e1394051400b800a015c22f800b001a01f2005c00500ae019c0008043007a000c00a8091011603b401f870500f21374043899a800b013c01e800b007600143ab804a800b00f4001803f000a0154003806501620062002c005009a00040d8804280170014026803d000600fc000804308a6004c02580d9001601541cb800f0062010401287e109a61bc410a802d021e201c03788992165003e0058055001e013c002801306ca012c0058055072e01342dc803d000600fc1d580010086011411f81d7015a009c81a8519078e173c06c81510316)) (q (ReplayFast.packedGroup 2 0x10c003804b01c600f4001803f0012027c0654009807a00140008043000e012c07183cf007203e400a803b00b23abc03a8e36800f001402b83950002010c022800b0012027c016802b007a000c01f8007053e075c00687d1065213ac78780610031003601d8453005a00040218059000a021c1ca8d2b0d0a) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28683 : (runProg 6 (evenMask 217) (s28683,get4 s28683 0) p28683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h64 h68 h70 h85 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28683 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,Z5182,Z1182,Z1182⟩,⟨(R Z2193 u44 44),(R (R (R Z7230 u24 24) u40 40) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z2804⟩,⟨⟨Z504,Z4116,Z504,Z504⟩,⟨(R u27 Z1397 27),Z5493,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2354,(R (R (R Z7466 u16 16) u40 40) u104 104),Z2354,Z2354⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z4424,(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨(R u91 Z1598 91),Z5812,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2565,(R (R Z7808 u40 40) u104 104),Z2565,Z2565⟩,(R Z3260 u128 128)⟩,⟨⟨Z929,Z4696,Z929,Z929⟩,⟨(R u101 Z1894 101),(R (R Z6610 u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2672,Z3488⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1236,Z5323,Z1236,Z1236⟩,⟨(R u108 Z2257 108),(R (R Z7266 u40 40) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z2845⟩,⟨⟨(R u91 Z555 91),Z4188,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z5581,Z1447,Z1447⟩,⟨Z2379,(R (R (R (R Z7635 u24 24) u40 40) u94 94) u104 104),Z2379,Z2379⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z773,Z4500,Z773,Z773⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5860,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2587,(R u64 Z3278 64)⟩,⟨⟨(R u91 Z977 91),Z5072,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1939 101),(R Z7058 u7 7),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2688,Z3564⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3833,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5394,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2273 108),(R (R (R Z7335 u24 24) u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z2898⟩,⟨⟨(R Z642 u5 5),Z4276,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1510,Z5705,Z1510,Z1510⟩,⟨Z2420,(R (R (R Z7697 u40 40) u94 94) u104 104),Z2420,Z2420⟩,(R u121 Z3136 121)⟩,⟨⟨Z826,Z4564,Z826,Z826⟩,⟨Z1791,(R (R Z6308 u16 16) u94 94),Z1791,Z1791⟩,Z2626,Z3339⟩,⟨⟨Z1037,Z5100,Z1037,Z1037⟩,⟨(R u121 Z2102 121),(R (R (R Z7129 u7 7) u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u101 Z2732 101),Z3603⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z5413,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z7401 u16 16),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u6 Z688 6),Z4348,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u27 Z1558 27),Z5757,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R (R Z7746 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3201⟩,⟨⟨Z898,Z4628,Z898,Z898⟩,⟨Z1847,(R Z6493 u94 94),Z1847,Z1847⟩,Z2654,Z3432⟩,⟨⟨(R u85 Z1122 85),Z5156,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2147 108),(R Z7167 u7 7),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z2777,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3745,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1187 85),Z5188,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2198 108),(R Z7242 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2811⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,⟨(R u27 Z1401 27),Z5499,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,(R Z7512 u94 94),Z2365,Z2365⟩,(R u121 Z2974 121)⟩,⟨⟨Z754,Z4440,Z754,Z754⟩,⟨Z1649,Z5847,Z1649,Z1649⟩,⟨Z2573,(R (R Z7813 u40 40) u104 104),Z2573,Z2573⟩,(R u64 Z3266 64)⟩,⟨⟨Z933,Z4712,Z933,Z933⟩,⟨(R u101 Z1899 101),(R (R Z6617 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2676,Z3496⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z1245,Z5361,Z1245,Z1245⟩,⟨(R u108 Z2261 108),(R (R Z7270 u40 40) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z2855⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨(R u85 Z1487 85),Z5637,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2383,(R (R (R Z7652 u24 24) u40 40) u104 104),Z2383,Z2383⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z804,Z4516,Z804,Z804⟩,⟨(R Z1735 u2 2),Z5869,(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2591,(R u64 Z3282 64)⟩,⟨⟨Z985,Z5079,Z985,Z985⟩,⟨(R u37 Z1970 37),(R Z7085 u7 7),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2693,Z3570⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),Z3841,(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨Z1329,Z5400,Z1329,Z1329⟩,⟨(R u37 Z2278 37),(R Z7347 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4292,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1514,Z5734,Z1514,Z1514⟩,⟨Z2431,(R (R (R Z7708 u40 40) u94 94) u104 104),Z2431,Z2431⟩,(R u121 Z3143 121)⟩,⟨⟨Z830,Z4580,Z830,Z830⟩,⟨Z1808,(R Z6354 u24 24),Z1808,Z1808⟩,Z2641,Z3353⟩,⟨⟨(R Z1041 u68 68),Z5126,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2122,(R Z7135 u7 7),Z2122,Z2122⟩,(R u101 Z2740 101),Z3616⟩⟩,⟨⟨⟨Z462,Z4056,Z462,Z462⟩,⟨(R u91 Z1382 91),Z5418,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R (R Z7434 u16 16) u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z694 u16 16),Z4364,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1565 27),Z5773,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z7763,Z2537,Z2537⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z908 u2 2),Z4648,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 Z1874 37),(R Z6512 u94 94),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2658,Z3439⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z5163,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u108 Z2155 108),Z7179,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2784,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z2222,(R (R Z7249 u40 40) u104 104),Z2222,Z2222⟩,Z2827⟩,⟨⟨(R u27 Z518 27),Z4156,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z5506,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2369,Z7526,Z2369,Z2369⟩,(R u121 Z2978 121)⟩,⟨⟨Z759,Z4460,Z759,Z759⟩,⟨(R (R Z1656 u94 94) u128 128),Z5851,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2579,(R u64 Z3270 64)⟩,⟨⟨(R u27 Z941 27),Z4728,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1910 37),(R (R Z6622 u40 40) u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2680,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1251 u72 72),Z5373,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2265 108),Z7287,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z2859⟩,⟨⟨(R u108 Z598 108),Z4240,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1502,Z5660,Z1502,Z1502⟩,⟨Z2392,(R (R (R Z7664 u24 24) u40 40) u104 104),Z2392,Z2392⟩,(R u108 Z3092 108)⟩,⟨⟨Z810,Z4532,Z810,Z810⟩,⟨Z1760,(R (R (R Z6137 u7 7) u40 40) u104 104),Z1760,Z1760⟩,Z2598,(R u64 Z3288 64)⟩,⟨⟨Z1016,Z5084,Z1016,Z1016⟩,⟨(R u101 Z1997 101),(R (R Z7108 u7 7) u24 24),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2697,Z3577⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3861,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1348,Z5405,Z1348,Z1348⟩,⟨(R u37 Z2290 37),(R (R Z7362 u40 40) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z670 u69 69),Z4308,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1518,Z5739,Z1518,Z1518⟩,⟨Z2435,(R (R Z7733 u40 40) u104 104),Z2435,Z2435⟩,Z3158⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4596,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1815,(R (R Z6372 u40 40) u104 104),Z1815,Z1815⟩,Z2646,Z3375⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5132,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2137,(R Z7143 u7 7),Z2137,Z2137⟩,Z2753,Z3632⟩⟩,⟨⟨⟨Z478,Z4072,Z478,Z478⟩,⟨(R u91 Z1388 91),Z5451,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R (R Z7445 u16 16) u40 40) u104 104),Z2339,Z2339⟩,Z2946⟩,⟨⟨Z710,Z4388,Z710,Z710⟩,⟨(R u91 Z1584 91),Z5779,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2551,(R (R Z7772 u40 40) u104 104),Z2551,Z2551⟩,(R u64 Z3219 64)⟩,⟨⟨Z914,Z4664,Z914,Z914⟩,⟨(R u37 Z1880 37),Z6548,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2662,Z3446⟩,⟨⟨(R (R (R Z1172 u7 7) u21 21) u24 24),Z5171,(R (R (R Z1172 u7 7) u21 21) u24 24),(R (R (R Z1172 u7 7) u21 21) u24 24)⟩,⟨(R u108 Z2159 108),(R (R Z7191 u16 16) u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z2795,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1229,Z5314,Z1229,Z1229⟩,⟨(R u108 Z2253 108),Z7254,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z2832⟩,⟨⟨(R u91 Z546 91),Z4175,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1426 91),Z5539,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R (R Z7541 u40 40) u104 104),Z2374,Z2374⟩,(R u121 Z2982 121)⟩,⟨⟨Z765,Z4476,Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5855,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2583,(R u64 Z3274 64)⟩,⟨⟨(R u91 Z967 91),Z5053,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u6 Z1914 6) 37),(R (R Z7042 u7 7) u94 94),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,Z2684,Z3539⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3822,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5378,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z7299 u16 16) u40 40) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u64 Z2870 64)⟩,⟨⟨(R Z612 u68 68),Z4256,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1506,Z5695,Z1506,Z1506⟩,⟨Z2403,(R (R (R Z7689 u40 40) u94 94) u104 104),Z2403,Z2403⟩,Z3105⟩,⟨⟨Z819,Z4548,Z819,Z819⟩,⟨Z1765,(R (R Z6202 u40 40) u104 104),Z1765,Z1765⟩,Z2616,Z3326⟩,⟨⟨Z1028,Z5093,Z1028,Z1028⟩,⟨(R Z2009 u104 104),(R (R (R (R Z7120 u7 7) u40 40) u94 94) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u37 Z2703 37),Z3591⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3866,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1356 u94 94),Z5409,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2304 101),(R (R Z7374 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z678,Z4328,Z678,Z678⟩,⟨Z1525,Z5750,Z1525,Z1525⟩,⟨Z2465,(R (R Z7742 u40 40) u104 104),Z2465,Z2465⟩,(R u64 Z3174 64)⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u4 Z1822 4),(R (R (R Z6463 u24 24) u40 40) u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2650,Z3412⟩,⟨⟨(R u6 Z1112 6),Z5151,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R Z2141 u44 44),(R (R (R Z7149 u7 7) u40 40) u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z2771,Z3639⟩⟩,⟨⟨⟨Z488,Z4096,Z488,Z488⟩,⟨(R u91 Z1393 91),Z5487,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R (R (R Z7462 u16 16) u40 40) u104 104),Z2348,Z2348⟩,(R u57 Z2950 57)⟩,⟨⟨Z724,Z4408,Z724,Z724⟩,⟨(R u91 Z1591 91),Z5785,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R (R Z7803 u40 40) u104 104),Z2558,Z2558⟩,Z3253⟩,⟨⟨Z924,Z4680,Z924,Z924⟩,⟨(R u101 Z1889 101),(R (R Z6570 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2666,Z3460⟩,⟨⟨(R u85 Z1177 85),Z5177,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2168,(R Z7198 u16 16),Z2168,Z2168⟩,Z2800,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1183,Z5183,Z1183,Z1183⟩,⟨(R Z2194 u44 44),(R Z7232 u24 24),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z2805⟩,⟨⟨Z506,Z4120,Z506,Z506⟩,⟨(R u27 Z1398 27),Z5494,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2355,(R Z7475 u16 16),Z2355,Z2355⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4428,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1606,Z5829,Z1606,Z1606⟩,⟨Z2568,(R (R Z7809 u40 40) u104 104),Z2568,Z2568⟩,(R Z3262 u128 128)⟩,⟨⟨Z930,Z4700,Z930,Z930⟩,⟨(R u101 Z1895 101),(R (R Z6612 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2673,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1238,Z5324,Z1238,Z1238⟩,⟨(R u108 Z2258 108),(R (R Z7267 u40 40) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z2850⟩,⟨⟨(R u91 Z557 91),Z4192,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),Z5582,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,(R (R (R Z7644 u24 24) u40 40) u104 104),Z2380,Z2380⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z774,Z4504,Z774,Z774⟩,⟨Z1712,Z5861,Z1712,Z1712⟩,Z2588,(R u64 Z3279 64)⟩,⟨⟨(R u91 Z979 91),Z5073,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R (R Z7060 u7 7) u40 40) u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,Z2690,Z3566⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3835,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5397,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2274 108),(R Z7337 u24 24),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4280,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1511,Z5710,Z1511,Z1511⟩,⟨Z2427,(R Z7701 u94 94),Z2427,Z2427⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z827 u72 72),Z4568,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1797,(R (R (R Z6318 u16 16) u40 40) u104 104),Z1797,Z1797⟩,Z2627,Z3341⟩,⟨⟨(R Z1038 u68 68),Z5106,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2106 121),(R Z7132 u7 7),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u101 Z2734 101),Z3613⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z5414,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z7403 u16 16) u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u6 Z689 6),Z4352,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u27 Z1559 27),Z5758,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z7755,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3205 u128 128)⟩,⟨⟨Z901,Z4636,Z901,Z901⟩,⟨(R u108 Z1852 108),(R Z6496 u94 94),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2655,Z3433⟩,⟨⟨(R u85 Z1125 85),Z5158,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2148,(R Z7168 u7 7),Z2148,Z2148⟩,Z2778,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3746,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u85 Z1188 85),Z5189,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2201 108),(R Z7244 u94 94),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z2813⟩,⟨⟨Z510,Z4144,Z510,Z510⟩,⟨(R u27 Z1403 27),Z5500,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2366,(R (R (R Z7514 u40 40) u94 94) u104 104),Z2366,Z2366⟩,(R u121 Z2975 121)⟩,⟨⟨Z755,Z4444,Z755,Z755⟩,⟨(R Z1653 u94 94),Z5848,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2574,(R (R Z7815 u40 40) u104 104),Z2574,Z2574⟩,(R u64 Z3267 64)⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨(R u101 Z1901 101),(R (R Z6618 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2677,Z3508⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3811,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1248 u72 72),Z5370,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2262 108),Z7279,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z2856⟩,⟨⟨(R u4 Z579 4),Z4220,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u85 Z1493 85),Z5649,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2385,(R (R (R Z7661 u24 24) u40 40) u104 104),Z2385,Z2385⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z806,Z4520,Z806,Z806⟩,⟨(R Z1737 u2 2),Z5870,(R Z1737 u2 2),(R Z1737 u2 2)⟩,Z2592,(R u64 Z3283 64)⟩,⟨⟨Z989,Z5081,Z989,Z989⟩,⟨(R u37 Z1972 37),(R (R (R Z7087 u7 7) u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2694,Z3572⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3854,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨Z1330,Z5402,Z1330,Z1330⟩,⟨(R u37 Z2281 37),(R Z7350 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4296,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1515,Z5735,Z1515,Z1515⟩,⟨Z2432,(R (R (R Z7709 u40 40) u94 94) u104 104),Z2432,Z2432⟩,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z833 1),Z4584,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1812,(R Z6358 u94 94),Z1812,Z1812⟩,Z2642,Z3359⟩,⟨⟨(R u85 Z1070 85),Z5128,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2126,(R (R (R Z7137 u7 7) u40 40) u104 104),Z2126,Z2126⟩,(R u101 (R u85 Z2742 85) 101),Z3618⟩⟩,⟨⟨⟨Z471,Z4060,Z471,Z471⟩,⟨(R u91 Z1383 91),Z5436,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R (R (R (R Z7436 u16 16) u40 40) u94 94) u104 104),Z2325,Z2325⟩,(R u121 Z2943 121)⟩,⟨⟨Z698,Z4368,Z698,Z698⟩,⟨(R u27 Z1566 27),Z5774,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z7764,Z2541,Z2541⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z909 u2 2),Z4652,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u37 Z1875 37),Z6536,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2659,Z3441⟩,⟨⟨Z1148,Z5164,Z1148,Z1148⟩,⟨(R u108 Z2156 108),(R (R Z7180 u40 40) u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2790,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,Z5214,Z1194,Z1194⟩,⟨(R u108 Z2250 108),Z7251,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z2829⟩,⟨⟨(R u27 Z522 27),Z4160,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),Z5507,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2370,Z7528,Z2370,Z2370⟩,(R u121 Z2979 121)⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨(R Z1657 u128 128),Z5852,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2580,(R u64 Z3271 64)⟩,⟨⟨(R u27 Z945 27),Z4732,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1911 37),(R (R Z6624 u40 40) u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2681,Z3515⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1252 u72 72),Z5375,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2266 108),Z7288,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z2860⟩,⟨⟨Z603,Z4244,Z603,Z603⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨Z2395,(R (R (R Z7665 u24 24) u40 40) u104 104),Z2395,Z2395⟩,(R u108 Z3094 108)⟩,⟨⟨Z813,Z4536,Z813,Z813⟩,⟨Z1761,(R (R (R Z6138 u7 7) u40 40) u104 104),Z1761,Z1761⟩,Z2600,Z3317⟩,⟨⟨Z1019,Z5085,Z1019,Z1019⟩,⟨(R u101 Z1998 101),(R (R (R (R Z7110 u7 7) u24 24) u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2698,Z3578⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3862,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1353,Z5406,Z1353,Z1353⟩,⟨(R u37 Z2291 37),(R (R Z7371 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z671,Z4312,Z671,Z671⟩,⟨Z1519,Z5747,Z1519,Z1519⟩,⟨(R u64 Z2438 64),Z7735,(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 Z3160 64)⟩,⟨⟨(R u65 Z866 65),Z4600,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,(R Z6454 u24 24),Z1817,Z1817⟩,Z2647,Z3376⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5135,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2138 u44 44),(R (R (R Z7146 u7 7) u40 40) u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2764,Z3633⟩⟩,⟨⟨⟨(R Z480 u2 2),Z4080,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1389 91),Z5466,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R Z7449 u16 16),Z2341,Z2341⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4392,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u91 Z1585 91),Z5780,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2553,(R (R Z7773 u40 40) u104 104),Z2553,Z2553⟩,(R u64 Z3220 64)⟩,⟨⟨Z918,Z4668,Z918,Z918⟩,⟨(R u37 Z1883 37),Z6554,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2663,Z3447⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z5174,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z2160,(R Z7192 u16 16),Z2160,Z2160⟩,Z2796,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1231,Z5320,Z1231,Z1231⟩,⟨(R u108 Z2254 108),(R (R Z7257 u40 40) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z2837⟩,⟨⟨(R u91 Z548 91),Z4176,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),Z5540,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,(R (R Z7542 u40 40) u104 104),Z2376,Z2376⟩,Z2998⟩,⟨⟨Z770,Z4480,Z770,Z770⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5856,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2584,(R u64 Z3275 64)⟩,⟨⟨(R u91 Z970 91),Z5065,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R (R (R Z7045 u7 7) u40 40) u104 104),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,Z2685,Z3540⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3823,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5379,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2270 108),(R Z7301 u16 16),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2886⟩,⟨⟨Z618,Z4260,Z618,Z618⟩,⟨Z1507,Z5702,Z1507,Z1507⟩,⟨Z2406,(R Z7691 u94 94),Z2406,Z2406⟩,(R u57 Z3106 57)⟩,⟨⟨Z822,Z4552,Z822,Z822⟩,⟨Z1773,(R Z6252 u94 94),Z1773,Z1773⟩,Z2619,Z3327⟩,⟨⟨Z1030,Z5095,Z1030,Z1030⟩,⟨(R u57 Z2067 57),(R (R Z7122 u7 7) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u37 Z2712 37),Z3593⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1358 u94 94),Z5410,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2307 101),(R (R Z7375 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u6 Z679 6),Z4336,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1526,Z5751,Z1526,Z1526⟩,⟨(R u108 Z2468 108),(R (R Z7743 u40 40) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3178⟩,⟨⟨Z887,Z4616,Z887,Z887⟩,⟨(R u4 Z1828 4),(R (R (R Z6464 u24 24) u40 40) u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2651,Z3413⟩,⟨⟨Z1113,Z5153,Z1113,Z1113⟩,⟨(R Z2143 u44 44),(R (R (R Z7150 u7 7) u40 40) u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z2774,Z3641⟩⟩,⟨⟨⟨Z497,Z4100,Z497,Z497⟩,⟨Z1394,Z5489,Z1394,Z1394⟩,⟨Z2350,(R (R (R Z7463 u16 16) u40 40) u104 104),Z2350,Z2350⟩,(R u57 Z2951 57)⟩,⟨⟨Z737,Z4412,Z737,Z737⟩,⟨(R u91 Z1592 91),Z5786,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2559,(R (R Z7804 u40 40) u104 104),Z2559,Z2559⟩,Z3257⟩,⟨⟨Z925,Z4684,Z925,Z925⟩,⟨(R u101 Z1890 101),(R (R Z6572 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2667,Z3464⟩,⟨⟨(R u85 Z1178 85),Z5179,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,Z7205,Z2170,Z2170⟩,Z2801,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,Z5184,Z1184,Z1184⟩,⟨(R Z2195 u44 44),(R Z7238 u94 94),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z2806⟩,⟨⟨Z507,Z4128,Z507,Z507⟩,⟨(R u27 Z1399 27),Z5495,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2358,(R Z7502 u24 24),Z2358,Z2358⟩,(R u57 Z2956 57)⟩,⟨⟨Z751,Z4432,Z751,Z751⟩,⟨(R (R Z1627 u16 16) u24 24),Z5832,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2570,(R (R Z7810 u40 40) u104 104),Z2570,Z2570⟩,Z3263⟩,⟨⟨Z931,Z4704,Z931,Z931⟩,⟨(R u101 Z1896 101),(R (R Z6614 u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2674,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3792,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1240,Z5334,Z1240,Z1240⟩,⟨(R u108 Z2259 108),(R (R Z7268 u40 40) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z2853⟩,⟨⟨(R u91 Z558 91),Z4204,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z5610,Z1470,Z1470⟩,⟨Z2381,(R Z7648 u24 24),Z2381,Z2381⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z775,Z4508,Z775,Z775⟩,⟨Z1726,Z5863,Z1726,Z1726⟩,Z2589,(R u64 Z3280 64)⟩,⟨⟨(R u91 Z980 91),Z5076,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,(R (R (R (R Z7074 u7 7) u16 16) u40 40) u104 104),Z1958,Z1958⟩,Z2691,Z3568⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3839,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1307,Z5398,Z1307,Z1307⟩,⟨(R u108 Z2275 108),(R Z7343 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z2907 u128 128)⟩,⟨⟨Z647,Z4284,Z647,Z647⟩,⟨Z1512,Z5716,Z1512,Z1512⟩,⟨Z2429,(R (R (R Z7706 u40 40) u94 94) u104 104),Z2429,Z2429⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z828 u72 72),Z4572,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1799,(R (R (R Z6320 u16 16) u40 40) u104 104),Z1799,Z1799⟩,Z2632,Z3351⟩,⟨⟨(R Z1039 u68 68),Z5111,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2112,(R Z7133 u7 7),Z2112,Z2112⟩,(R u101 (R u85 Z2736 85) 101),Z3614⟩⟩,⟨⟨⟨Z455,Z3891,Z455,Z455⟩,⟨(R u91 Z1380 91),Z5416,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R (R Z7424 u16 16) u24 24),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z690,Z4356,Z690,Z690⟩,⟨(R u27 Z1560 27),Z5770,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7756,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z904 u2 2),Z4640,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u108 Z1858 108),(R (R (R Z6502 u40 40) u94 94) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2656,Z3434⟩,⟨⟨(R u85 Z1128 85),Z5161,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2150,(R Z7177 u94 94),Z2150,Z2150⟩,Z2779,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1189 85),Z5190,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2203 108),(R Z7245 u94 94),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z2815⟩,⟨⟨Z511,Z4148,Z511,Z511⟩,⟨(R u27 Z1404 27),Z5503,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,(R (R Z7523 u40 40) u104 104),Z2367,Z2367⟩,(R u121 Z2976 121)⟩,⟨⟨Z757,Z4448,Z757,Z757⟩,⟨(R (R Z1654 u94 94) u128 128),Z5849,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2577,Z7849,Z2577,Z2577⟩,(R u64 Z3268 64)⟩,⟨⟨Z935,Z4720,Z935,Z935⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6619 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2678,Z3509⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1249,Z5371,Z1249,Z1249⟩,⟨(R u108 Z2263 108),Z7280,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z2857⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4228,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1496 u94 94),Z5651,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2388,(R (R (R Z7662 u24 24) u40 40) u104 104),Z2388,Z2388⟩,Z3052⟩,⟨⟨Z807,Z4524,Z807,Z807⟩,⟨Z1755,Z5871,Z1755,Z1755⟩,Z2593,(R u64 Z3284 64)⟩,⟨⟨(R u4 Z1005 4),Z5082,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1995 101),(R Z7091 u7 7),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2695,Z3574⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3858,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1331,Z5403,Z1331,Z1331⟩,⟨(R u37 Z2284 37),(R (R Z7354 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4300,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1516,Z5736,Z1516,Z1516⟩,⟨Z2433,(R (R (R Z7710 u40 40) u94 94) u104 104),Z2433,Z2433⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z852 u21 21),Z4588,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1813,(R (R Z6369 u40 40) u104 104),Z1813,Z1813⟩,Z2644,Z3372⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5129,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2134,(R Z7140 u7 7),Z2134,Z2134⟩,(R u101 (R u85 Z2745 85) 101),Z3619⟩⟩,⟨⟨⟨Z472,Z4064,Z472,Z472⟩,⟨(R u91 Z1384 91),Z5438,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R (R Z7438 u16 16) u94 94),Z2329,Z2329⟩,(R u121 Z2944 121)⟩,⟨⟨Z701,Z4380,Z701,Z701⟩,⟨(R u27 Z1570 27),Z5775,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2544,(R (R Z7770 u40 40) u104 104),Z2544,Z2544⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z911,Z4656,Z911,Z911⟩,⟨(R u37 Z1876 37),(R (R Z6538 u40 40) u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2660,Z3443⟩,⟨⟨(R (R (R Z1169 u7 7) u21 21) u24 24),Z5165,(R (R (R Z1169 u7 7) u21 21) u24 24),(R (R (R Z1169 u7 7) u21 21) u24 24)⟩,⟨(R u108 Z2157 108),Z7182,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2792,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,Z5215,Z1199,Z1199⟩,⟨(R u108 Z2251 108),Z7252,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z2830⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z5529,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,(R (R Z7531 u40 40) u104 104),Z2371,Z2371⟩,(R u121 Z2980 121)⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨(R (R Z1658 u94 94) u128 128),Z5853,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2581,(R u64 Z3272 64)⟩,⟨⟨(R u27 Z954 27),Z4920,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u6 Z1912 6) 37),Z6696,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,Z2682,Z3536⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1253 u72 72),Z5376,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2267 108),(R (R Z7296 u16 16) u94 94),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u64 Z2861 64)⟩,⟨⟨(R u108 Z604 108),Z4248,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1504,Z5669,Z1504,Z1504⟩,⟨Z2398,(R Z7683 u24 24),Z2398,Z2398⟩,(R u108 Z3098 108)⟩,⟨⟨Z815,Z4540,Z815,Z815⟩,⟨Z1762,(R (R (R Z6139 u7 7) u40 40) u104 104),Z1762,Z1762⟩,Z2606,Z3319⟩,⟨⟨Z1022,Z5086,Z1022,Z1022⟩,⟨(R u101 Z1999 101),(R (R Z7114 u7 7) u24 24),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2699,Z3579⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3863,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1354 u94 94),Z5407,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2294 37),(R (R Z7372 u40 40) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u6 Z676 6),Z4320,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1520,Z5748,Z1520,Z1520⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z7737,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4604,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1818,(R (R (R Z6461 u24 24) u40 40) u104 104),Z1818,Z1818⟩,Z2648,Z3378⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5144,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2139 u44 44),(R (R (R Z7147 u7 7) u40 40) u104 104),(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z2766,Z3635⟩⟩,⟨⟨⟨(R Z481 u2 2),Z4084,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1390 91),Z5470,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R (R (R Z7453 u16 16) u40 40) u104 104),Z2342,Z2342⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4396,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u91 Z1586 91),Z5783,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,(R (R Z7774 u40 40) u104 104),Z2554,Z2554⟩,Z3251⟩,⟨⟨Z920,Z4672,Z920,Z920⟩,⟨(R u37 Z1885 37),Z6556,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2664,Z3449⟩,⟨⟨(R u85 Z1175 85),Z5175,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2161,(R (R (R Z7194 u16 16) u40 40) u104 104),Z2161,Z2161⟩,Z2797,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1232,Z5321,Z1232,Z1232⟩,⟨(R u108 Z2255 108),Z7259,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z2839⟩,⟨⟨(R u91 Z550 91),Z4180,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),Z5548,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,(R (R Z7543 u40 40) u104 104),Z2377,Z2377⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z771,Z4488,Z771,Z771⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5857,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2585,(R u64 Z3276 64)⟩,⟨⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1936 101),(R Z7049 u7 7),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2686,Z3542⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3824,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5380,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2271 108),(R Z7303 u16 16),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2889⟩,⟨⟨Z621,Z4264,Z621,Z621⟩,⟨Z1508,Z5703,Z1508,Z1508⟩,⟨Z2414,(R Z7693 u94 94),Z2414,Z2414⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z824 u72 72),Z4556,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1787,(R (R Z6262 u40 40) u104 104),Z1787,Z1787⟩,Z2621,Z3328⟩,⟨⟨Z1033,Z5096,Z1033,Z1033⟩,⟨(R u121 Z2093 121),(R (R Z7124 u7 7) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u37 Z2714 37),Z3595⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z5411,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),Z7383,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u6 Z680 6),Z4340,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨(R u108 Z2474 108),(R (R Z7744 u40 40) u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3183⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨(R u4 Z1834 4),(R Z6478 u24 24),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2652,Z3415⟩,⟨⟨(R u6 Z1114 6),Z5154,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u108 Z2144 108),(R Z7158 u7 7),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2775,Z3642⟩⟩,⟨⟨⟨Z499,Z4108,Z499,Z499⟩,⟨(R u27 Z1395 27),Z5490,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2351,(R (R (R Z7464 u16 16) u40 40) u104 104),Z2351,Z2351⟩,(R u57 Z2952 57)⟩,⟨⟨Z740,Z4416,Z740,Z740⟩,⟨(R u91 Z1596 91),Z5787,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2560,(R (R Z7805 u40 40) u104 104),Z2560,Z2560⟩,(R Z3258 u128 128)⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨(R u101 Z1891 101),(R (R Z6606 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2668,Z3465⟩,⟨⟨Z1180,Z5180,Z1180,Z1180⟩,⟨Z2181,(R (R Z7207 u40 40) u104 104),Z2181,Z2181⟩,Z2802,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1186 85),Z5187,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2197 108),(R (R (R Z7240 u40 40) u94 94) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z2807⟩,⟨⟨Z508,Z4132,Z508,Z508⟩,⟨(R u27 Z1400 27),Z5496,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,(R (R (R Z7504 u24 24) u40 40) u104 104),Z2361,Z2361⟩,(R u121 Z2973 121)⟩,⟨⟨Z752,Z4436,Z752,Z752⟩,⟨Z1640,Z5839,Z1640,Z1640⟩,⟨Z2571,(R (R Z7812 u40 40) u104 104),Z2571,Z2571⟩,(R u64 Z3265 64)⟩,⟨⟨Z932,Z4708,Z932,Z932⟩,⟨(R u101 Z1898 101),(R (R Z6616 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2675,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1242,Z5357,Z1242,Z1242⟩,⟨(R u108 Z2260 108),(R (R Z7269 u40 40) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z2854⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨(R Z1473 u21 21),Z5616,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2382,(R Z7649 u24 24),Z2382,Z2382⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z776,Z4512,Z776,Z776⟩,⟨(R Z1734 u2 2),Z5865,(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2590,(R u64 Z3281 64)⟩,⟨⟨(R u91 Z982 91),Z5078,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R (R Z7083 u7 7) u24 24),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2692,Z3569⟩⟩,⟨⟨⟨(R u8 (R u6 Z262 6) 8),Z3840,(R u8 (R u6 Z262 6) 8),(R u8 (R u6 Z262 6) 8)⟩,⟨Z1324,Z5399,Z1324,Z1324⟩,⟨Z2276,(R (R (R Z7345 u40 40) u94 94) u104 104),Z2276,Z2276⟩,(R Z2908 u104 104)⟩,⟨⟨Z660,Z4288,Z660,Z660⟩,⟨Z1513,Z5723,Z1513,Z1513⟩,⟨Z2430,(R (R (R Z7707 u40 40) u94 94) u104 104),Z2430,Z2430⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z829 u72 72),Z4576,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1801,(R Z6328 u16 16),Z1801,Z1801⟩,Z2639,Z3352⟩,⟨⟨(R Z1040 u68 68),Z5113,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2117,(R Z7134 u7 7),Z2117,Z2117⟩,(R u101 Z2738 101),Z3615⟩⟩,⟨⟨⟨Z459,Z4052,Z459,Z459⟩,⟨(R u91 Z1381 91),Z5417,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u6 Z691 6),Z4360,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1564 27),Z5771,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z7759,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z906 u2 2),Z4644,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z6504 u40 40) u94 94) u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2657,Z3437⟩,⟨⟨Z1134,Z5162,Z1134,Z1134⟩,⟨(R u108 Z2154 108),Z7178,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2781,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1190 85),Z5191,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2205 108),Z7248,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z2824⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,⟨(R u91 Z1421 91),Z5505,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z7525,Z2368,Z2368⟩,(R u121 Z2977 121)⟩,⟨⟨Z758,Z4456,Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5850,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2578,(R u64 Z3269 64)⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1905,(R (R Z6620 u40 40) u104 104),Z1905,Z1905⟩,Z2679,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1250 u72 72),Z5372,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2264 108),Z7283,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z2858⟩,⟨⟨Z592,Z4232,Z592,Z592⟩,⟨Z1501,Z5659,Z1501,Z1501⟩,⟨Z2389,(R (R (R Z7663 u24 24) u40 40) u104 104),Z2389,Z2389⟩,(R Z3076 u44 44)⟩,⟨⟨Z809,Z4528,Z809,Z809⟩,⟨Z1759,Z5872,Z1759,Z1759⟩,Z2594,(R u64 Z3285 64)⟩,⟨⟨(R Z1011 u24 24),Z5083,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1996 101),(R Z7092 u7 7),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2696,Z3575⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3859,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1347,Z5404,Z1347,Z1347⟩,⟨(R u37 Z2285 37),Z7358,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z669 u69 69),Z4304,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1517,Z5737,Z1517,Z1517⟩,⟨Z2434,(R Z7720 u94 94),Z2434,Z2434⟩,Z3155⟩,⟨⟨(R u65 Z859 65),Z4592,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1814,(R (R Z6370 u40 40) u104 104),Z1814,Z1814⟩,Z2645,Z3373⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5131,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2135,(R Z7141 u7 7),Z2135,Z2135⟩,(R u101 (R u85 Z2746 85) 101),Z3620⟩⟩,⟨⟨⟨Z475,Z4068,Z475,Z475⟩,⟨(R u91 Z1387 91),Z5442,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R (R Z7440 u16 16) u94 94),Z2336,Z2336⟩,(R u121 Z2945 121)⟩,⟨⟨Z704,Z4384,Z704,Z704⟩,⟨(R u91 Z1580 91),Z5776,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2548,(R (R Z7771 u40 40) u104 104),Z2548,Z2548⟩,Z3211⟩,⟨⟨Z913,Z4660,Z913,Z913⟩,⟨(R u37 Z1879 37),(R (R Z6540 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2661,Z3445⟩,⟨⟨(R (R Z1170 u21 21) u24 24),Z5169,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u108 Z2158 108),Z7184,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z2794,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1228,Z5221,Z1228,Z1228⟩,⟨(R u108 Z2252 108),Z7253,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z2831⟩,⟨⟨(R u91 Z544 91),Z4168,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5538,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2373,(R (R Z7540 u40 40) u104 104),Z2373,Z2373⟩,(R u121 Z2981 121)⟩,⟨⟨Z764,Z4472,Z764,Z764⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5854,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2582,(R u64 Z3273 64)⟩,⟨⟨(R u91 Z964 91),Z4990,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1913 37),(R (R Z7038 u7 7) u16 16),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2683,Z3538⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3821,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5377,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2268 108),(R Z7297 u16 16),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u64 Z2864 64)⟩,⟨⟨(R u108 Z610 108),Z4252,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1505,Z5671,Z1505,Z1505⟩,⟨Z2401,(R Z7688 u94 94),Z2401,Z2401⟩,(R Z3100 u128 128)⟩,⟨⟨Z816,Z4544,Z816,Z816⟩,⟨Z1763,(R (R (R Z6140 u7 7) u40 40) u104 104),Z1763,Z1763⟩,Z2613,Z3321⟩,⟨⟨Z1026,Z5092,Z1026,Z1026⟩,⟨(R u101 Z2000 101),(R (R Z7118 u7 7) u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2700,Z3589⟩⟩,⟨⟨⟨Z406,Z3864,Z406,Z406⟩,⟨(R Z1355 u94 94),Z5408,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2296 37),(R (R Z7373 u40 40) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z677,Z4324,Z677,Z677⟩,⟨Z1524,Z5749,Z1524,Z1524⟩,⟨(R u108 Z2462 108),Z7738,(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4608,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1821,(R (R (R Z6462 u24 24) u40 40) u104 104),Z1821,Z1821⟩,Z2649,Z3380⟩,⟨⟨Z1095,Z5145,Z1095,Z1095⟩,⟨(R Z2140 u44 44),(R (R (R Z7148 u7 7) u40 40) u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2768,Z3637⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4088,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1391 91),Z5481,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R Z7455 u16 16),Z2345,Z2345⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4400,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u91 Z1590 91),Z5784,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2557,Z7784,Z2557,Z2557⟩,Z3252⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6564,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2665,Z3456⟩,⟨⟨(R u85 Z1176 85),Z5176,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2162,(R Z7196 u16 16),Z2162,Z2162⟩,Z2798,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1234,Z5322,Z1234,Z1234⟩,⟨(R u108 Z2256 108),Z7261,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z2841⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5574,Z1446,Z1446⟩,⟨Z2378,(R (R Z7544 u40 40) u104 104),Z2378,Z2378⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z772,Z4492,Z772,Z772⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5858,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2586,(R u64 Z3277 64)⟩,⟨⟨(R u91 Z973 91),Z5070,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1937 101),(R (R Z7057 u7 7) u94 94),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2687,Z3563⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3830,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5393,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z7312 u40 40) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z2892⟩,⟨⟨(R Z640 u5 5),Z4272,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1509,Z5704,Z1509,Z1509⟩,⟨Z2418,(R Z7695 u94 94),Z2418,Z2418⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z825 u72 72),Z4560,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1788,Z6272,Z1788,Z1788⟩,Z2623,Z3337⟩,⟨⟨(R Z1036 u68 68),Z5099,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u121 Z2096 121),(R (R Z7126 u7 7) u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u101 Z2729 101),Z3596⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),Z5412,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z7385,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z681,Z4344,Z681,Z681⟩,⟨(R u27 Z1554 27),Z5756,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7745 u40 40) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3192⟩,⟨⟨Z896,Z4624,Z896,Z896⟩,⟨(R u108 Z1846 108),(R Z6482 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2653,Z3417⟩,⟨⟨(R u6 Z1115 6),Z5155,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u108 Z2145 108),(R Z7160 u7 7),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2776,Z3644⟩⟩,⟨⟨⟨Z501,Z4112,Z501,Z501⟩,⟨(R u27 Z1396 27),Z5491,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2353,(R (R (R Z7465 u16 16) u40 40) u104 104),Z2353,Z2353⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z747 u16 16),Z4420,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1597 91),Z5788,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,(R (R Z7806 u40 40) u104 104),Z2563,Z2563⟩,(R Z3259 u128 128)⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨(R u101 Z1892 101),(R (R Z6608 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2670,Z3483⟩,⟨⟨Z1181,Z5181,Z1181,Z1181⟩,⟨Z2188,(R Z7228 u24 24),Z2188,Z2188⟩,Z2803,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28683 ok28683)
