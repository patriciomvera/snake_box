import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s37292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 8191075032088930599054) (lf 1135039057962696732) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12416524441) (lf 7231754255613330292744) (lf 12416524441) (lf 12416524441)) (node (lf 1859683) (lf 999895885037305888) (lf 1859683) (lf 1859683))) (node (node (lf 92918464454789) (lf 3195211) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413531813) (lf 1080987068354265146) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575601) (lf 129751499767816) (lf 12953575601) (lf 12953575601)) (node (lf 139104396091597) (lf 129757271130192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 94567664214060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450157) (lf 98415686582284) (lf 1450157) (lf 1450157)) (node (lf 129756131000460) (lf 6493920524759159963662) (lf 129756131000460) (lf 129756131000460)) (lf 8121131061)) (node (node (lf 12416393353) (lf 1026930675867746376) (lf 12416393353) (lf 12416393353)) (node (lf 132503030800529) (lf 90167940087844) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950549) (lf 90169885884436) (lf 16711950549) (lf 16711950549)) (lf 141304358887615))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516209176) (lf 8264925063722461151272) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953542837) (lf 6493920521460625080328) (lf 12953542837) (lf 12953542837)) (node (lf 13134604253569890156580) (lf 1153043561135996960) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 9887652997285959254020) (lf 3539287) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745435815) (lf 9298167929425630068808) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 7231790286609372577804) (lf 565315) (lf 565315)) (lf 110621361574202983892762670)) (node (node (lf 117108525670533) (lf 783712106733486108) (lf 117108525670533) (lf 117108525670533)) (node (lf 15906218149) (lf 1071955127135223822) (lf 15906218149) (lf 15906218149)) (node (lf 184724396580936) (lf 999887087736193038) (lf 184724396580936) (lf 184724396580936)) (lf 991351)) (node (node (lf 981886983952621714) (lf 136355549151352) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 107760126132292) (lf 1482805) (lf 1482805)) (node (lf 745499) (lf 1062930883168305172) (lf 745499) (lf 745499)) (lf 70927023611969))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 123705863905425) (lf 9371954888128416448552) (lf 123705863905425) (lf 123705863905425)) (node (lf 16979959965) (lf 6051252706886319079432) (lf 16979959965) (lf 16979959965)) (node (lf 16040911075) (lf 1062971568856858660) (lf 16040911075) (lf 16040911075))) (node (node (lf 113810124972175) (lf 3195245) (lf 113810124972175) (lf 113810124972175)) (node (lf 10920724715757726105608) (lf 806221308240166920) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503909065) (lf 7231844329804901122060) (lf 15503909065) (lf 15503909065)) (lf 141303419347121)) (node (node (lf 14429659287) (lf 900812294115098664) (lf 14429659287) (lf 14429659287)) (node (lf 131404458762415) (lf 720660606197432346) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433429) (lf 8781532962685419290638) (lf 7852433429) (lf 7852433429)) (lf 8389615723)) (node (node (lf 10537361557) (lf 1080987066072563736) (lf 10537361557) (lf 10537361557)) (node (lf 1515699) (lf 1466448) (lf 1515699) (lf 1515699)) (node (lf 1567305452923551772) (lf 738675006653104154) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 9482770506747171700960))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 55528088969251) (lf 1080980470344876076) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 999895883426693128) (lf 12953575599) (lf 12953575599)) (node (lf 1958123) (lf 1062971569662165040) (lf 1958123) (lf 1958123))) (node (node (lf 97317584773257) (lf 3449251) (lf 97317584773257) (lf 97317584773257)) (node (lf 12550791341) (lf 122057804283912) (lf 12550791341) (lf 12550791341)) (node (lf 13490495625) (lf 107761535320076) (lf 13490495625) (lf 13490495625)) (lf 2007267)) (node (node (lf 10330428900450345582600) (lf 864786795630952494) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1369121227842879528) (lf 98417028759584) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038103) (lf 999883789603913748) (lf 14967038103) (lf 14967038103)) (lf 8389566573)) (node (node (lf 88521357615247) (lf 8412499009715336232988) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639465) (lf 15839158380) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 1071941381092147226) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227913)))) (node (node (node (node (lf 90119) (lf 3326229) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 9372080982320913285148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 8781280757807751200776) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 999906880153747488) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379382255801213173892) (lf 3342667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905424130181) (lf 9150593972437638709312) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744801) (lf 5460875833932270125068) (lf 141300197744801) (lf 141300197744801)) (node (lf 9298240007368016167084) (lf 15972810832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004497941) (lf 1008893184392585246) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611185293) (lf 12013633548) (lf 11611185293) (lf 11611185293)) (node (lf 7449731087) (lf 81373390077966) (lf 7449731087) (lf 7449731087)) (lf 7852564533)) (node (node (lf 85231410240267290920763402) (lf 1026937272937513044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855234388183685070992) (lf 11006828580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711852185) (lf 999895884231999508) (lf 16711852185) (lf 16711852185)) (lf 140203773386943))) (node (node (node (lf 1409359877) (lf 3326241) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954589) (lf 1080969474959999016) (lf 123705863954589) (lf 123705863954589)) (node (lf 12550840477) (lf 81372987424776) (lf 12550840477) (lf 12550840477)) (node (lf 134706081079493) (lf 8781713116566119088160) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 918828891648401540) (lf 3277149) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503515811) (lf 1080989269927690336) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 8707529812508821061644) (lf 55531042054213) (lf 55531042054213)) (lf 140203907735727)) (node (node (lf 7822230220957885309074) (lf 954848892573876252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189316623) (lf 1112477078823108628) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 9445453619753585475598) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 2214830107) (lf 1144050654458658936) (lf 2214830107) (lf 2214830107)) (node (lf 12416622757) (lf 13154803780) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 1062971567783116820) (lf 14698569883) (lf 14698569883)) (lf 70926620958785))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 1144046258022760488) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1135012671697289372) (lf 87970057289736) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1925227) (lf 130852890460196) (lf 1925227) (lf 1925227))) (node (node (lf 927837190414786694) (lf 3162479) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318121824393) (lf 693629112828510216) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661570236550) (lf 8707583855704349605900) (lf 117661570236550) (lf 117661570236550)) (lf 1153054011731837104)) (node (node (lf 14429708439) (lf 131952670801960) (lf 14429708439) (lf 14429708439)) (node (lf 12819226767) (lf 84667764465690) (lf 12819226767) (lf 12819226767)) (node (lf 117112149942421) (lf 1071934784022380558) (lf 117112149942421) (lf 117112149942421)) (lf 17114833147)) (node (node (lf 10805813389) (lf 6346436651858344083484) (lf 10805813389) (lf 10805813389)) (node (lf 2023609) (lf 135805658841168) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 792718202181648410) (lf 140202833862875) (lf 140202833862875)) (lf 9482770504547611443392))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 55528894308389) (lf 1117024660526923820) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 999906878543134728) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478821) (lf 140749300564016) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 792721505079378056) (lf 3187075) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 102266259734690) (lf 1062947927477813256) (lf 102266259734690) (lf 102266259734690)) (node (lf 876635) (lf 1071933684510752780) (lf 876635) (lf 876635)) (lf 2023651)) (node (node (lf 88520954929289) (lf 1008905282241953844) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 135804585508896) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038103) (lf 6493974571253223391252) (lf 14967038103) (lf 14967038103)) (lf 16980599021)) (node (node (lf 122606352326807) (lf 8412580074508629049372) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543129) (lf 15973376110) (lf 4362543129) (lf 4362543129)) (node (lf 9371950412022486253726) (lf 1071978767440527386) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3473689) (lf 286739) (lf 286739)) (node (lf 35736342749209) (lf 1080987066475216926) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325083) (lf 6051171642093026263048) (lf 12819325083) (lf 12819325083)) (node (lf 15504007331) (lf 122056528756768) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379454317793767399556) (lf 3260753) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8412490009117514285188) (lf 1135039060378615872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953460897) (lf 78074720927756) (lf 12953460897) (lf 12953460897)) (node (lf 9298240007367613317292) (lf 15839510636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980732527781374738436) (lf 131956428505099) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218125) (lf 1071955127001006092) (lf 15906218125) (lf 15906218125)) (node (lf 16040845519) (lf 6493947546356924235790) (lf 16040845519) (lf 16040845519)) (lf 16712114389)) (node (node (lf 102815008792731) (lf 131955757809750) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 122057602261040) (lf 434227) (lf 434227)) (node (lf 16711753881) (lf 882786896194338836) (lf 16711753881) (lf 16711753881)) (lf 9445881518900173848766))) (node (node (node (lf 2483134469) (lf 3375401) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954577) (lf 8265096200508301541416) (lf 123705863954577) (lf 123705863954577)) (node (lf 16980074653) (lf 6051225685288554807304) (lf 16980074653) (lf 16980074653)) (node (lf 1099008066820260036) (lf 882795692287361060) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1384489) (lf 1144046261780856928) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 6493947545257412608012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203773452463)) (node (node (lf 1237015) (lf 1116978479159509020) (lf 1237015) (lf 1237015)) (node (lf 11142328850567662002214) (lf 98416223453204) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 8781388847497343172622) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 18143888187405) (lf 1080949682676662296) (lf 18143888187405) (lf 18143888187405)) (node (lf 12148056213) (lf 1071964475467087940) (lf 12148056213) (lf 12148056213)) (node (lf 8389353557) (lf 130851816718356) (lf 8389353557) (lf 8389353557)) (lf 141304358969585))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 8264925065921484406828) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 7231862342004387381256) (lf 4362592303) (lf 4362592303)) (node (lf 7449960547) (lf 999906881227489328) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520417992845) (lf 3342703) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716705222793) (lf 1112477078017802248) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 8781388846397831544844) (lf 1646665) (lf 1646665)) (lf 958547)) (node (node (lf 18143619768329) (lf 864785696119324716) (lf 18143619768329) (lf 18143619768329)) (node (lf 131404458745999) (lf 10335182874) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470204565) (lf 129751902421006) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 18144022454287) (lf 8412471988117571960860) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564839) (lf 1818803) (lf 1564839) (lf 1564839)) (node (lf 140202833862863) (lf 882790194729222170) (lf 140202833862863) (lf 140202833862863)) (lf 3227907))) (node (node (node (lf 40134925950981) (lf 3260741) (lf 40134925950981) (lf 40134925950981)) (node (lf 88255274414891845003001860) (lf 9372080991117006307372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 9127460872) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517284) (lf 1153029265336959044) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 128655344124066) (lf 806225706555179020) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925325) (lf 1071978766501003276) (lf 1925325) (lf 1925325)) (lf 2056403)) (node (node (lf 101715631349909) (lf 1008908580776837178) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783057) (lf 16577200160) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150809) (lf 87970862596116) (lf 14430150809) (lf 14430150809)) (lf 16980549869)) (node (node (lf 87421577519247) (lf 8412679153700431380508) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639513) (lf 17181335680) (lf 8120639513) (lf 8120639513)) (node (lf 8657838113) (lf 8781713113267584204826) (lf 8657838113) (lf 8657838113)) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 8264916056523206393896) (lf 53330676293661) (lf 53330676293661)) (node (lf 16845856923) (lf 8781289765007005958152) (lf 16845856923) (lf 16845856923)) (node (lf 64328745918533) (lf 1153009474127659040) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 2751782947) (lf 9372081002112122585152) (lf 2751782947) (lf 2751782947)) (node (lf 141300197695665) (lf 5682263784414951669772) (lf 141300197695665) (lf 141300197695665)) (node (lf 13503584176538450182190) (lf 130857722298476) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 86321931657363) (lf 864774701003046936) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686285) (lf 98415820800014) (lf 11879686285) (lf 11879686285)) (node (lf 1513262256791076936) (lf 8781343811501069385742) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549813)) (node (node (lf 837756402579759250) (lf 1135030261064368224) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482931) (lf 1062946276330856496) (lf 1482931) (lf 1482931)) (node (lf 1117010369560772760) (lf 8781532965983954173972) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841377))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893777) (lf 8412724196293774934056) (lf 106113677893777) (lf 106113677893777)) (node (lf 16980123821) (lf 999883788798607368) (lf 16980123821) (lf 16980123821)) (node (lf 1099008066820014244) (lf 11006509092) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81605370723245044522893318) (lf 3457381) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26940786647049) (lf 1135043461646352504) (lf 26940786647049) (lf 26940786647049)) (node (lf 954875284611965060) (lf 84671790792716) (lf 954875284611965060) (lf 954875284611965060)) (lf 9372022478413690945710)) (node (node (lf 5838725143) (lf 774711504548495400) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 9933086740) (lf 16040468655) (lf 16040468655)) (node (lf 5704933445) (lf 8781442890692871716878) (lf 5704933445) (lf 5704933445)) (lf 16712114361)) (node (node (lf 88521223397525) (lf 1080958478769815576) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002839869819446395028) (lf 14899634256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256157) (lf 87971265249306) (lf 6510256157) (lf 6510256157)) (lf 141304224751857))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 9150449846254446313516) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 8707601867903835865096) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 11811815472) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773263) (lf 3539315) (lf 97317584773263) (lf 97317584773263)) (node (lf 828755251310133384) (lf 74772159815688) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1477224663142137864) (lf 8707655913298387664908) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1007699)) (node (node (lf 31338296188937) (lf 131952939237420) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416622125) (lf 1071955127940530202) (lf 35737416622125) (lf 35737416622125)) (node (lf 188024407908374) (lf 5903651739295679725588) (lf 188024407908374) (lf 188024407908374)) (lf 9372081034554964132026)) (node (node (lf 17044242358287) (lf 8264916049926136627228) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023591) (lf 135805525540972) (lf 2023591) (lf 2023591)) (node (lf 140202699612319) (lf 8781532969282489057306) (lf 140202699612319) (lf 140202699612319)) (lf 3514795))) (node (node (node (lf 9740205152082650513412) (lf 3408201) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517145063587) (lf 8265105214304626065460) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862583857) (lf 14899281928) (lf 70922862583857) (lf 70922862583857)) (node (lf 139104127639781) (lf 129755526299716) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 59926672416781) (lf 738667308125552652) (lf 59926672416781) (lf 59926672416781)) (node (lf 128657491869900) (lf 140746884644876) (lf 128657491869900) (lf 128657491869900)) (lf 9224480056518695862450)) (node (node (lf 12416393365) (lf 1116998270368809024) (lf 12416393365) (lf 12416393365)) (node (lf 132503030833321) (lf 882803944261713956) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868617) (lf 6493992585651732906004) (lf 16711868617) (lf 16711868617)) (lf 14093889002893577470014)) (node (node (lf 122608365592731) (lf 9298167905236374257692) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622837) (lf 5460866824533992112136) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 90170691190816) (lf 15101321377) (lf 15101321377)) (lf 3260687))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 1144046257217454108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622825) (lf 999876092217098248) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 96767761055776) (lf 6913040483) (lf 6913040483))) (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119098552453) (lf 1080973874617188416) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575585) (lf 130851011411976) (lf 12953575585) (lf 12953575585)) (node (lf 139104127590605) (lf 130856782774352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 98965710725172) (lf 1220629) (lf 1220629)) (node (lf 11879686285) (lf 122057804316684) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 7231790287708884205582) (lf 1695823) (lf 1695823)) (lf 8389566565)) (node (node (lf 6789122479188201341064) (lf 131954818285640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607889) (lf 122057804513316) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101239449) (lf 8707601874500905631764) (lf 15101239449) (lf 15101239449)) (lf 141304358756543))) (node (node (node (lf 89070240841860) (lf 3178785) (lf 89070240841860) (lf 89070240841860)) (node (lf 88521357631641) (lf 8264952085320225423400) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953542813) (lf 7231790284410349322248) (lf 12953542813) (lf 12953542813)) (node (lf 130307497681093) (lf 129753110380576) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95118293082253) (lf 3178845) (lf 95118293082253) (lf 95118293082253)) (node (lf 11342766215) (lf 9371954905720602493000) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 666609716033650700) (lf 680003) (lf 680003)) (lf 132507192090799)) (node (node (lf 117110136348821) (lf 810733704497758236) (lf 117110136348821) (lf 117110136348821)) (node (lf 130303739076749) (lf 806229005626982420) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 87970459942926) (lf 1728595) (lf 1728595)) (lf 1040503)) (node (node (lf 1286173) (lf 138554572406908) (lf 1286173) (lf 1286173)) (node (lf 11363716797751741530148) (lf 122058945486916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070931) (lf 1071938082557263892) (lf 14967070931) (lf 14967070931)) (lf 70926889590881))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454617) (lf 1080989266169593896) (lf 123708011454617) (lf 123708011454617)) (node (lf 864793395117523100) (lf 6493974564656153624584) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15504007335) (lf 1071978768111616036) (lf 15504007335) (lf 15504007335))) (node (node (lf 113811198713999) (lf 3244397) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920724719606218145800) (lf 806222407751811080) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15503794311) (lf 720652911562194956) (lf 15503794311) (lf 15503794311)) (lf 140753663541484)) (node (node (lf 10671546515) (lf 963862688898400296) (lf 10671546515) (lf 10671546515)) (node (lf 131403519221903) (lf 738675004706947098) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 9445615749340171108366) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389615675)) (node (node (lf 10537361549) (lf 1135039057694261272) (lf 10537361549) (lf 10537361549)) (node (lf 1564857) (lf 974928) (lf 1564857) (lf 1564857)) (node (lf 1567320846489042972) (lf 999889287564787738) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 9482770506747171700928))) (node (node (node (lf 1122439) (lf 3440961) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 1080981569856520236) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 96766150443016) (lf 12953575583) (lf 12953575583)) (node (lf 1925347) (lf 1071978768916922416) (lf 1925347) (lf 1925347))) (node (node (lf 720655664502898824) (lf 3473785) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15772016813) (lf 9127223304) (lf 15772016813) (lf 15772016813)) (node (lf 745551) (lf 122055186579468) (lf 745551) (lf 745551)) (lf 2007251)) (node (node (lf 88520954929301) (lf 1008901983707070510) (lf 88520954929301) (lf 88520954929301)) (node (lf 1369129474381430828) (lf 87968916832288) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761431) (lf 84672327663636) (lf 1761431) (lf 1761431)) (lf 14020102025499227619436)) (node (node (lf 105014166282395) (lf 1080959578549895196) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639449) (lf 15838666860) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 1153006175592775706) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260681)))) (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 8412490003615593103390) (lf 1318945) (lf 1318945)) (node (lf 1414164371814629402) (lf 5460875831733246869512) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772459235) (lf 107762877497376) (lf 15772459235) (lf 15772459235))) (node (node (lf 7379454313395251101828) (lf 3178833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229436549) (lf 9298167925027583557696) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 5682236762817187397644) (lf 12953526449) (lf 12953526449)) (node (lf 8855504637150434525356) (lf 17180917840) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190542357) (lf 131952670171176) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 9396215820) (lf 15906218149) (lf 15906218149)) (node (lf 1827023) (lf 8707529813608332689422) (lf 1827023) (lf 1827023)) (lf 7852433461)) (node (node (lf 85232590831888008332066826) (lf 131955623592020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827497320592) (lf 16577232932) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950537) (lf 96766955749396) (lf 16711950537) (lf 16711950537)) (lf 9445881521099734106334))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 9150449844055423057960) (lf 88521357598865) (lf 88521357598865)) (node (lf 16980074677) (lf 8707529810309797806088) (lf 16980074677) (lf 16980074677)) (node (lf 134706081079461) (lf 999895885305741348) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 918828892453732493) (lf 3342685) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503581351) (lf 1080990369439334496) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266882) (lf 9445399575458545303564) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 132507191861423)) (node (node (lf 7822230218758660702340) (lf 1008892088102420508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34637904994319) (lf 792714901700608020) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 999889286759481358) (lf 14698586323) (lf 14698586323)) (lf 2089207)) (node (node (lf 15944730714125) (lf 1144052853481914492) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622741) (lf 13154312260) (lf 12416622741) (lf 12416622741)) (node (lf 16846119067) (lf 1071978767037874196) (lf 16846119067) (lf 16846119067)) (lf 141304359002361))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 9298275998224501112872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1135009372759752860) (lf 8707583853505326350344) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7449976939) (lf 140748495257636) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354318991) (lf 3211631) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716705222821) (lf 806229004821676040) (lf 101716705222821) (lf 101716705222821)) (node (lf 126457663258758) (lf 738667310071709708) (lf 126457663258758) (lf 126457663258758)) (lf 140753663541424)) (node (node (lf 14429642887) (lf 1116985076229275688) (lf 14429642887) (lf 14429642887)) (node (lf 16040583343) (lf 98416626106394) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 14899331086) (lf 16443416773) (lf 16443416773)) (lf 16980599019)) (node (node (lf 10537312397) (lf 6641584557038233780252) (lf 10537312397) (lf 10537312397)) (node (lf 1564851) (lf 140749501890640) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 999895884634652698) (lf 123710025195679) (lf 123710025195679)) (lf 9482761497348356702400))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 1144046258291195948) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 107761266884616) (lf 17114325179) (lf 17114325179)) (node (lf 59930565189677) (lf 122058944675908) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 792721505079361672) (lf 3219847) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 128654538801314) (lf 1071955126732570632) (lf 128654538801314) (lf 128654538801314)) (node (lf 12175328519692063621130) (lf 1152998479011381260) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023635)) (node (node (lf 10805780631) (lf 131953476108340) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783081) (lf 10737836064) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255893) (lf 7231844334202947633172) (lf 15101255893) (lf 15101255893)) (lf 141304224719085)) (node (node (lf 105014166282383) (lf 1080969474154692636) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120705081) (lf 15972884590) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 1153043560733343770) (lf 1843297) (lf 1843297)) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3490073) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 9150593953745941037086) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845889723) (lf 999877191728742408) (lf 16845889723) (lf 16845889723)) (node (lf 1053968771944571042) (lf 10738073632) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 106507) (lf 3293521) (lf 106507) (lf 106507)) (node (lf 8412526037914533249156) (lf 1144046259633373248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559281) (lf 8707502790911056789516) (lf 17248559281) (lf 17248559281)) (node (lf 1957999) (lf 15973728366) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237074) (lf 131956428505155) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11879686309) (lf 1153057303689166860) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 7231817309306648477710) (lf 14966972559) (lf 14966972559)) (lf 16712114357)) (node (node (lf 120407194837147) (lf 1026943870007279712) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 122057602818096) (lf 483379) (lf 483379)) (node (lf 1117015867253227720) (lf 999906879348441108) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9408965512754617893054))) (node (node (node (lf 4630618117) (lf 3408169) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454623) (lf 1080980470076440616) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953493661) (lf 6493947543058389352456) (lf 12953493661) (lf 12953493661)) (node (lf 1099008066820260004) (lf 999906880422182948) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9961593097067773902854) (lf 3539297) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 22542605918217) (lf 9298276029010826690656) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 7231817308207136849932) (lf 125908377247941) (lf 125908377247941)) (lf 9372026984762366017742)) (node (node (lf 2080579607) (lf 1134992877669023772) (lf 2080579607) (lf 2080579607)) (node (lf 11879702695) (lf 135799618797588) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 999895883829346318) (lf 14698569875) (lf 14698569875)) (lf 13872528070710259515448)) (node (node (lf 2214830101) (lf 6346436649659320827928) (lf 2214830101) (lf 2214830101)) (node (lf 16443154597) (lf 1153029268759904324) (lf 16443154597) (lf 16443154597)) (node (lf 6107602973) (lf 8781713109969049321492) (lf 6107602973) (lf 6107602973)) (lf 141304358969537))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 11208532131) (lf 1080959579623637036) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 738665111048454152) (lf 4362592287) (lf 4362592287)) (node (lf 8255299691) (lf 107763951239216) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316511015053) (lf 3482023) (lf 97316511015053) (lf 97316511015053)) (node (lf 6789194545579406164104) (lf 738665109102297096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120437257) (lf 792710505600253964) (lf 44535120437257) (lf 44535120437257)) (lf 958515)) (node (node (lf 18143619751945) (lf 954857688666898476) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715618958) (lf 12013748250) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098995421161226388) (lf 130851414065166) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114816731)) (node (node (lf 34636831121435) (lf 1080956280014962716) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564823) (lf 1818743) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 999906879751094298) (lf 140202833862815) (lf 140202833862815)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 8265006131814288850990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588751483038) (lf 1062924286098538504) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1639370194860933164) (lf 14899773508) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 693631311851765772) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 1153043559793819660) (lf 1794255) (lf 1794255)) (lf 2056371)) (node (node (lf 10805780629) (lf 900825488254632000) (lf 10805780629) (lf 10805780629)) (node (lf 132504104607919) (lf 1062947929088426016) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255881) (lf 8707583860102396117012) (lf 15101255881) (lf 15101255881)) (lf 1153060609606975724)) (node (node (lf 122606218076311) (lf 8412724189696705167388) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953526453) (lf 17181892736) (lf 12953526453) (lf 12953526453)) (node (lf 70925010214945) (lf 6493992592248802672672) (lf 70925010214945) (lf 70925010214945)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 8412490009113151242280) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325083) (lf 9445372551661757775880) (lf 12819325083) (lf 12819325083)) (node (lf 64328745918501) (lf 14899478560) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1206980094170578948) (lf 3408215) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3154452519) (lf 1080980472223924296) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 5903624713299868942348) (lf 141300197695649) (lf 141300197695649)) (node (lf 13503516619794991923246) (lf 140753461313646) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626131) (lf 131951597060120) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 9529876494) (lf 15906250925) (lf 15906250925)) (node (lf 1513262256791076936) (lf 9445426598155821203470) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547861)) (node (node (lf 981871590655615122) (lf 1144037460319125600) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532083) (lf 1062946277069520944) (lf 1532083) (lf 1532083)) (node (lf 1117015867253129368) (lf 9445615752638705991700) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023841345))) (node (node (node (lf 9463472261) (lf 3440943) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938193) (lf 1080987067146305576) (lf 123705863938193) (lf 123705863938193)) (node (lf 16980123805) (lf 84671522357256) (lf 16980123805) (lf 16980123805)) (node (lf 1892455) (lf 1062939679261327396) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3408231) (lf 87420906365063) (lf 87420906365063)) (node (lf 31338833158153) (lf 1144050660901109880) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649892996) (lf 9445426597056309575692) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 141303419363565)) (node (node (lf 10268893331) (lf 810740301567524904) (lf 10268893331) (lf 10268893331)) (node (lf 97318524477583) (lf 1062947928283119636) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933397) (lf 999906878945787918) (lf 5704933397) (lf 5704933397)) (lf 17249018041)) (node (node (lf 88521223397517) (lf 1080966175351324696) (lf 88521223397517) (lf 88521223397517)) (node (lf 466967) (lf 14899142736) (lf 466967) (lf 466967)) (node (lf 8389402653) (lf 8707583863400931000346) (lf 8389402653) (lf 8389402653)) (lf 141304224751809))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 1859747) (lf 9298023798844391161900) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 8781388844198808289288) (lf 4228243487) (lf 4228243487)) (node (lf 1941739) (lf 1062946276331094064) (lf 1941739) (lf 1941739))) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 828759099802173576) (lf 98415418146824) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646789) (lf 9445525676248111906828) (lf 1646789) (lf 1646789)) (lf 111830139851395718072385586)) (node (node (lf 10330320810210796666888) (lf 1116987275252531244) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737416622121) (lf 738678303241830432) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038163) (lf 6493947549655459119124) (lf 14967038163) (lf 14967038163)) (lf 2072701)) (node (node (lf 34636696870927) (lf 1080958479038251036) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023575) (lf 130856783339630) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 122056126103578) (lf 140202699579551) (lf 140202699579551)) (lf 3383707))) (node (node (node (lf 9740205152083657170950) (lf 3457353) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125905424130211) (lf 1080981570393391156) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 1062971566977810440) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091621) (lf 130855037943876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403111059) (lf 85771571191836) (lf 10403111059) (lf 10403111059)) (node (lf 59926403915789) (lf 806234502648332300) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480325) (lf 8781713105571002810380) (lf 15906480325) (lf 15906480325)) (lf 8389599349)) (node (node (lf 101715631349897) (lf 1135012668878323776) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766673) (lf 1112496871106445348) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430052505) (lf 7231862348601457147924) (lf 14430052505) (lf 14430052505)) (lf 141304358985967)) (node (node (lf 122606218043535) (lf 9371954881531346681884) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526441) (lf 5682227753418909384712) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 8707601881097975398432) (lf 141302345490593) (lf 141302345490593)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (node (lf 8191210140627843104910) (lf 9298275991627431346204) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622809) (lf 76974940848136) (lf 16711622809) (lf 16711622809)) (node (lf 7181475939) (lf 8707655924293503942688) (lf 7181475939) (lf 7181475939))) (node (node (lf 110512261177481) (lf 3260747) (lf 110512261177481) (lf 110512261177481)) (node (lf 125905692598437) (lf 1080980471687053376) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 140746616209416) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127590573) (lf 140752387571792) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46730922074131) (lf 136349106503747) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 122055186898956) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 666610815545278478) (lf 7449747535) (lf 7449747535)) (lf 8389566517)) (node (node (lf 1269787) (lf 1135017066924834888) (lf 1269787) (lf 1269787)) (node (lf 7084346957107568115856) (lf 11006271524) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852233) (lf 8781388850795878055956) (lf 16711852233) (lf 16711852233)) (lf 140204578824415))) (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 88521357631633) (lf 1080962877890134056) (lf 88521357631633) (lf 88521357631633)) (node (lf 16980123835) (lf 666607517010395144) (lf 16980123835) (lf 16980123835)) (node (lf 130307497681061) (lf 130852622024736) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 774704907479523460) (lf 3195229) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503532199) (lf 1135039060915486792) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 999880490532110348) (lf 811075) (lf 811075)) (lf 140203907735783)) (node (node (lf 6641530511650192507012) (lf 837755302262030364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218125) (lf 1112473780288176148) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 8707583856803861233678) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 18143888236565) (lf 139654084034686) (lf 18143888236565) (lf 18143888236565)) (node (lf 11363716797751741530132) (lf 135804585803844) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846151899) (lf 1153002877057892372) (lf 16846151899) (lf 16846151899)) (lf 70926889590849))) (node (node (node (lf 11074117765) (lf 3326257) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454609) (lf 1117024660258488360) (lf 123708011454609) (lf 123708011454609)) (node (lf 1135012671697354924) (lf 720650712538939400) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16040911015) (lf 1153043561404432420) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206245908614) (lf 3309933) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318121824421) (lf 666607515064238088) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503908999) (lf 999887087601975308) (lf 15503908999) (lf 15503908999)) (lf 1153054011731837104)) (node (node (lf 14429642899) (lf 1008898685172187176) (lf 14429642899) (lf 14429642899)) (node (lf 11745419407) (lf 806234503587856410) (lf 11745419407) (lf 11745419407)) (node (lf 14295916741) (lf 122055320797198) (lf 14295916741) (lf 14295916741)) (lf 8523833435)) (node (node (lf 88521223348365) (lf 8412426952121298173980) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515687) (lf 2023504) (lf 1515687) (lf 1515687)) (node (lf 1567320846086340636) (lf 90170288537626) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 9482770506747171569856))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 1080987067414741036) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 8781442887394336833544) (lf 17114341567) (lf 17114341567)) (node (lf 2056427) (lf 129754184122416) (lf 2056427) (lf 2056427))) (node (node (lf 792713258540826760) (lf 3506553) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12550774947) (lf 12013600776) (lf 12550774947) (lf 12550774947)) (node (lf 876623) (lf 9395896332) (lf 876623) (lf 876623)) (lf 2007219)) (node (node (lf 84122774184073) (lf 131953073455150) (lf 84122774184073) (lf 84122774184073)) (node (lf 1369129474381430824) (lf 135800424103968) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967038163) (lf 8781343814799604269076) (lf 14967038163) (lf 14967038163)) (lf 141304224768237)) (node (node (lf 122606352326811) (lf 1080962877084827676) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639541) (lf 16577822828) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 14899429402) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326217)))) (node (node (node (node (lf 286727) (lf 3408153) (lf 286727) (lf 286727)) (node (lf 18144022470681) (lf 8264979101420431556638) (lf 18144022470681) (lf 18144022470681)) (node (lf 1414197357364863026) (lf 5682236760618164142088) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15369789603) (lf 8781532972581023940640) (lf 15369789603) (lf 15369789603))) (node (node (lf 7379454317793297612932) (lf 3211601) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6641602578041397330052) (lf 9371954901322555981888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526433) (lf 6051171644292049518604) (lf 12953526433) (lf 12953526433)) (node (lf 9298240007368015970476) (lf 1071986461069115472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801155093) (lf 954857684640227372) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417357) (lf 16577036300) (lf 1417357) (lf 1417357)) (node (lf 1958095) (lf 8781316789903305113614) (lf 1958095) (lf 1958095)) (lf 16980582645)) (node (node (lf 85232590957989897477251082) (lf 1135023663994601556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8855301943827363070096) (lf 1062947929356861476) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101141145) (lf 8707655917696434176020) (lf 15101141145) (lf 15101141145)) (lf 9445881521099734106302))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 9298023796645367906344) (lf 106113677910169) (lf 106113677910169)) (node (lf 12550774941) (lf 8781316786604770230280) (lf 12550774941) (lf 12550774941)) (node (lf 130307497435301) (lf 96768029491236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503515783) (lf 1117024664016584800) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 5903651734897633214476) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 140203773485287)) (node (node (lf 7822230220957683957892) (lf 1026906486611935260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026184060943) (lf 882803943187972116) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 90169483231246) (lf 14295916691) (lf 14295916691)) (lf 2023655)) (node (node (lf 1946378261) (lf 6346382606463792283672) (lf 1946378261) (lf 1946378261)) (node (lf 101716973625493) (lf 16577495108) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868826) (lf 1153043560330690580) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304359002353))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 9372062974519473537064) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1135012671294636188) (lf 8781370829800298774536) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 7315742819) (lf 8781713118765142343716) (lf 7315742819) (lf 7315742819))) (node (node (lf 927837191354310790) (lf 3285391) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318121808009) (lf 720650710592782344) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200129670) (lf 999889286625263628) (lf 126458200129670) (lf 126458200129670)) (lf 140753663525040)) (node (node (lf 7895918115861830975622) (lf 1134999474738790440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452239) (lf 135800021450778) (lf 16040452239) (lf 16040452239)) (node (lf 14295802005) (lf 1071978766635221006) (lf 14295802005) (lf 14295802005)) (lf 16980599003)) (node (node (lf 720662262378037388) (lf 7822176177757792567324) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1466535) (lf 140754065293392) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 96767358402586) (lf 140202833862871) (lf 140202833862871)) (lf 3162371))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 88253503491431971867082756) (lf 9298276000423524368428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8781532959386884407304) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 13153992772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 128655344124076) (lf 1112519958971924488) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695949) (lf 14899314700) (lf 1695949) (lf 1695949)) (lf 2023603)) (node (node (lf 10268893321) (lf 1116991673299042356) (lf 10268893321) (lf 10268893321)) (node (lf 97318524493969) (lf 12013797408) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150857) (lf 720657309608706068) (lf 14430150857) (lf 14430150857)) (lf 17249050869)) (node (node (lf 122606352326799) (lf 1080973872201269276) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825541145) (lf 16577839214) (lf 3825541145) (lf 3825541145)) (node (lf 8657838161) (lf 129752707727386) (lf 8657838161) (lf 8657838161)) (lf 3260685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 9298167906335885885470) (lf 53330676293663) (lf 53330676293663)) (node (lf 1532059) (lf 78074452492296) (lf 1532059) (lf 1532059)) (node (lf 1876069) (lf 1062937480238071840) (lf 1876069) (lf 1876069))) (node (node (lf 122891) (lf 3342673) (lf 122891) (lf 122891)) (node (lf 8412526040113556504708) (lf 9298276011418640646208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559265) (lf 8781289767206029213708) (lf 17248559265) (lf 17248559265)) (node (lf 69826438324327) (lf 17181687936) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980840616371454885892) (lf 702645114417414168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318390243469) (lf 806234502782550030) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714383) (lf 84671925010446) (lf 16040714383) (lf 16040714383)) (lf 16980549861)) (node (node (lf 120409073885339) (lf 131956428898400) (lf 120409073885339) (lf 120409073885339)) (node (lf 417827) (lf 12013928496) (lf 417827) (lf 417827)) (node (lf 1008923978503880856) (lf 107762072190996) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2105473))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 88521223381137) (lf 9298113868637915480104) (lf 88521223381137) (lf 88521223381137)) (node (lf 16980123829) (lf 7231817306008113594376) (lf 16980123829) (lf 16980123829)) (node (lf 1062975421309026468) (lf 107763145932836) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9961593105863866925062) (lf 3375461) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26940786663433) (lf 9372063005305799114848) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 693631313797922828) (lf 117111747289221) (lf 117111747289221)) (lf 8855513644349823500462)) (node (node (lf 1677910023) (lf 1144000076923781148) (lf 1677910023) (lf 1677910023)) (node (lf 12819243183) (lf 122055723212820) (lf 12819243183) (lf 12819243183)) (node (lf 981902380739747986) (lf 96766553096206) (lf 981902380739747986) (lf 981902380739747986)) (lf 1693419988264583224)) (node (node (lf 2214830093) (lf 1080956279746527256) (lf 2214830093) (lf 2214830093)) (node (lf 16443154581) (lf 1153057307447263300) (lf 16443154581) (lf 16443154581)) (node (lf 8389353501) (lf 7231844337501482516506) (lf 8389353501) (lf 8389353501)) (lf 141304358904001))) (node (node (node (lf 1543577607) (lf 3473719) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 8265006130714777223212) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 999889286356828168) (lf 8523358271) (lf 8523358271)) (node (lf 16040960235) (lf 8707746005082144538672) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992841) (lf 3391859) (lf 88520417992841) (lf 88520417992841)) (node (lf 828759099802173604) (lf 806234502379896840) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1477224663142137864) (lf 999895883695128588) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 974947)) (node (node (lf 31338296188949) (lf 1008900884195442732) (lf 31338296188949) (lf 31338296188949)) (node (lf 1450033) (lf 16577151002) (lf 1450033) (lf 1450033)) (node (lf 1540295949585891350) (lf 140747018862606) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17114816699)) (node (node (lf 18144022421519) (lf 9297915703657241051164) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023615) (lf 2023646) (lf 2023615) (lf 2023615)) (node (lf 140202699612375) (lf 107762474844186) (lf 140202699612375) (lf 140202699612375)) (lf 3326211))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274414894044227608580) (lf 1080969475765305396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 1071931485487497224) (lf 1581121) (lf 1581121)) (node (lf 1639378441399517228) (lf 1071978770259099716) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 806229005090111500) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 129751768203276) (lf 1925327) (lf 1925327)) (lf 1859795)) (node (node (lf 101715094446217) (lf 1008911879311720512) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849681) (lf 1071955128343183392) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950551) (lf 8781370836397368541204) (lf 16711950551) (lf 16711950551)) (lf 2089087)) (node (node (lf 105014032031887) (lf 1080987066340999196) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622761) (lf 1071986465699643500) (lf 12416622761) (lf 12416622761)) (node (lf 1585337444088807456) (lf 738678305187987488) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 1080958479843557416) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16845889723) (lf 5682263782215928414216) (lf 16845889723) (lf 16845889723)) (node (lf 59930162274341) (lf 1062971568588423200) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1206988890263601156) (lf 3424599) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6912548903) (lf 1080987069293789256) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 6051198665889813790732) (lf 141300197630113) (lf 141300197630113)) (lf 13503584176538449985582)) (node (node (lf 117108525670547) (lf 756690508969213980) (lf 117108525670547) (lf 117108525670547)) (node (lf 130304007577741) (lf 12013649934) (lf 130304007577741) (lf 130304007577741)) (node (lf 184723389923400) (lf 6051252710184853962766) (lf 184723389923400) (lf 184723389923400)) (lf 16443547829)) (node (node (lf 981886983952629915) (lf 131956697333860) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466531) (lf 107757508788275) (lf 1466531) (lf 1466531)) (node (lf 1117015867118911640) (lf 122055723450388) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808609))) (node (node (node (lf 10000343173) (lf 3506479) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 9150593959243499175976) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980025517) (lf 8707556831907562078216) (lf 16980025517) (lf 16980025517)) (node (lf 13208400242012121219110) (lf 1071946878650286116) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 96216999387271) (lf 3457383) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339370061833) (lf 1144052859924365436) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276696404100) (lf 6051252709085342334988) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132507192107185)) (node (node (lf 10671562903) (lf 837761899331797032) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221927) (lf 1112518860265586708) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 107761669537806) (lf 7852433477) (lf 7852433477)) (lf 1153058410315284664)) (node (node (lf 10805813403) (lf 1080969473886257176) (lf 10805813403) (lf 10805813403)) (node (lf 417831) (lf 16577708112) (lf 417831) (lf 417831)) (node (lf 8389304349) (lf 6493992588950267789338) (lf 8389304349) (lf 8389304349)) (lf 141303956250817))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 9371810775139363586092) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9445471630853560107016) (lf 8523341855) (lf 8523341855)) (node (lf 16040943843) (lf 1071953475720052784) (lf 16040943843) (lf 16040943843))) (node (node (lf 97316510998665) (lf 3375481) (lf 97316510998665) (lf 97316510998665)) (node (lf 828759099802157192) (lf 74774777298952) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490495625) (lf 882782498147827724) (lf 13490495625) (lf 13490495625)) (lf 2023669)) (node (node (lf 10330428900450345598996) (lf 1135001673762045996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737416605737) (lf 882803943993278496) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761491) (lf 7231817312605183361044) (lf 1761491) (lf 1761491)) (lf 8389615725)) (node (node (lf 10551816850933027127318) (lf 9150359765465805717532) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9076653869361316282518) (lf 130856782848110) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699514015) (lf 10335420442) (lf 140202699514015) (lf 140202699514015)) (lf 3178761))) (node (node (node (lf 9740205152083657170948) (lf 3539273) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125905692565667) (lf 1080987067951611956) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806208975238511067168) (lf 1071978766232567816) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 132507057823949) (lf 140750642741316) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 86871082819614) (lf 14161207443) (lf 14161207443)) (node (lf 1351139265060642852) (lf 738667312688955404) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 13758931085) (lf 5682263785514463297550) (lf 13758931085) (lf 13758931085)) (lf 8121131109)) (node (node (lf 10805780617) (lf 1144019868133081152) (lf 10805780617) (lf 10805780617)) (node (lf 132503030833297) (lf 90165322604580) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711868569) (lf 738671708118220820) (lf 16711868569) (lf 16711868569)) (lf 141304358985951)) (node (node (lf 122608365592719) (lf 1080989265364287516) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526425) (lf 5903588682303826657288) (lf 12953526425) (lf 12953526425)) (node (lf 17248821409) (lf 8781388857392947822624) (lf 17248821409) (lf 17248821409)) (lf 3326223))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 8191210140627843072142) (lf 9372062967922403770396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9150449853405299277976) (lf 8707493781512778776584) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6778806307) (lf 882793493264105504) (lf 6778806307) (lf 6778806307))) (node (node (lf 6198790635083801870468) (lf 3293515) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229469349) (lf 1080987068756918336) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 8781713103371979554824) (lf 141300197744817) (lf 141300197744817)) (node (lf 9298240007368016167116) (lf 15838576720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801122323) (lf 131951864864796) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417381) (lf 9395658764) (lf 1417381) (lf 1417381)) (node (lf 5436465167) (lf 999880490666328078) (lf 5436465167) (lf 5436465167)) (lf 7852564565)) (node (node (lf 50029859676187) (lf 1008922874427998292) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497320616) (lf 12013830180) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295834777) (lf 792714903646765076) (lf 14295834777) (lf 14295834777)) (lf 140204578824383))) (node (node (node (lf 872488965) (lf 3277089) (lf 872488965) (lf 872488965)) (node (lf 106113677910173) (lf 8265006128515753967656) (lf 106113677910173) (lf 106113677910173)) (node (lf 12550840493) (lf 999880490263674888) (lf 12550840493) (lf 12550840493)) (node (lf 125909316706469) (lf 140748226822176) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918820095555379332) (lf 3244381) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745419427) (lf 1080987070233313366) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 81373255860236) (lf 1613893) (lf 1613893)) (lf 132507192058031)) (node (node (lf 7822122132367603810436) (lf 864776900026302492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 720657307662549012) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8781370833098833657870) (lf 6107603027) (lf 6107603027)) (lf 974935)) (node (node (lf 18143888236557) (lf 1135043455203901560) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568007182266614972436) (lf 13153894451) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070875) (lf 14899380244) (lf 14967070875) (lf 14967070875)) (lf 70926889394241))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 1135039058768003112) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1135012671697354908) (lf 999887087333539848) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1108016365720846502) (lf 129753378816036) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927828394321764486) (lf 3342701) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92919941079177) (lf 806225706286743560) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200178888) (lf 87970325725196) (lf 126458200178888) (lf 126458200178888)) (lf 132507124990128)) (node (node (lf 10671546503) (lf 1026913083681701928) (lf 10671546503) (lf 10671546503)) (node (lf 16040452263) (lf 882803943590625306) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 9530114062) (lf 14295916693) (lf 14295916693)) (lf 8523833403)) (node (node (lf 10805813397) (lf 1080950782456741916) (lf 10805813397) (lf 10805813397)) (node (lf 1515671) (lf 130853897093200) (lf 1515671) (lf 1515671)) (node (lf 1567320846488993820) (lf 8781388854094412939290) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 9482770506746634698944))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 55528357437477) (lf 1080989266438029356) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 882780299124572168) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378060) (lf 3539321) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 15772115117) (lf 16577003528) (lf 15772115117) (lf 15772115117)) (node (lf 647179) (lf 1062926485121794060) (lf 647179) (lf 647179)) (lf 2056439)) (node (node (lf 10268893333) (lf 864790094165835828) (lf 10268893333) (lf 10268893333)) (node (lf 1369129474381414440) (lf 122057804480544) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134423) (lf 9445426601454356086804) (lf 14430134423) (lf 14430134423)) (lf 17249050875)) (node (node (lf 88521357582479) (lf 9150395794262824747036) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543145) (lf 15972810803) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 1062971568185770010) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765)))) (node (node (node (node (lf 548871) (lf 3424537) (lf 548871) (lf 548871)) (node (lf 35736342749213) (lf 1080973872335487006) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564859) (lf 5903597689503081414664) (lf 1564859) (lf 1564859)) (node (lf 15772475619) (lf 9445615759235775758368) (lf 15772475619) (lf 15772475619))) (node (node (lf 7379454317793767399558) (lf 3244369) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8412526040113757855906) (lf 1117024661869101120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 999877191997177868) (lf 17248559289) (lf 17248559289)) (node (lf 9298226494919463764140) (lf 1153051255569743952) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83417800140907063963435012) (lf 131954280783936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1941677) (lf 1062947927746248716) (lf 1941677) (lf 1941677)) (node (lf 1695887) (lf 6051225688587089690638) (lf 1695887) (lf 1695887)) (lf 16712114405)) (node (node (lf 85232590957988797898440714) (lf 1008923973939626070) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466419) (lf 1071955128611618852) (lf 1466419) (lf 1466419)) (node (lf 16711950489) (lf 8781442893991406600212) (lf 16711950489) (lf 16711950489)) (lf 9445881521099733975230))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910161) (lf 9371810772940340330536) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980074669) (lf 5903651732698609958920) (lf 16980074669) (lf 16980074669)) (node (lf 134705543946405) (lf 8781442902787499622436) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 8486285992611741450374) (lf 1135039062526099552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 6051225687487578062860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 131407411994799)) (node (node (lf 7822230220957885309060) (lf 131951865495580) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026049777679) (lf 81369229582356) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 8707601871202370748430) (lf 14698602707) (lf 14698602707)) (lf 2023639)) (node (node (lf 1946378253) (lf 6641530511643681980440) (lf 1946378253) (lf 1946378253)) (node (lf 134702591025301) (lf 1062957276212330564) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402715) (lf 129752305074196) (lf 8389402715) (lf 8389402715)) (lf 141304359002305))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671490523280) (lf 9372080988917983051816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592315) (lf 9445453616455050592264) (lf 4362592315) (lf 4362592315)) (node (lf 8255283307) (lf 882802289357127728) (lf 8255283307) (lf 8255283307))) (node (node (lf 79724190736521) (lf 3309935) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716168319113) (lf 806232303356608520) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200178822) (lf 90169349013516) (lf 126458200178822) (lf 126458200178822)) (lf 1007733)) (node (node (lf 1253401) (lf 837764098355052588) (lf 1253401) (lf 1253401)) (node (lf 131403384938639) (lf 122056125866010) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 1153043559928037390) (lf 16443416725) (lf 16443416725)) (lf 16980598971)) (node (node (lf 1302559) (lf 8264898035527627112476) (lf 1302559) (lf 1302559)) (node (lf 1466519) (lf 1818675) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 8707655920994969059354) (lf 123710025162911) (lf 123710025162911)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 9372062976718496792620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 122054918144008) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 1062957271447371844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 128655344107682) (lf 806222408020246540) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794253) (lf 1062971567246245900) (lf 1794253) (lf 1794253)) (lf 2056419)) (node (node (lf 88520954912905) (lf 1144013271063314484) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 10738393120) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868629) (lf 999887088138846228) (lf 16711868629) (lf 16711868629)) (lf 17249050861)) (node (node (lf 122608365609119) (lf 1080980469271134236) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639529) (lf 17180917811) (lf 8120639529) (lf 8120639529)) (node (lf 6510223393) (lf 130852219371546) (lf 6510223393) (lf 6510223393)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 9371954882630858309662) (lf 35736342732825) (lf 35736342732825)) (node (lf 2056379) (lf 8707502788712033533960) (lf 2056379) (lf 2056379)) (node (lf 59930162520133) (lf 1071944679627030560) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 221195) (lf 3391829) (lf 221195) (lf 221195)) (node (lf 8412526040113757855876) (lf 9372062987713613070400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 9445372553860781031436) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584176538450182222) (lf 1071986468585324652) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840616371656237060) (lf 756688309945958424) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304007577765) (lf 882783596854009870) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 8707556835206096961550) (lf 53331750412361) (lf 53331750412361)) (lf 16980549845)) (node (node (lf 102815008776339) (lf 1117015862554853472) (lf 102815008776339) (lf 102815008776339)) (node (lf 417811) (lf 16577331248) (lf 417811) (lf 417811)) (node (lf 1117015867253227672) (lf 8707745989688981749780) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841401))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938201) (lf 1080981569588084776) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953428125) (lf 693629114774667272) (lf 12953428125) (lf 12953428125)) (node (lf 1099004218327990436) (lf 122056797192228) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9961593105864873598986) (lf 3391845) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339370061861) (lf 9372081019704308629600) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276964864197) (lf 999883789067042828) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9372026984762365821102)) (node (node (lf 5838675991) (lf 900806796556959774) (lf 5838675991) (lf 5838675991)) (node (lf 11879702671) (lf 12013699092) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 8707655914397899292686) (lf 1744981) (lf 1744981)) (lf 17249018101)) (node (node (lf 1946329101) (lf 8412490000317058220056) (lf 1946329101) (lf 1946329101)) (node (lf 134702322458773) (lf 14898823219) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402709) (lf 999887088541499418) (lf 8389402709) (lf 8389402709)) (lf 141304358772929))) (node (node (node (lf 2617319431) (lf 3506487) (lf 2617319431) (lf 2617319431)) (node (lf 15235063971) (lf 1080969475228434476) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 90169080578056) (lf 4228341791) (lf 4228341791)) (node (lf 15906726115) (lf 122057602498608) (lf 15906726115) (lf 15906726115))) (node (node (lf 97316511015049) (lf 3473779) (lf 97316511015049) (lf 97316511015049)) (node (lf 792726454291169416) (lf 882803942382665736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 180325276262408) (lf 96766418878476) (lf 180325276262408) (lf 180325276262408)) (lf 1007715)) (node (node (lf 31337759285257) (lf 1026915282704957484) (lf 31337759285257) (lf 31337759285257)) (node (lf 26941189365801) (lf 1062947928685772826) (lf 26941189365801) (lf 26941189365801)) (node (lf 1540295949585891350) (lf 9445804900524521013262) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16846119099)) (node (node (lf 34636831121423) (lf 7822194192156302082076) (lf 34636831121423) (lf 34636831121423)) (node (lf 1368215) (lf 129757271711852) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 8707745992987516633114) (lf 122610245099679) (lf 122610245099679)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 3375433) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119098552483) (lf 1080973873811882036) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356162593) (lf 1152996279988125704) (lf 35738356162593) (lf 35738356162593)) (node (lf 1639378441399468076) (lf 1153043563551916100) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416805) (lf 806232303625043980) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 130851279847436) (lf 1925339) (lf 1925339)) (lf 1859763)) (node (node (lf 10268876937) (lf 131954281414720) (lf 10268876937) (lf 10268876937)) (node (lf 97318390276241) (lf 1153057305031344160) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101255833) (lf 9445453623052120358932) (lf 15101255833) (lf 15101255833)) (lf 115457138711704186634747966)) (node (node (lf 122606218076303) (lf 9150593952646429409308) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622745) (lf 5239505895649074839560) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 999889287967440928) (lf 17248821471) (lf 17248821471)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225564) (lf 9297933724652820332584) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 5903624711100845686792) (lf 16845856923) (lf 16845856923)) (node (lf 13134604257418382426148) (lf 1071978767843180576) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1206988891270258698) (lf 3490135) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11342766243) (lf 9150593976835685220424) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 6493920523659648335884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13503584176538181550126)) (node (node (lf 117110136316053) (lf 774704907478728732) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611185293) (lf 16577052686) (lf 11611185293) (lf 11611185293)) (node (lf 184724396580942) (lf 6493974567954688507918) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 981886983818403986) (lf 131956831551590) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466515) (lf 107764152664132) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9932767252) (lf 1794139) (lf 1794139)) (lf 70927023808577))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 106113677861009) (lf 9298167911833444024360) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980025501) (lf 8781343808202534502408) (lf 16980025501) (lf 16980025501)) (node (lf 1612353544697692198) (lf 14899511332) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 96217938927759) (lf 3178861) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920724719606218145828) (lf 630578718045208584) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026937276964839556) (lf 6493974566855176880140) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 141303419363505)) (node (node (lf 10268893319) (lf 864783497096069160) (lf 10268893319) (lf 10268893319)) (node (lf 105015240155279) (lf 1153057304226037780) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704818709) (lf 8707745986390446866446) (lf 5704818709) (lf 5704818709)) (lf 8523849851)) (node (node (lf 86322065875085) (lf 1080973871932833816) (lf 86322065875085) (lf 86322065875085)) (node (lf 93696104730989123072213014) (lf 655411) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489043028) (lf 7231862351899992031258) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141303956119745))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 29139809902627) (lf 1080973873275011116) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 792708306576998408) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 14899609648) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773261) (lf 3408249) (lf 97317584773261) (lf 97317584773261)) (node (lf 11745468579) (lf 122054917906440) (lf 11745468579) (lf 11745468579)) (node (lf 1646729) (lf 999906878811570188) (lf 1646729) (lf 1646729)) (lf 2056437)) (node (node (lf 10330428900450345598984) (lf 1144008873016803372) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11215908654132681343016) (lf 87966299349024) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1827031) (lf 693635711844433940) (lf 1827031) (lf 1827031)) (lf 8658067565)) (node (node (lf 88521357615255) (lf 8264925057125391384604) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 15838576691) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194702) (lf 1062934181703188506) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211529))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229436579) (lf 1080973874214535226) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705568800) (lf 1153043559525384200) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057823917) (lf 1818704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161240211) (lf 94567664025611) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 882803942651101196) (lf 11879686309) (lf 11879686309)) (node (lf 15906480269) (lf 6051198666989325418510) (lf 15906480269) (lf 15906480269)) (lf 8121131093)) (node (node (lf 12416458905) (lf 1008916277358231624) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607913) (lf 98417297195044) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239497) (lf 999889287162134548) (lf 15101239497) (lf 15101239497)) (lf 141304358887647)) (node (node (lf 7010483411371519295630) (lf 1117024659453181980) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16711688377) (lf 6051162634893771505672) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 792721500716531744) (lf 140752589668512) (lf 140752589668512)) (lf 3391763))))))
set_option maxRecDepth 524288 in
private def p37292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c25a80691a9536de0b9854d024d12d627e85eb09da136c26484cb0e5e15742b18db70a6e12d42b7854d0a963d8432086451ef61be43bd84890ece1f12244c48909360f727bdc39f073a008a7bbcea70ce93d8627684c90e5e132c6788d4d1b5600bc0db809b0fe2218445585c50eb612543e287cb1ec21b1c06c864701921bbc19f87929ec313b415586c701b203226dbc5eb1d2613b426d84c90ac6157439784cb0c8219145e884f109da36dc7b0873b0e6e0f7437c8f771ef30d2c35b4f7789e213bc3dc841d883a1d627b0c59d02fe0f7424487c90d4e352c7b28ea29b6f1dec3c086f907ba1cdc0bf859c9537145c282850709ce139427185eb09da17bc70f8b6916ce387469084db00d21324265855d0ac619043228f751ef23ddc2ce8db70d4a1dec54d86f90b6e1db45524db796ce2da427e8db707ba06041fe80eb0d7e1f226dbc4fd198a13c427683511d461adc0fa86bf1b6e380407581af05f23d6c0bb86151ec235ba7bbc4f109da1cec1ee878106a23a8c7bb86b69ef313f46628b6716d213c427785370ade15342a58d6f0df200bc0db877b01361fc443088ab0b8a1d6c3e2875908be123c1ee4f7789e213bc3dc873b0e6e0f7437c84690eb13dd606486a713053dce1a680cc9edf0ac40464e0f869a0322113c5170a0a141c27d84ff1c1e089c7b78d3b1cea337c03486bb0bde260c704834d1d4607841128dd3035e27b27b7cf6f1c1f13ec6a1cf730a0e17ac27784ed0bda17bc6a18f6d1c1d3dce2f68e76844f13ec28285070bd613c427682271ede34ec73a8ba5174601a435d85ef1c120d3475180c90d6a1adc23881e70456130432283dd0e76165a421c8ad10853dbe2af8f72844f3dd429b84ff09f6141428384ef09da34ec73a8cdf00d217bc704856d09be16142678c69004e089c0d181b7035e364c6e980f703c2066a113c6bb09ce138c2f58f6f01361fc443088ab0b8a1d6c3e087cb0d6208e411380c49edf13ec28285eb1ede39cc7bac56d1ee713ec28285070bd613bc27685e10bbe1dfc7b8cd410bde07b47064f6f89fe13ec27784ed125227bc36086bb01ca03ac73a8f6d8abe07b42f04f6b912a22ac28d84e30b813cee0198f3a9ed313fc0564f67812600bc0d8809a9ecb079c0f583dc8c7b0a7431e4f638bde14827b0c02f01423a9c33948c5915a23127afc4fd0159179e02684bc8bc7179c27985e29ebb13d427b85e0909f1cac235884e8f1f1cac3c74f5b8082138425e4f5988060b6a3f9c7f311d21f727abc1af197d3d561e383c304113d4e1eb83d10411222644484ea9ea321b44464f4f80663d3604e8f4b8a363d263f8886111291f8646d87e09e8f23ac46047b588ca1ed424f48f5878e0f0c0ff48f391ea23ca39ec72908061cf27a2c3d3093d3d0e077818a9e8323c404e486d91d621b279fc18b1e7b3aac3f34f3b813612b4478c7f110c221d2433c86710d223c279cc1770111212e470884a90b723d442d4f378702039a79ac1af1ab930be0d78c2e90930fd416d47d7834e35921d2c7d710920e92799c7290e793cc60be80889e1f1ca47874f2f8abe1782796c17d04913cae231849e9e431c841f28f209e5305cc09248e58e52100c787473588de1ad22aac7210dfe155439a889991ca2262793c2bf1d6b0efc75a8830874b0e441d24f258e561d243c5489791de225a6dac1ad1b69239647a88dc85870fbc39082c2906b234c41a47d98fb22392161c2c30e6a20d446988e29e470fbc39083910e020994790c7350746081678888de840308041e98204995b06b46564f1f843a1fa478ec8eb10493c6e3048630901f203c0af4f19987606bc60248bd91a622f278bc7290e260fe439e4f159e222032789c3c507861e3437786469e2323bc424484f8eaa1e3a3edc7db109e0efa431c15d077e3ad4405480f901e23844314f0f8e1a1cf26acc1b51ab13c363a486f89e171c741dc481382fa02323ecc7d910253c261cd872b0eaa1be21dcc39907713c1e0bb808c9e0b1d0c2064f0384ce0afa780c8f511313bfe3a4878c9dfb196c77dc25505d53be640381109def094c157480790e218e646688068c231bbc31942a98e5a0aa430886468c6b18d43708638945728bc513879d14553bd65478ab90f362aea779c1e51de303dc0cd4eef808e029a776c71b0c613bae20082da9dd3071424cc043014d121e24c848707b93b9e2af84c89dcb0c8c27f80450151230e461886f91b621ba2acc7270ab13a7e0238e9e9dc7011c27e80a89dc30fec200824c85bb0c5405442d785ae0f1416e4edf855618243234edd80620bd404e884186c21fa447588409db7031c064808b0112052423684011d493b6619c86b48fa702743f587d310de12ba76bc5c31dab1fb4769c8cd11513b46250861d007212ba767c65509f13b3612d86f89d970c443454ec982de0492763c873105f22b44174ec58a7e1712761c5a30df13b0620881e303313afe19680b49d7b169c27c482d806220b404ec093013902d604a80b49d770cdc0644eb988020b5275bc3fd093d3ad647a884e9d67054c10e4eb18fce3abe47487f29d5b05a41ee4eab91d2205a754c81911d61fd2753c8c5115a1fba416c26f0fd6236c416440d872610322aac5250aa93a9639682a507b93a8e28a80cc9d4309ec14480229d3f13f425d4e9d854a191a31ec6030c79) (ReplayFast.packedGroup 6 0x1322808c0d9068614540654fe980a602d27f3c4f505d53f3e28780691c1d3dd6287806901993db607b81269e7f027400080b49e77002c0594f278c960cb434e4f2185920b441ee4ee78a1e01a40634edb80a61f9c75780b491df018c7b648ed8a2a3f92475c0271e4d23a628a8f7491c3017476d48db81263cea40ec09710391f4e01987d291b300bc79f48d78e023c8246ac4a12061234e28a9010855b144415648c98a2a3f9a458c5111f9d18f6392863c8e67142c773463f8e4a18fa256c4a1095912c625084b08957128425544af894212ba205c39308151c8639087328aaf1c9c2ab47798e461de23bbc7230eed062604b8188831f025c0c7418d812e06320c5c097031502de04a80b687470e441d143a787220e9a058c095016102e604a80b881670254059409b8126026a04fc093013d028604980a090d314547f448618a26407242fc86910bd20de4348836902b21a440a47ff91c21ffa3eac8610fa9207e430881e9013218440447fd90c21ff242bc8eb10ad00564758014905723ac415489f9162227a45cc8d3117120e6469883890f7234c43d48b791de2352079c8ef01e5221e47788ec910b23bc45b47d191b61f42429c8e910a51f3647487cc910723a446446db91b21b6a440c8d70db513ae44284ea90ff220c2754857910213aa42ac88709d5214e43f84ea877f215c1df485190aa0efa3ffc853077d1f3e42883be81e71ffc07940158f9e00523eac7d500291f463e880148f9b1f3400a5027808212ea77fc72b1dfd3b7e3968ede8f171cac3c547938e561e4a3c6c72b0f191e46395879082030e7c0804e9d8e5a3a72323c72d0c8d3c4e28a90268ddb1bb478947b98f72239277ec30b1df9412606c904780d2143c75d4f3f812606ac0778f3f01410abe32282ae85cb0084172819ea08b0bfc77d504380c605bc01e904189be022281fc3dd02e20eb4092503d90da1f7a81dc2ff052140e628684f89edb00fc7b650378a163cba77bc33b1ded233e19d83dc915b22b4467425f84be043a64bc515192d40d60be824ea05705bc8155033892e40b2818c03305f618743e9502d80be40b2817c303015540b603083dca05740ac0934f279f0e01dc1f68f2690770efc42988e110760cc2815c01d010d40a646186728fcb00ec053409190c21f92047c08f002e024214bc66106720baa147c29700360a3a813c067069e032242cc1f107b9209e1df886910b1206647588188fc71f8c413502586123e8a811c02102553f463318fd0a0430f74033834501993c762e18221114b3c74452501d8b4e07dc80e501f8fbe1fa647587e8919b013425d48a991522334438501d8336406e00e80c6a0331d4c3c74d43804e350a525ca4b147e1e7452750179b5e14fc73c501582fe0f72809c34907b940463c083510d6d403e1a68ea2a01b25f44ba879d12f1402e2f885c2a0130d3433082ea902f205c08888e91001401e33286f8a00b0c24801c25505dd400633082ec908b21844224ffb802e3fea7ffc5290df1235646a86da9ffb007c1484ffb803e0a327f2c34d0cc23f92410c8b110411f8e46687e29f7f3ecc4464f9783ee3e5a460c8c111d62232401c7c71f7e1ada03ec8eb100501ee03e800100f53fe63f68fb504413fde08a880591b620127fac81711d221aa44ec8e111393fce33184f89fe3199433186f89fdf205c47488229fdb007c1744feb80ba033c0644fe9869a3ec27d5c77f1f5520a643088288cbf13e432ec65f0cba1be27f3c1ed05593f96178801f01993f8e2b787c49fc3010427084ba9fbf007c1784fdd86c6087c19381cf01993f6e0f28f949fb3169432f84f89faf053c0934fd588120bba7e9c5a703393f4612d82f0855b17ec1564fcf8f1217927e6c77f0d6d3ede0228fb69f9719847e4c3091df53f1e12a82e89f8b09541464f4383763d0c0534fc3875a04aa7a1c4ef0335139e27384e31e853f060b780889f7f0c9c23a83629f7b00640cf4fad808a09547d64fbb8b4e06827dcc30905d11fc643087f09f6f0c240564fb5919a209a7d9c8eb11493ec633086b69f5f198427c4fad86120a327d5c5f70bc93ea60658fa7819a3e9602e80ea9f470d347d0c6611df53e7e02e80cf018d3e7602e80d5018d3e6e0138f909f3319841784f9781ee3e562d3819a9f27009c04e4f9189ca2a6a7c7c72f0e5617a27c6c4ef09da3e2e397872b0bbd3e260fe846f01993db612a80229e270f3437b86469aaf1cac39d8f129a87026c3f387e911d223ac40b87df0316002c03c4d2989da34a268dc0d9192f0d0c0644227844e145c28285070bda17bc6a185eb192e01a468d84ed1c4234a626d8ee69a3717ac74a84ef09da3db264bc4fd09de13b464b8d571a9e34a42af84db0bc2177c26381e50d4a346c4c181af044a27b27c3c02700f120760d38f6701de3cfa25ac8cd1039089e11384b49f0b1afc35b4f8384aa0bc27b8c55f0bbd12d625a855f096a141428385eb09de13b42f085df0efe3dc427e8c9509b601a42644f718a0a141c7b842ad8efe1792113c4b5044e0ab23b6c04101191d9e3b3876d0df12c8603184dd09950ab604c85050a0e17ac27784ed0bde14042af84db0bbe131c264872b0efe1e0c156806900d6349c59083dd02fe3e0639d859a9eff0c1c7bec25505213d8617c8a9b9eee027225ac2270a0a141c27384e31ce6)) (q (ReplayFast.packedGroup 6 0x21b425651f18caa1ada8f7c4f301823bc289ac661226947b607a83dca0bb05e40934855a0ba21528f5c00d00f147a630a91e78eb61a3a8ecc2f723b1443e27f910ea3b3192c8ec919a84df3b1c13751e181a647828f2c2b10711478618191e0a3c707ec06351e1866e02a406484f1003e0baa8efc86d095d477630486f8a35f16948d751db8b4a168c8d851d9918a21528ebc0390c3a12c28eac56309913f5e01684ad00ee14dc7eb51d38a9a46827cfcf9f08da3faa32fc50d0cbd474619680b6a39f137c470c50f00c6132c47084c8a39b018c26f8732a33b00ec8ce4ebf8a123afa8e5c75f0be2171a8e4c3e50e41471e2af8647099d471643888750c7202448e1c111001601da3aac75508d61e328e0c4d10e6546fe029803722be40f488351bd88d2067a883c037220d46ee06e831d01511f8e3f1821ca373199486d51b780da46d632384c6a36716ac2d491b18c4618a437c51af8cca13e28d6c0cf11c146ae34d91a9915a1fea8d3c05309cd4696014805322be1f7c3ee88191d5e139a8d1c1d12095468626d84b884e713f47db4107820e09ca8cfc04709fa467606e83030151466e30e9168a3330e841364ebb80ba3aea8c6c04109f6409c25c8623226e463486d5197830205b41ee51958fd23d9a467c0c7119e03228c9c80911550d3e1a7835107b944a612a9128a323073c2048188a0270d14809518f83f607f41ee48cf88da233a8c6c5ab09f1462e1ad8a189d77035c75d51898fbe1fa4826485f84fe008a36dc85f0db5097e12f87cca22b06c488a915e9f8705e47e151878ac60f728c2c06500ce0f7242cc1f510b1226e89e84f8912f225c44d51838096429e27d90a69fdf16840e8818b1fde08728c0c5a103a242f40c5517f803e0a4a8bec65d1d7945ee0bc816707b945e60e780b2a2ef05dc7b64f07807a3c1a8bac03f0112023416680e6a2e701b41ee44e783a2139c059517181de04428b7c03d02ee049a8b6c55b0a6945ae0598eb1013545a63258672a077095481d5167883e06828b2c6551d79458e01082eaa2c3014c03b513fa27e026a8afc15300ed45763308ebca2b70bac17782a122b3119c1a9515389fe454a8abc03b01b6029a8aac4ff064601140565153862202b28a8c3110155453e4789062a29b18e43f6514b85ea02728a4c3fb05a9451e19982eaa28b03dc09282790045450e092871f024d3e760f685131f39450606a805d1c1f14547074d1b8a2a346a89fc8f1095d44f632c86570df144ee14b913984b618da89bc6590cae436a89ac34d05e144ce27d84f8a2630ac403c512f860a1a2a097c4fb025d44b62ae80f90a6944ae0108290919b195481c412f8c5a2332094c12f003204a2894c30b0521449e17a82b91f26407c7c35125864e448e32d830505d54486006882ca23f05fc127511d83c2033288dc5a90df144661a68efca22f01241488021024d445680f809aa1d3195418b90e8a22706dc29f88da9b6f012c6db511189fe00ec06d910f862202a2882c4bb0972441427c510d8a7e0442864c0412191442e3b586f8a21313ec26e862d204d441e29f84aca20b169431190daa2070c7477151018bfa1f2a87fc1cf08ea093287ec75b0d0d43ee026862d097d43e60648225019943de23587550f2543d63048646a1e7187c45c8880a1e313b427a868a90a322f442850ef85ae24e2876c0c700ca0f72875c65521d31af434550818a124202873c4b509d5439630a868aa1c7136c74f50e181da063a86fc5130bc9437619b8efca1b715142a586f8a1b316840c74ead82f63ab22b4c5690299435e3f8809aa1ab158c0a650d384ce12ba766c04109ba018c86484bb0972022c3118e9d0ae213320cac1950b5216ac76682eea1a313ec314868f0e2e12fa867c0410a9a4272866c4d1099542b685690c4a197011418a80a4918700dc46150c989ba018c04450c78efe177a862c0ef035a062a861c3dd2183050c0a38022a17f3abc05950bd896a1fe405950bb81de062a85cc3d105a942de1588360a16b1c6c2a950b38ebe19da858c0df060642ac00d80a4a15f19a42e250ad9fea418a855c303052d3af62888ebca1531344853c54d0971429630a84baa147190425d90a18972427e38d8632a13b138425c509b80c6008a84cc4f70559425e3af8674a12b15c426450938abe131a7eac0ef0b42025440d8327016a1fd440c801520aa09447ea481b85d60bb412884090fa2206c0c75091a00a3bec1938409016a3aa40c7508f8fea02d2846c24d029e0442845c17d011d421e0229086a113228c2e0508381be420a043d02d010d230e33988c320c5421e18480a4a10b0c0c0524eef89fa3bba841c3031dc542060298ebea0ff06bc04f507d86721ada83dc49d01c2093245dc8b7117541e60dc8ef0a0ef143c0348327019941d61298022a0e70c9c82250718b420632837c5490df123e642f88f8a0db06dc01780a0a0d7012c25f506983723db2833c01b05d54196313862f0df1418e29f84b0a0c31c3c3048632a0bf1dfc3e3416982d23c8281fc049207d4176456869aa0b7010403184dd0115415e75585a120ae062a82cceab0b42063c82bc01310a541562d0905381de063a827c03f209d414631d87750d2d413e1668086a0671214819504d804e026a7b9c0691ee5412e02980b2a0630be47c9417182c605c41ee501d8a1a) (q (ReplayFast.packedGroup 6 0x333c2778e3f258a068c0db9079035e3bcc6c052c59c7e0ab471a84fb1c8e4b143af92c6a537148433984d10c2a12f27c2c77f1f093f961568e3509f6391c27e8ccf012638e427687e91032499404d809f1b020014003866d253637142d0818b031e215c0e781d1081214147f28d2ca537070494d52c58bd60ab471a84fd199e4b1444687e91f664b26932809f0b86360417985a11b8a070493552c78bee392a962ce3f0bd638e428f85210a0e134495e8d2ca58706f493542ad855a38e2960c2f90ce94afe0e785e0a57b01a439952bb886a24ca95cc1c7256f125412452b583ca38fa959cf3b03153dce7558eaf039e07940598dc500161a460d785a103150ab63488df91ee638fc4f982aca55700ec06d8088a54b06dc9328ed59daa17027b9c6911bf213b428385051a5a38fc72481ed1ee51a462f786908f9f223443691068d231a443e78d811c7e4a949558dc5256601a40318d2d18ae134c8df52b38f9e360495881c3199d4ac625091c122251a4627685071a5a01a471f92ab1b8a07dc06384e30f9e360401b853f20f2170445388ab10de1fc48838691255f134c62b52ab8f9e36040d292ab09c6141c6968e3f00d214fc2e088a710de470488352ab8b421f3c6c081a50a7e170476988910a3d3f967f28e488f9f1f3c954c4d32533315c8e68e3e8f9f1f3c95592af1c9613bc3e79299255238fc2838d2d1f2e371427284e30fd23ecc7a39261199e13fc0218e470ebe170c33a81a905e637e406880a4a55f1f3c2828e491c7e4ab627792a2a5331f3c94c92ab911a13bc9548520a54717dc95152a98a0a392471f85071a5a17bc2f68df91192392a94cc1a325511f3e71f87cf03464a6444692a98fd2497c9545271a4e23712954c1cb199d4a963e78e3ea0f313bc0d181b3035241e23e7c7cf13e7134c95347cfa532223443691071b023ecc3f487cf094e12849528ccf09fe391c31a82ad1bf24aa46e280970b4206a442b85c30ebe19a472585f713e54aa694c888d10da441c6c0888b1d5e13bc7cb8ef11a5a073c95442ada532222c75787cf055a073c0f68d2d255302cc02992a7a39a315a952c4ef24be49840da8ef39b8a3bcc6fc52a38abe431a950c56f09914a7e283904aa53b0384127529b85e649aa94cc7cf0a3546960d291a4a52f069c17c809ea4db1fa4757926d01354a560d78dc4a52700cc91352918112022c1509196a37700ec8dd528f8032029a7bbcf7701414a3619b849107154a2e2d381e50bc14a2602084dd11c143162d090c4a50f0c44942c65b05dd4a0e45485c4a50306fc6e2527f8bfa1254127527d903e22aa93dc4ad24f322a42e052779e92147a93ac02700a63fa40598f8700ee116c0998357053623aa0bac17524e70eac0925271834613bc92e526f8fde1fec04e926d800202ca935c4f109de1054934c19f24cf008417750799b0249746e242ad89de0ab471a84fb09fa391c71c8ccf0a36024c446888b0fd23ecc9328d8120f237142d081af0136027c2e180070cda214a932c02f036e026a156c4ef055a371483c8d81220e21bc4479264855b0ab444692658a3638e245bc6690b850ab62d08097094e128427787e910da215c9309107199e360427f81c51c8e18d43258e49055a42c436685f9061a29943358aa88f9f128427785ef0bda38fc6fc8e4b0a3a223444587e9103221b475791071b0222dc83c82ad1b8a392404b85a124c2214c667864b0f9d22de0e781ed03ca34b46e280b30b42000400584ad0b72062a3e7c4ff1c8d076e01684a10b42025c446888b111e21b442b8eaf0fc212b4326864f016601dc03c853d0a7222dc0ec81db07da0a6c3e752639ea212b2930c1af24bf00cc04d50af894200cc29f81b701361f9c3f587ed10a621bc76990af0961469e0a981a501de04444008eaf1d56469a92ec0f7082a067a8ddc4ff2375496e26f808d0afa1322348cd2d019e026c66746898d1213c434852598d4e22ce1558646858701cc161474d85420b520afc15f0bea205445942a780463dec15383dc8e971d2c3a684f8a4af18dc31990a78096136c8535255802e007c14a525386a207ac06552518942134c3e9524f8cc241123ecc0690a1e03222bbc063099215dc04447ad8f5a11bc3548efe8dff1bfc0ae87d90e414936229847ea49704340ae524989ca223c28e52478a0e147490780b4a48b195434647498e921e3a921c0170995490606f80aaa47f00c491ec2fb013948ee35e85150d6948e60da9203241148de2f68518a46b19243ad868c85bb011416e52338fc23f5a41ac26907460afc41a884ca37b46f47784833857e20cc30f523181b207b4126488589ee1a2a419c8851065457e014915ea0df1544837522f8b4e48b60df8ef0a45748a47a49208a453009c913c1b501354896903851aa44705fc0b583dca18f14448635221a17e1f7290fc1af0b42170290ec1b91de5486e3e887eaa433144c0f680c6a42f07941255215893a0e32909d0bf111548462f781d10a0e483428d520f8ffa2252906c88b1d5e412a905c1d1016548262f7851aa40f024444a40f381e61f3a902c77f0bc544560139114a4073d2404d5201804e47fe33991fd9d4e02728fdcf49013947e62d08856a02307b480850df83da437a8a1d1430df1083e1078362907f3abc41f4ec79d8e12ba8fbc01d011947d62d38206a3e7) (ReplayFast.packedGroup 6 0x1122926c339249d1d8e33787628dfb1bf4433c3ef0e41203e0a482088e8704cc1f4880f24991c1638283a288ff0fac37d874308fe219c3b153e98e020e8a83cc46f0f21211e2838779a0f2413239fc73f08aa211c47987789e233c441d1523d806648f447891d6a7cf1d9c3e2536d8b424db479e809ea7cb465444653e3876207328c4c02700a6462403c52e38d7a4b8a9f0c3f50e3a0a1c1dc47ff80b2016c3ff4135826a04cc9df84e301654f7e360876f0d1921fe437887e9e8707840dd8f43014e007427680c69e7300f479c53dd85560d4a9edc70f0e794f667d985c2a7af06d404f53d5807e0ea4167828ca59f018c96753d38076036c9bb53d186c20f9c1b1514b8062452a9e7c2f31f454f36267856d8ada132a9e5c1a701354f26183828ea78f0f74809840f05d14f1615c82f506cd4f0e2f69364a78310540cc53bf81e204cc0c5525d838249729dec06900454eee2b1864507b94ee60df8498a76f0c9c7e553b5a1020cb441fc83f06c14ece18680aaa7630c3405653af8bde147a870c40921c13ace0d98eb2a75b0a8416d53aba40e14829d4c6a70d8d4e9e1eb82d2874b1c241d253a58a16424a9d1c0e121154e861a180d30fb14e7e27882eea73b091c2c6824aa7370d0c3ec4fe786063f9a0eac05903aa02ca9ccc053004e1474446888b111e1fa475787e1209a02cc03b81a3039e053c1245397880a3c3a7fec0171ff94e5600f82a909954e4e01f903aa723018c265538f829e01ea9c6c1cf2717053c2f5824ca713141c029851d240e01e29c3c5a103a206329c2c1a100420ba29c1c841013d4e063fa87e924c94dfe0e49084a6fb002c0c5537b81f6077c0cd5091861242429bcc30d26ef0724052537587620a329b9c3071df53eae2888faaa6e3071c24a844ca6df0b1c129828ca6db06bc0c5536b859a03841c653698642196c9a353678c56189437c5365a4ee49929b1c0cd046203229b0c1ed0abe033426785e3064e18ec9afc7750d3d089e28e82270a414d7624a84910d954d6e2828e74910b13bc4425359808212f291bc505220e3d4491b5357853a18fe301863e83af075c82553558a2a01a432084caa6a7141428f53519dca08ec8aa534f882a0bb28f0c30b2005194e325865321e5419e47b87789fcf034c19b90670152005c00d8fe70191419e19b84ed09e2419c8f0515189fe45429a6c5a10352062a948c03b09fa42727f5c02d09a612b27cfcfeb1f3e4a429a5c03309594d26029927504ce3e1a9a3c255268b1054177534385f202729a0c4e505f619ca99fc2f91f214cf61fd82daa6771b842a950d7836a22ae2e190d711554ce62d38565266f03fc29a533581a24cce0f68ee6a663136c399484985220a541528848a65f3cf40c6532d89160e1a925c76f0d11173e77385cf12fd0eee76a809e82c30f8c925415b82c20eec0ad517380d645ca995c4fd09714ca61eb82daa64f020c2008182a5fb134c02985070fce1fac75787e1016a02cc03c92fd0266116c14d83ed10c54c9602384bea44b014c283922500ed4c8e0bb859ca643008400d812aa04701248118294a63f095414a4f4b9e96026a98ec0530a0e412c3f992fca637069c92f531980d2143c264531789a6320298ac4d30a3545fe00b917ea627141428e5311839e3a8a987c04902560084149530d808212fa985c5070a3504ee09d8100a6131c5c3b9530788e21e42982cd2d1a7a18746a85303a0ca013425f52e3862e4912910c053244201e2970c0ef005e4b8c0c7411f823e4b82980c13f0276008a97fd02d00454bf6269802d00ed4bee019809ca5f3141c05a52f795ca134c5d44b15962a014c56a52f5868e0d2c1ee52f391161472978c7e9111a1472977c6bb24894bb615c8c28a5d71cbc3948596a27f00cc89f52e9828a008a973c641099d4b9639d83dca5c712d43f680a0a5c31c7c1dc52df999e187467a40b180a602c296ec46d08d23e6296dc507016d4b66283851ca5af3d4428e52d58a3a00dc93152d3985236542698d9ea5a31c048e452cf89be132a966c0331e8212b2965c4f709e64b26396872b0d654b1601592b780a601e295ac4f709de02b494ec01b05dd49c603584caa17f014c9234fe5809204927b9c0f502491f4e25087d29de701240948127073247b2694c019002e0532464c4c10b390ab61568e351c7223246fc85ef1c7e3bcc446851f0a0e34a2797c53725353bce1568e351c7223246fc85ef217e13f466787e91f663f9496448c9855a38d471f88c91a5334b40348d2891930ab471a84fd199e49c46c092651c7223241138e3f0fce3bcc27784ed1ee63cba464c2ad1c6a13f466792711b0249943f4888d0fda3b4c85f84fb1c8e38e4277929d0b861d7c725851f0a0e14146968e3f1192392294ec2ad1c6a13f466792711b0249943f4888d1c72138c28f5271a17e3bcc1568e3509f6391c9388dc50b424ad40e3929d0fda3b4c96285c30ebe4ada963c64b0a0a214a962c1c7256a3bcc71c85ed256f392c0b992b6a56b071c71c92b524e23714962929ca56b141c95a529da17e3bcc1568e3509f6391c27e8ccf0136027c01382f918ae38b40b7849125394b160e785a1217e1f9c7578eab0316002c05992b59a5a07b471f527189de06e495a8ef0a17f0ab471a84fd199e06dc0d792711b0141e602990bf0fcd3bce1568e3509fa)))) (q (q (ReplayFast.packedGroup 6 0x6f40f08b2b8cb6499a593c0210331253e32d868e83130624a158ff716922cbc0e08f97176d249627784f70d1d06262508093285624940c48b41036a4a4c90d87e900a222347b191c1169d24967fb84a101262c9c94981b50fd2486c44680511ec6470459a418983122cac1c981c10cb64da420a934f27da02fc4a7892505ea06d45ad4b2b9fee2cac0e08f9717212fbe02483b1263d06260c4943c968749dc04d4b1b8aba1be2569c51303da032a4f3c3a9051d272e07b81a0935f13b427a868e92df1b7c377863692db1f4426749679eca43b20a3c3430a2a195491d8c970d6e0e241c580cb028e11c41fd8ea48fa31cbc0a483dc8da711140c8844c877b1dbc3a44271838e05c412341898cb60cdc86e82eb003e09c435e86c10312031406485130cb60bb487b82eb04b21f449a783bd07222dac248838505b20fd4201896712de25b43cf8bee877b11a41c8820b04060f1c16c8385084610840da89228313196c19b82eb003e03645b5943f072e0e4c01981a701361f9c7558189039e03342898bce871f0e241c582c387f60b62138c65b066e0bac00f827116360322138c0d916d6036419b94130cb64d3c175825904b6007c17690dd06aa0ef4369838f0722129c13883870916109421184210d121a3430a863709da1b7438780cd036a0f744e589e7227e04f416189ae84e31f441588ad30c2a09c2569c3910d1206d489d427184e22b4c5be4271872a0e440198ebb04e22d7c5a4882f034e1fbc04d4ad395a62d6c5a184d3034e44fa75dc395072200cc1388ebb105e134c3f78acd27962b2275dc39507223aea89cc65b05de478489c513b886210ac4f24ec7a49a44ea75dcec704e12c6e27694188fa31f4458d942b1d7613d4a1fc337269e2d42a1ec7d11635506632d83370d1a0bb4212838aa6db1d6c34451ad87620a3a030c0e100c109be01c826e8e7f1e6439f44e7834a139a8c0c1a9230142b601d91ac832b13dc0ca5059806e42b27f7c1a91fdd415e04b90589133025c82b47018e022262927cf25249d1d8e38187629e7f141c79f474384221d0a970c1af26d911fe3d2847ea4b7018c92d46ff83564b821f8c3f10dfd15de26f8576a38f142c8e343e580525062102c3e504094e1e0d49386a34f00a48d34175807a05d291dc343247515a60358568a22712848895063806e418a46bc39111ad504e1879412a6df00fc9b74f4381a23d0a9bfc0df26fd4d1e1839346a5cf143497352538a2a494a8b6c5a322d9474e02591d2a0ab06b482a5029a05212ba7c4c5131f11478632d91e0a657011c995532589fa4c9208fc3f7023d50ee27a868ca87312bca1bcf5125b150d637c83b3052925f64d4897d0f4a26aaa18d4310a3950ce0708491071950c67a884aea85f11841a9542d8cb61a32a0fc5b10ce14f062d3925ca4cf10549338198a4e747345e7514580c6137c783803d01ee008c14f914495c74a4c153c7e9111a4eba0dcc0f702d212440dc925d082a0c0427b93ed05de110c17681df003e006c1d582a695bf0124a0f4ac582f249ca3eec71d0c611f463e880630fba1ccc5e747d1977e2b8ca158ff715be2b143e88ac895c7141c01984a1012a0e5c1ca80530f9a486c435888b15c52b7e5df85070066128404a8397072a2b7c3e6921b10d6222c0da8acd15c73fac2dc931495bf1f7402880530e662b7a3e8cbbf00662b8c0dc80f70a0e128404a8397072a1f443fb80b3039e4f028a2c03d01ee3f040b781b901c2023409283f5228a0b52a15c1af24c23cf4a1547dda85a137c3ee5177807a45da7ebc339269d1f760d781b70346134401984a1012a0e5c1ca8ae30f9a1f9c3ee886b111602749a584af0b724c2c5978b4915b203dc7eb80790092099c5be4ae380a62b8aa16c4d10942025426f921b24be3fdc02987e70fd22b645628eab111a141c904942b15be2b3490e8ac8a8570e5c1c990d8a4370e5c1ca80332436497a39ac7350d6550a607b93950045509e3048e9ca84b05c4939542389be3c1a7fbc033072e0e44932853f1fed4dd60249374a29f00cc8a79264a84317b428f541f876241d4a0ec1711fc93fde0db8ff70fd5506e25088da8fab141c2508095072e0e5402984d3005a14743ea889485bb13f416e4f5f808e3d7aa0cc3970722054c08747cf8f9e4822760c2f7233505a60de8ec080c30184044816901150186030805f1d5a3c84047541583ca5052a0bc301081e0cd417454158b4e06f40cd54138cb6504620782ec9f8300f47e0540f865a3b72478c8f120d950368cb808ca8170be4a04d3af1e924f5a798c05d01aa3cc2a03d37b07b9501628584f8a807066c27980c6a803407c03d53ff80ee4ff622d829b026623aa9fdc1bf01ee3f5a9fcc5c30c92479a8e1c3230d1d3dae0698c96901317bc269802d0a7e054c0d98f6b012220248e153f7837e3e5a8b8c1a522e14fd67d98f470b8213a433950938a16157c84990510bc546e603493309fe713e47f991b8a3cb0c9c8f2521d8b4e48729f9c65b05d543ee27d90faa13b010484e520d8a0e4834904426f84de12ba9f8d10702b94fbe2af8594a7d3141c90451638cb6458a968c05d01ae325a8e4c59f1f5d226609b91c91132156247cc4590e8e103447c8776840b4fa410292d0a7db03dc0cc507580da41d29f5c63709f618ca259c4b30aa5493e3c8884f08ca) (ReplayFast.packedGroup 6 0x441c6b854db81ee080aa6bc0f922d952ee9d88e229efb18547be53b1a7622f9492494bb17154ec600194bb29ae3d8c924888d10da3fac37982ad0086072c9d854d79ec6223444787e11c8e0ae403d886d1d22054c0a78feb0a6e535aa6cc0f5278d535e5f08daf0086059c18681cb015a04a409384f107560084a68d01305d5533e15c8204a977000ca6890251ec62234447886d0fc2533ca5d8505005a21b425786151fd614dc25094cb1f7a51f46b154cf805a223443684af0c2a3fac29b94cf299636c2a69c2570c25534600190251ec600b4446886d095e18547f58537111e1f84022831f287e44c4a67850f1b5221262af84cf05522122a67c88d10da223c3f094bb805a12bc30a94baa9874c4c74c54bb82a63df403d400380063122a56c04529594c4604b94ba800712840018c8124923d8c446931118b61414a3e94719f7a30c2988c819069a19841868fbd05d60bb49888c30a83f01a425553118352102400f931120e1000ea61902500064c4c6414003894e000c281850518fa42de03494710957157c2674003a9a6000c01b84aa8cdb192c33a44ab911a224c4218fb3094242dca6884ab09d2192c33685ef1f7a170c0d48c3e895721b47a384a110ae523430a941f095542dea6b864b299e30b419390b7292d535e7a388570ce618542d0948d29ab3ef460e54d3911a21b42578615095a14dc25094cb220e53466168fbd28fa30727bec2b1008a0c247be54cf8c923f22a66c7850eb1532e022831f2995530e02284a1204a321c2829313111a2064a668003000a00dc6158255298613a43249005081201a401180f7187a06a40c754cda626223443684af095a185429b8045063e441c61594cb83960ec4a64c12d298f008414a4105820a1f32a61c8570b3e168463d8c3d03ee48b2a60d45319ae53047cf8cf52492333aa60ccc70a1e3e7ca6094c728da03ac67a9495064e33dc989888f0fc2224c446886d005a12bc30a94c30a0a192c456869b0c76031c2678149005a12bc30a948d060e329c0a9807b05620a3c1cc83a92025530e01694c2a98f51b4a62c0eb0fb1530e1839130a98351b460254bf84aa0c1c1d48294a97b21b47f5546da8a651b2a5dc5a1258d52e64628676a96f18746fc54b58c3a5242a59c0fb004552c61cc839d052552be30e8e2ca95b0c7ca5254ab800a4d32a54d3131d2d529e437888f1ec552960e580a4a9470e641ce86e50dee18c41494165807a059407a8126a9430174807549f81ea3f92a4ec2cf058e0f72a4dc1c1033d28861ae83591441525e12a9496a933008c07a9012a8d3050ca345497860e4dd2a4ac3071f45524e3249372a8db0174a3680cf00763dec8e74f519ea23b42924ced10072187417b886f249240a2a48c64b205151b6584946ca0ef073c83b548f80420a32a46c30717dd07f60fe948b86a23dd20cbc50f11de0d3412a8f750286065aa36c4df0a1e51b27cfcf9f28a7143ca29510d835200b40a980ef2219406e28981f720360682a44ce391d823a2250dc2f7143542ee2049070834b069485d54838b42520aa43c06909a6521626894429f3f3e7c5e084a725ee01747bd803b1611229611088a50b8d52060df80f7008a0c7c1d88fb7014a04942778179245a02eca40548383521702a40c0f7008a13bc011922d04a621628ecc4a123b151fe01e817701ee0704093526b84aa49aaa3ec0970b424ebca3dd2c7111551e618f9374a8ef0ea41465475a75e2264445526b882a0c1c1744fbd861a10540e1926b256a3ef4056547381ee06fc093546f81ee07047f249cb8b4e272aa33d4671d813e7e28784d1094e01a4265946f1f3e3394a3882d7094e18d47438e5918e238e417b861d0572286e1868a1aa8e30c2402282551f46212430494271f5318c438e828c9f3f51bc2688f9f19c9065e1a68f991f52065c96e8202a8df134403484d3288651b67cf946ba39a33b2a34c469032e080a7cfc05d019e00ec7cf50ad80d2132c26488e1215a00fc6674a6194ca15ac53054678d36220c45f546580ba00fc7bd4d59836e06bc6ac485f8516217a895c0192255518e1cc839d0529518616583ad051d44c602891311ff9517e0348ee70fb213e476f945d8bae133a8f1c06523c5516e2d081af0b8551661d881c728af1244226545589de13dc34648cf81b201a477381e7119d514e396872f00d2133aa28c1e1033949e629f9279220d031606c833f03d60312a27c5a1187151368838ff52189512e2f68c7e8de714fc6c0414781b20d0c56992530caa145435e86b7028e0e2c379849d0f1d23c64789106a89300cc8fdd1fb0a39313e2f68c4ea25f196c89741fb8ba6176c2cb416780ca07ec2b080f502ce0532710c5ed1c41511e0db8d70a88b1cb426754438e6631e2a1dc4ed287551063608513068619547e6543f8762408c147814f056201eaa1ec4d1257950ae0a9915f0016043aa0cc2cb13cd4f2e2d08ddaa4cf196c19b82eca477170c2e384e30952146a90dc3990736112a89dc39f0736067a876c5051b6140f60a1813d1fc93fde2698049051e0a5415880211fca04b40a7853700f640f47f54189861e062275dc537077506260c4943c96b703dc0e08b5a992f03dc5adc049076204b25a8c5ab22352d3e02e8b2f81aa3f020c4c189165e50ac5a84b49852a10ac3474b41895a2cd67a88520965f)) (q (ReplayFast.packedGroup 6 0x39940cb80330a3a22343f4886d209a12bca5786151f3e35cc0d58dcc9bf723547d18515006602743f4888d0a4217ac6fd8e5e832f065c3008c62a87f1414a2453cf82e651b29a5cf651ee9445e00181970c0202640758fcf1842000c3008e6511aa00cc28e888d0fd221b404d84af0c2a445c0d88e02a22f38b47cfd48d1b1518060018601006653da726c7e9111a148417c92cd29e214726fdc0691c99180600186011bf63e7c88b82f51c8d3e7e034834d29ce3a426fdc601032e000c7cf8dfb0066445c9e7809b29860bcc446888f10da1f8401984af0c2a4d2c29b943f295335cc6d781ab1bd94f3e7cf80330fde1fac456886f095e185488993cea7ef199417553cfa91a01a48768db327ee36a288bc0332a0937ee0198c87262622343f4886d013612bc30a8dfa9c5f17f47174f9fa79e143c0348033013a1fa444685210bd63a44726c1ed0abe3e7ca734dfba91a30ac0d58c3d1ae70784a6e46018006065c019809901d618047e7950505ea31647268dfb0ca714149154601800600cc0cb9503013203ac3ec950505e63b9c0e7850f00d21b1c64086010fd61fa43f0886f111a4d2c25793132952147429b86151c5207dc271943f1be22074876460193060c9c12e80330136541c2829313111a224c4368843115a4d2c25786150e0e35cc2bd84cf132218ec15586470e4e14945ef869b0c02194a6b9c53703460c9c48d810b222e25241b282a105b60fd410b8ff71ae5445e15891171b5d541e9498e28aa0b02743f4888d2985540e0cb800329ff0264507c0eb1f9d065e0cb80d509be1f641a686c7130523864368ed0832f000ca7f91cd1cc22354715800329fe473473081970a1e137c02e84c90ac6514c01f946511c21b1c9ca8e03141e223428e95018a0a398a0cbd1cd0132065c46a8e2aa9ff000c01994f729f9283e01f80330fd221b404e809b095e0bcc30a8291293a020c4df8217041a2a0c2318a0ea9fb473474854fb8006473404c81969f470bcc7d18e2ca9f318543e954f785f24d0c96687e9111a147429094f18b6e4cfaa33c61529194de62f9852084df0e6c1ce8f988007000ca338f4304de4de499a8ddaa6f3000ca3380d104de53c49bc8017008a010c90c8ee7039e38dc6ce861d20b3168482c5377808a4ddaa7ac3ab0251500e01f8f309e87500c7a154f3838a0492a78c26f1d0d539e28981ed019953769a38415299706f427b819ca8cf09bc67253178a9e0edc095426f800609bca7384d109a64c5ca33803b18c5519e7988c6290ab192c42a5317a996134c26880d126f2005c01d80452432537498b850f0fb2132c193863b18fa31543259466a9db192c34d54e7800609bc06894cb29ce53b49bc8017008a500c90c84a11c56398c6e58ed1262221aaa77c1c5014953b6a7394cb01a24de400b80452806486492484a11c86370ca75d3132622222aa74d10711525392a73c0d126f2005c90c8e90a807005c00c80d103c206eca0154e58b4214fc0d685c0a9c70eb409454df8c6a2672a6ec505266a31f29bbc31f26ed4de60689378a9970344707801726f142b6397872b0bc52cbe0688e0e84df000c1378cf519ae134ca6584d10a1e01a46028b0919ee0354597864b215a329c30e82f71185535e034873319d9532e0348c0501aa383aa60c5ed0a4152ee0f690b7869a3dd2137c00304de141467b90b7111a14842f585ed19da33e4717c1ed1c5d42de436910728a62c246768ca703da17e40b994bb038e42daa40c17328f3071ca36c3b1025109be137802d0a3a223443684af0c2a4b7c883948d194d4fde28785f926c142de24682488ca319443294f9f899e1ac42f14e2f8efe31962af85e284df09bc60242e1889a0b84223426f84de000a424c7290b3509be7ce8cec80073e7ca368003109239647098c711c5e3a04632826f1c6d319685b8c711c5e00b4632947910d621d40288eab0122010c7bd8bbd2902376c0d493f6a16f31c47178df31b3938be85b8e8718e238bc1378df4a8f300b4a3c53f78b42530285bcc711d0e09bc85b8e2f1b824fdc6f98d7c9c5f129c7175479a8f221d4048807700f2053c15891eaa16f31c474390b704de38e285bcc71216e51e4435887501223aac2d081a9005a53060e594971f6e0ac42788079200a002c204818ea8f300b463251eb83960ec4a3c91c580423f9285bcc611b3d09be0168ed10c3a0bdc15c887504de02448f54e2f8a2642da6f9c02d02a6441c29f81b3238936f61d881cb008a04a4096814f004201ec158947898cb12bc25686150a6e532a630d107100f201c8864c4388ca1e42619c54729ad21266728003a8da3e7ca60800329be2124610c5051ccd212600194dd29be212472f8c211be64b5c7684c219842128428e888d10da3b447f58e2f0a7e51f46bc93f71b79212600194dd29be2124700800329ba537c4248c21005a1474446886d1fd612bc29b86151012532c6c44849984214740168513008a223443684af0c2a01a418f88489843310c6328c610a0a12842f78519111a222c4369311220e30cc9fb8c20a9c322347b154dfa9be537400190251c0600b4a5794a7a94e12baa6fc00318c553760018e64a97701a428a81fd0abe059c1ee93b18c8a133a001c003297649249d88df880074ec40019313204a3892001c00327622234016886d095e18547f585372996) (q (ReplayFast.packedGroup 6 0x129c0a18333206a4c1431a904f09a203840be808f06d2255a827c0e1093a544a81ac4d120530384166908a9a931ca439587c8866700cc04984a123361afc1998d4920520bec81a92051c7a12bc325850910d6214c2d08e372a76370281ac0330126128496c888d111639243f4886d2a564b1a814c0332a6648148148ead8c963a226a4c3332a6a00cc3338333094e4c14257886f111e21d43f8919b0d7e050c070849d20520284272864b0346352428c85eb20690cce8cd86bf0286038424e8667094e00fc16694912a1a0bcc1c2904f04aa0cd41998f7f051a0e6438e8ead2a371ba4318504f81c20b3424e8385007e413c00f8ffd051a4f541cc871d0bfa18c483d86e908da40b2a86c0332a620b34744864b20521854189828f076223c46cf5491a9220bcc0a180e1059a12741c282cd007e038458e8b1f04aa0cd419993d52a3552468cd86bf028603840198d53292218544788d0902de0ec41899255209d466e0a180e1093a466ca86953905e60bec1c58e3905f600cc04984a10a0e0ce4a968e48aa7354cca78550da3365434a9ac2fb1a5954368cd80330cce129c98281432922038424e95351aa5466e0a1849d2a31050e8cd81432a1948069028e391d120bec3259200aa1b5434a9c8c70aa7f488c2ce55398bfa48142688033094e38e417d8f930fd621bc258853720c64b4c0b985950abe39faa88c2fb18ad543646a8e38828754448cd950d18e254e42fe84d10d7e12745e28bc11d12192ca9f82f3028554fe744850900a613447c987ef0fce22b475780b3039e424c73f55398d7e54e2a9dc1e5037a10547e9553984ba0d540198bbf18e22f0c74488eb2a720272475c50900a61f9c3f58eaf0fc202cc05a88eb00ed5436a88919b2a1947f601991fca77714343e587c70e761e048b984c92776132aa90d521049d543624e950d05e654ec2688bc5178217f40a1c14304aa367ca0b914f0c2a506473f953da2e61ccaa9dd50d2a730bcc24e91131b3e071c5f783b10c2a110c89f84152a6f06bc6ee550d893a54342688c711f261f9c757924d1d1214247f4832705fe41141c38663058a191c9d28e7eaa1b12740198c711f26014c3f387eb1d5e1f8403c82b1249a3a24284950d016954d619c9512aa4304f41255511a336351a9ffc31328b14b9683a83dca3371274a9093ff23360bec62b84d317d61afca88519ba7fe00cca908355013a1fbc46292e52a6a134c641919b18ad54d601988d517cd4b96019809d0fd621bc25386bf2a66134426992f715ce315c8eb85fd0a1a14dc19c86610d6a1adc3228781244616542ce856325c954ce0199531813a54be3f4888d25b14ffea90849d094e097492693ff05e654bc26992f715ce17f40a192d315bf54c430a914e82870954a0b949702e6071c56f82cb058a09240a183dcaa630954a0b8ae709a250648b99442aa5f00cc283809309422fac641952d8c964b6444687e910da215ca95c09b0b6612b25f5c0330a0e4b643ea888d1126222c447886d115a3abc3f084af24ea19ac34b8beaa7ff5484926825d00660d5404984a1013a1fbc3f387e9118a22345f384d3190619b496385af26a52f9e04e87eb0fc21f9c7578507295e2f9c6418beb00a63fa405993ff00f15486a9095272a5323546965525a626354aa90d527249a5484179952510ea1fc4a82911324c2343468c921d1a99549e2698c14aa4b00cc60a84d3220e12bc68495238c2a2fbaa90c033182a354c26994aeaa3f2d440d0551d83ca537245dc7451175498e931851caa373ab4043551985fe4daaa8bc1cf206d54560d79188aa270c041c5551185e600cc85f8327070e0ac49c451f38a6e47ca839c64920e63fa2058c1cf064e02c2a87c1cf049123ae099845b065e23aaa86c3272a170bfc1c35509836a402e3af900a8d2f1c8c3928696a8df0ec4a37500785e23f4480355078356026a8ffc64b23fd541628292d6a95f14148fd5401857250048a5548981ea04b2694c3271db91a662828e48832f0ac41d0828e8007065c72c8003006634a49a187ef118a1a6417c91690c2a52bc0cb9488a95f000c69482f9032e52bc73f54ff8bfa1f1aa57d43d11e11a660cb8e89032e1a641a6806929ce39fa8c8cf7523220ba234cc50f00d252bc0cb8003006602640758ee70fb2073c1938e8705f24d0c3f788c529fe45a430a8c711c261a64a44cd9f0d265234a44469980664d0c3f788c505f245a430c884327a20d8c32592c11d821fb47da87eb100a22b40a981b1043a23c426884a90996045c31d83a30e7e1a62a7fc1971d12000ca5794fea9b703d4a6d5503886a04a2a7dc1b70ebe3ddaa7bc439049104160828076a9e348143e94fc380923f0aa76c0eb1c1d530e42c8f74a95f47340cb8e7ea90f11ec110546d873204aa902c61d1c7137ee2fb92049a53065c74345618ac234a20cbc19709a637ec6318dfb222f473472f4dfb8006065c26984d11bf6445c268940380d2510a88bc033280603540be808f05621f641938edd1c8e0be4420c841268537ee0cb8dfb290d3e7e28294ec9bf7000c6fd9117239a386c8e6803326861fa444687ef118a3e7c71f5117a22e4d068e68e1aa22f000c0198dfb26861fa444691cd29f63a4c7d1c505275d3e7e30e9341275d37ee0cb84d30c0353f464041978006180488b8e651bf630840018601222e) (ReplayFast.packedGroup 6 0xcc13a83b126ea185401084af1fca21d40a7809122c1065e0d58c710356050c0198e1311aa38e47e087d3013a18543f587e1100a0bfca468d9f0362054c0cb50bf856209d27e0c1ab0286384c46a8e3917820d54333803305e63f047448255265e351c19b904524d6198c6ee90bf034e367c8c8809aa65f2efc5e181b52a1906ae0d59379265e00cca57924d19054de60d588d518ad4cbe0a18033094254440498c49249a320c32585050a3a22343f4885701363d9c2cf81a71852497461d4ef780d20b143228ef6a4a317dc86341ab83564cbc9288615287e050c92682ff1c4a194ca468db0a65f00cc04e87e9111a50fc92888d502863924a5b93790a1a392c71f8fb18d7e2fae3bf820c92af02743f4888d0fce3abc28389b72096084c985420d86723ec20d5c1ab04191f5e02483b104ea4dd401082571dda04b2329c0330362054c7b3913f0fd618543f08805032f01ec0cb942a8357255c5f582f304aa0ba41cd90450cc649340d586670ca649ac85f82f31b621f5c6f781b1232303bc3f38eab232142fe12a84a7009252341d894970c2a3bb431882c5059644fc36e93c7034652225f5d24d12ae06ac46a8beb265d06ae0a1924d00663894989926b111a36e43f4886d209a12bc0d58615291a35c24abc143064e42fc4ab8327217e493419b932fa65e34249f29524a65f523456fc615265d255e19b8d22841b544c10694b905e62b7ca8e951912ae4d3c20a913f09ee068c0ce4adfa9720bcc56f934f082a13dc33082e912ae008489f81a3033d547614b801f1d452b7e10694b905e623540e795190a2a1984176840915be4cbe0da913e95bf2b7c6e28faf034e167c997904caa3323540198957095e44fc43781a7111e4c4c6e349578ca6255a106d4b9006654a410692d8aa27235419390bf066e34b2a5cc8d5028637e2a48d25d09ee4d3aa2bc3371ee9506630a8ffc8faf41347b387d6841b141c446888b111e1fa475787e1209a412c1069160a6d7169c969c5f7206d4a663ba900d0f3e1e844cb523187360e74178520586020baa900c34323ff03643ec4ad381b24a3224bc31328310cfe06c8ad3067e17e40f690ad2432019c289922312ce125c91851fd9f3e22b4449931297cf036419b8ad2828741240a14adf8c3a0ab24abc61d1c910da63af866c82870da49268957240a2b7c0a18e8b23fa42ca533c33906020e1a4cec301052d255e56f8033013a1fbc4628667094e18d45f384d309a2050c94c861d14ce03840be8957011e0de44ce4a67a16632121b4ca6717ce134481491ff18e247fc5338adf028600cc6a38e8b0ebe0da28ffca6717ce134426991ff2052320a8ffcadf006647fc30a850517ce134c5338adf0286199c01982ff17de1b0c642809d0fde1fa4462888d0cda147c3d3849114ad299e1808a66a3db52e43f74a6795be050c33391ed0d86199c253863514ce187462b80e112b147b65f384d3240142be16582c523d92b7e17d82f317ce2b7c85784d1249a315c14b817d01c24aa6031801b011142be2698fc1a49a38e256fcfc109220bec1798be70286199c25386c325524dac96990af15ca2b7a857cfc117ce129c17981430cce1b0c24882fb25524dac969809309a6351c7448509215e39fc2d0951d1bb94aa69548e38a83b3b4c2e2530980c613327e0cbe705e60bec0e384910286199c7e083b128b2110c3a79308a7271c543b953098762071c0b9930902513f062688e3909a6315c03180e11f81448621582ee97df0b349c94be7a83a2fbc0a18033249a515c189849104ba0d5433386c326d62f9c6388bc3177e0ccc7444befa8ae2fbca0e81432922493424882f306aa199c361936b22415436475809aa93f2b9c57283dca24309740198e891b3e2f0c5df8c710a1223ac04d912103560c9c9358ddca923493424882f304ba199c96c8beb0d8622349b5886d220e30a2a3dc9eb0f4a27faa2bcd47283a49346a98bef1a12050c91b8d5497df5074a2b94f906262fbaa2bd41d249a00cca0e947b292212bc437888f10e6231417981c70762515c3ad92d91d1219c63258670a9230bcca91547ba83a2c7458f8255292e071c1d8941705960b140b8949f07b902c602991611f0e053c158824701620e12a0ed5292a72507417d8e38a83b00cc04984a10a0e54c496c888d11161fa4436809b095e12b433585b310a54d261d583dca33751ec98951218066024c2508fe90fea1fa4436809b095e12b433585b310ad422e436888b111e12bc75787e1269141ee3ef87f524e941ce3af89a2a09f0e641cd8442a087141c96c920f016d40d627485be9d5b119ca0e49b79f26407c8b043699f263e443f787e7118a3abc8398674866723ac7c94275862646b20a1c143066609d417d84d101c2127401985fd02fa023c127907b059a068c0e7809b038e06f43f38d811b8a3aac86242758666050c1b482750d7e1344070849d006617f40be824f20f6023c0d181cf056202843f787e7118a3abc8e689b70c3a19cc81a8eac936f0b3471f427582fa199c253849d09a2546431a80e10066023c15885fd049e41ec0d181cf01421fbc3f387eb105e3abc43791cd20860c0471f861d23ae09d481a89b7021a367a81ac507224202ca1b4c3330286038424e8667094e40d498283690d7e00cc6a99169118e17f40be87f1049e068c05043698cce))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c16283dc8c0f074479d934c853312bc25686150a6e5322030c06113ba0a6447895331b3d0a664ee89d900c20a621f8d2c30e621a2a14cd1131b3e444c0c4829905e626b214ccf491ae22ce4283803318520a643039315034616e424883f093bb01844ee4a63a20e21c476986390a7e513407794e5039e4e2c08849ad80664b64446888b0fd23abc04d89ad1e92511a4d6c03310da12b488980e100661fa404d81a30a0e12840498491035e16cc6b1885702fa19244d6824693bb444c684429998522ce414c49d980c2021c8898dae935b4f949a746078066325a1f8c09109590a66019908b111904d613082988123014c435887510de3abc048888f29e1018603083f10c0e04d2398c65b1fed181ea998fc08667018c26f808d0e7a167209ac3f100c204d4a998c70826b040c030860707e20ccc019809d0fd61f843f38eaf013254cc09a80e3256e0ac418291e50712142419c8e88826b54cc019809d0fd61f8496687e71d5e26dc95b83ed029e21bc7558537041639fc90e85f90abe37742cb81af026a1cc49f8880b1e0215644d64333806602743f5886f095e1f843f38eaf259a0624250809306aa1af4a988e8918e22f0c2848333136e014c95b853910c60aec159826102a203cc3e6486387da014c7f480b30536218a4d6c30514be29a42bc8a6287e3181c03080331a8e02743f587ed0fd221bc769888d095e1854a3683f11a4606d42f7923b0eb60c6c34443f18c0e351c0308033013a1fa4446946d0fd621bc25786150fce3aac96681731a9648742fc8d15035e082c29b81030636071c83d81291e2e16844ec89ad13ba17b49df83f0a28717e49f7507b8636492a419c5051a99181e03080870c0e54cc7434607810e354214cc2990c0e20ca4abcf930066255c97e40f3a346075c07948638266116c431504384b20bc2815c5470a693fde20a868d0ee244e26ddc1af1b7502c612d813d228501860588ff700c23d247e0d1cd1cfd3db60e8934c80c33fdc058803d05e6021c7b68e8717822f1470981c701c205bc248824f1f8240ac1c5833500c140ae07081c702de1244127803d06de504c030cf2100c215fc0b24fc182de00f4815857f011d3db6821907b1f823db285fc33528253f0601981a31f813db60198fc1286e00f401984ad0a6e06bc0bb8f6d1b7141ee283803d05e600cc0e380e102de1244123824f039e17ac985888d111621b475784ad016e14dc1939163024d410e01e82f3010e00cc5f28be11c46071c070816f0922410c12785eb2616223443684ad0a6e05940938f210042505a821c0e102de12441238385039e410a7fbcff70162348c6a380e1038e05bc248824f0bd6091c0e78b1f163a021c6a8803d05e600cc0dc8d15035e41ec44685a1217e50cc1c583351e42059429b927aa17f1af428c85051aa541ee019881910da12b429b812701da1a4259acb35095d325e89f809b23121fa4133907a816302c48ef8f4918e2325c0da913f2312185485f4c979c7206d464b51df81623fde6a38ef1806606d404d87e929c13ab69b6923a992f50fc89f41ab9d5e4de2058c2f3006602c412e83b10356348c7098c4916de2dac283907b0fd221b404d84af034618547fb41ab992e0ec417980870066071ca2c84910886413c8ef876f03561d3c60a8d47163e3fdc33d9367071a0e2c07c82c51d59325e1d882f3010e00cc04c80e3038e516424884430e9e413c8ef876f1de206ae94a8c7103564b4415887df231221b40d784ad1bba14dc64b5295838e0ec401992950c2a12bc43a886f0122223c98594b925a300cc0d582b1256d4a560248295004205cc7f24ef18132038c0248c151a8e2c7c7fb93670c2a03e489f8fe5025a06bc115852b1de234528efc25d05e600cc6408bdf17c63a1c6a88ff70a0e18548ef907a816300cca4492d1252a12bc89f886f111e02c496c8e12816321d4048886b1d5e068c1798033092250dc0588c70a52b4a547098c491bf2099ca4852d1982a351c6968b1f1a46071c9685489806602640719489252a12bc89f9437178a06e4a9b54f1a2c2141c98580b3029e17aca875295a52a2f1471c8c710372099ca8a8ddca52b00cc94a8fc0a97317b46425295a52a099ca488ae7037206bc61d549180664e2294acb8b03724a52a44c09901c6071c60a8d471a5a2c7c968c1b91a2a4b440d7913ea5a334540438d5105e6185413381af24c24b443f48689111a51b635e9524a3cb4adc8f28fe8a71f170c204875b08914b4601984a10136236c3f585370fc24e3c968543f84ce4622a1cceaf1fd14b4632d812908560bbc01092d0a65f06bc68b52d18036049a8c8c4650d6d0cf619e932e95bf0e7ca364087894e199c0cb8adf0626021c8c84adf95be53c40cb919125a22b7c01988d5295e39228c8d191032e2b7ca7c8beea8570704778519195be00cc46a8d2d2a6238e2823c399073a0a3206bc51303ee031a043c0d7010d2b7e0cb8adf1db3035c8234087859a525c043413b8cc23b62043c2cd007e2fbc12a941727aa0a341cc83b30c621ba437a860b010e40b4011934702752b7e8c8942b032e2b7c5f7542ba322065c0a180331a46384c5f7861528714f960e79379864e02da997c34107b9410e1939042a3230bec0a18d2d1bf23d2471c4fc1aa5e026a7a4d3e91e924a4a3e9c301292109d619c8f988357) (ReplayFast.packedGroup 6 0xe741cd8f9917e92bde446888b0fd23abc79f4af596da013c1aa8b4705e62bd458e850715ee3cfc05b87ef0fd2210c4468363042a147a57bc7f50ff63abc3f488431116027c1b182190a3d2bd64d98af715de141c57a92c3016d2bd657781d115e91cfe39f83a297af14547518fa501952e3e1798b2c970717bc01b87cf0a7e138c93d4b5d861e2cb61ce839b2509255e2698956936726cc0278355165a00ec02e8f7a965b0c345a349b3861a013c1aa89b3168d2bc6269924893672b7c1e083cd009e0d545c182d315e20e741e7839f00062d745d78b7915ae0bdc15c80690046010c0c18b2d02a626ca5c1c045009e0d541e683c1073a0e6418f8b5785b60a325a9c0a909e24012578c04f06aa24dc1868af100ba2d1e1e683cb073a0e6c17482ef0cc20d4a581caeb05722e3a578c937073a0e6c77182e9017a03a256fc39d07364a1a16ec6331d3d062e37b86e5073a0e6418a804505ba18c414a404f972a013c5b68bdb031524de0238f7a8317062c58e41ab8a9a4caa0c5c50715be2bc40e881a7126e06ac0c5809b15c3000457041ab85e60e741cd849300c606ac174943f064e2de405b8eb124bd06ae179839d073600c404d87e703560ba2570c0052301272e446926d111524de5788adf034e141c04f8b030fcd062e57881d115be069c3f38eab0a0e3abc059800b0316167c02887e9111a211c1e583cf030a07fc04c80e315c24704283851b00c224dc26d89ca968b141c5d181a329692bc65a98af115be2e8c0d1953307360e7c42381cf0342169c5e84af195be2d1c3f38af11746068c04d802521352bc65ab923f15e22d125a3ceaf0a0e54ac05981cf17ae018ca1f8adf17062d1a5ebc39b073e2d5c7dd8bd6aa5754ac8e68bd6aa570144a1f8adf17522e0ea95861d213600fc8e68b82aa570f2c1ce83cf07360e7ca95954b239a081c0d084f706020bbaaa5d14f1645552618a8492aa8f0c647af4adf96122b7caa38ba316a5551e0e18b52aa8b070c5d14adf961207442838adf01de4d3425a8891275d550e01d909a95bf0744283839d073e2b7c01d802300a255060598eaf1116141c9d74adf95be54d45634adf83a2141c02185ef035216845818823114608742e0814f0a6e2b7aa9ac50703a2412c961ceaf11164eba8fac88b26a509d61ce839b04e92f6e5d98b9496073abc755860695eb073c1cd839f15ea06842d38b0297470f2c1e7839b073e06648fa913a968f0e6c1cf81cf03a22d1c7dd8ba297670e741cd830525092bc617f849291ef0c9c7cc465389a60182249c2cd2585013e5b6804f23722f42027c8f7172a124c76c92f71db22ea40278ac110122bc2027cba91db20e741cf80690046013caa08653062e444c56385ef036a4a4c915913f0fda138c87686151da61af459dc6890eb6170a587c0871611194e76c8b0f15d22cec17f8652892723dc2498b9493971bdc1e685eb0be62ecc2af90c7238d124e5848ba909263b641e683cb07820f3ca4f84d30bde06d4949922b0fda138c2828fb51da6170c3ad806913960d0c7ba81cf043e11d41cd8399088a0c6c5f049cb8dee0f348e38bda8927065c76c839b0bde54d456b8ba315fe2ec491489cb036a1fb45a38ed30b42516c805875b17661afc249877f0bee1f1aa9ac39d073654d4aa0ced925ee021a47bcfe71729227647b889d0aad54e61a185150caa1af435a5535aa6a2c42a9bc1c1025954d61a18f98aa670f341e583c1079e527a7a5c02f1e95426e1ce839f213554ae1ce839f007a426a80dc5a7203541de02e943e9d4f0144011490f81de4602108c2fb247e3a9c8b44197a0ee243c0cb8fed00d2143c2af84cf0c76084465c5077921e01a40cb93312a563fb4034850f1db21ccc2af84d1099e021c31d8c35042317bc108490f832e33b476c952b18f108460d485050c9651d4a3e9077039e08447738f752a4a0dc44875475835251d2a97d31118610026004800f258d532626980868fc71f8c03d42c580d2143ca2982c505965322a96c5370979526e07b84192935065e0cb8ce4a993463ca645525aa4a3b9a0cbc0691db239fc99881970e6550a60259428832f13440cb8e6caa571414a94c2a7245154961ba8f74a0ef4d4c4498895105222b410e90771f3d548e28294f0902f205c862460f8c1e191aa8ec71d0df154660e79456aa2b50f473f55138fce1c1c29c865110a5544601394aeaa1f0cdc3e94c9784b6325aa86c0432715541629b932aa9f3436c25c54f18bde4d927f6c51303ee3fb2a70c3370602105417454c9819a0db406354b98cb644caa5ac2a7013d3fb619b8301082a3fb406649cb83ee272aa52c0f7293552462d081a9201519c63af8670a9130c049a750e7a1ce4312a36c04109c23cc2a2cc41524cd50fe0208f7aa4cf0c1493354238be6147aa09c04109c2465c04453ef93fa274c13489e4a7cb00c40178d7aa77f23048b4538b863252929bcc7750bbd2cf659e8b3b07b9478e28991e2a6db541476852d1807252d2966c33722454b0e01f9046a52b17bc662523b8a0a33c28f2d3e10889477e22686d30399458e0d78d62a117073448f4ff79e16111279dc149099d325e31b871d0e364c82617c389070a124c3614b39a4ee0272534c1c70762110a14cc3b1053127760da8c2e8533012414c49d980c6508a4d6c05322bd23c68fa819e8e63)) (q (ReplayFast.packedGroup 6 0x360437992650fd621bc8e689ab18ad029e46c87cf1bf24a841568ee9014e455c7778d81002e006c62b8e3524321bcc6968053135621ac7578eab016a0c9c8ae8f991b8a41ce204905493573fac71c48d991b2333c3e781c91bf1236694085a71b8a13dc3e78df9055a2e2c5c388d905e60be472381c71b0249943f387e91d56223482a944708124914345877123b644e246cd2810b3e068c950809f0fde1fb43f488c51da622348ee8e4711b21d6c2e286771356147471c49ab8c2a14dc15684d1095212dc71a48d9a0e647740d1809f0fd620143f38eab2502169c6e2859f0f9e37e41aa8693038e3604017905511b203bc0e786cd0f2a17ec3bf88f9133626ac2db8495211941ce8ee8e470f9e37e4a5a8959086e417c8398e4aa0bf17ec82f54b5888225628eec1a3013e1fa4446830f23b952665c58b870c2a476c71a8033227e12c4268853702e6450aa23d2a10d76511a8eed28125420ab45c58b8723ba511e72594211c7147762d185a509ee14443bf86bb25de1a2c359876b23b94a0628882ad1f5d12660e584988f9f4a0469694991c6a511c2688355254238e400192090f9e22346c087e92526333c021910ea503526471a944709a24a841568e3924121f3c7a4888d1116360466788191d5e12643039280a933136ca235487a2ba3712a23ce392542511c66794872816391aa43d447199e38e428892a1055a2e2c5c38655275e54a44468c570fd24a4c71a9285204d511e156830d0152005c39953bd864a4e2e3b792eea66b0be49eb87ef0fda2314769909709d25422950d2a11a5a141c71c52a19c7e01a49508e390a0a39249de8c572716333c7b59334a77b0ab445e8e35258613749aa538b9c7201a4723938b266b000c99a538b80d2532499ad3311c694b0e7f0909f21394a8671f92a1266a4e2c9618e390a0a392435e91cd01d54b0e9618e490a0a38e2961d38b0a060ab432a92c311994e2e0348e390a0a383c72453359c72140c15685051c9219544668fcf01a638b496182ad0a0a39249508df90caa3af46e281a90bde233403485030d76392c23d93350d4e03340e785d7043e4c647da84d11122148299ac0690a0612aa961d0b7017e176435b52a19c72141471f94bb1c914a1e71a8d810e83433c62b46998b42025c4368fb30fd22e145c48069257a4cc42688e351c7212847f59261005a12bc29c853d0de6333c30a93351bf217bc0d485c30eb61d0442b92871c8e1a641568655252f0c9434752878086199c00180d327151d0630286690e8243ca942d1db226549b60d7904ca053070c7db500584aa526246dc1af0126128493088db2a2644fa3deced900c10e9e3de8f32821b0f8c08683a69f7701241d88294827f04f409f80c692f71e5c4bd4fa5a532266a7d1c6570c253cfe2c292a09e5346c47f04ec98ebe2a6a75dc0c908da031a753cbf5288e331a5fac1b3036a329a206c747081917462e885c909f12f6e01f829107ea527481694b29763071407448cf8a1e233a5bcc1af01352dce2f89486962b14c40a28100909b124c58e8b150a0e0f341e583c1079e527c029884d0fce3abc5d780b4909b013c82681a310992c562689029009d124e58e804f0326050c5b9839d0736124c5bc8b15248e2dd6193830105d12c56028943f1629124e96c888b1d5e141c027819302862dd417f8b8d09260c9c7f48ad696eb2dd45d7c327171b0e741cd82ff05d12dd602692d911163abc283839d073e3a9c05a4b738062064c17d953116392d9e034850f09952c0e02181c516052d6627e8ee896af0f341e082db158d2cf60e4915496070e641cf8f2895eb141c7f44ae9807a3b22406c5111f990e961d2880c959f0e641cf804329e52b1e1ce8399008a0c8c14649b3839245424cfc4d32626483c840491785723b72474c39d073e4ef245eced9000521361cd839909220c4c221463d87360e6418c863c8fcb036c27e81c90fc91cfe1e683c1073a0e645ab46a397662f8231ec491088509be193826e87470e6c1cf81e1037a06620c9cb5d17c1013e1e683cb07820f3c027835513662d7457a800303262dcc5d7907701d62ba41d18f7b009a012c5c682d3167a060c15c8153122d0e8e0348af48327013c1aa8b5d15ea000c567819320ee51945bc4193809e2d6417c835516ba2bd40018399073e064c44687e9013e41b47c9809d03462b1c56b80250433153409641939366013c1aa80eb159e2d645ae8af500062dd498985210a3a089c28184e505f20f2c1e780690fb23b9c7bd8327004a027499f87ef118a210c33993d106c60d843818b0311d21cfc26783a30d4613e42eb8b67040615ec10d8219032624521d1c39912d6267c1d1863d117a213239fc3990d4e1ac44b5873f134923a603488e909952dd64d9804f06aa03ac5ac82f916ba2bd400184d100d21f6428784cb1ef60c9c31d8025013a1fbc42188ad06c23e7c5a28b03960601345d84b6d8bde168475d4acf959e2bd44d9804f06aa5314027835516ba2bd40018b6c959f013c1aa8b5d15ea000c5678b6da0ee2ea2567c04f16b20c9c76e82b922961fa4446825d15ea2b3c1a68fa316052d664d98b08968b0e741cd913495eb26cc027839d07362bd41938b4515de0cb47cc8b10968b2c7457a832716ba013c1ce839b065a2db417c8f9916ea0a9c94b8b4516b10a9e28382a696db) (q (ReplayFast.packedGroup 6 0x188471680a725420ab407080dd1bf2333c0da85ef00c23d2c71a90cf1b0102463e78e3509a202441569331274a005c85188d88f9f27cc71c44998082409c25c871b0931188643a8ccf014e0ab43108df901b6034471c8c571a5a014c3e789ab248e3714196915d1c9126ae0488e47014e21d466786211bf238e495087cf0a3a036c62b80d11a5a014c1aa82ad17162e145c48b871356420405a8e49064e144433081db1c6a3ebc8d785a316e6190437c90e3008e0ab438d91a096e7144435c86b50efe1b323e7ce39012213444f98e3526563a7c2a587ce935721d46678e3925420ab45c58b871d5e222c28e84d113e638d428593a526563a7c482d1af1207182486d46218c4238e234cd15f1b01188643a8ccf014e4a849d7888d111620647578699019e34b430386208d3321d4667862106aa082c05380e918ae4a849d78699111921d6953809101320d54053806f10ea38d4475c00301c921d6037809906aa029c8dc80e4900f185434447418cb213d4031909d1e5214a426440918cb6024471a84db170e2e2c156850b26621bce00b9104812338e43798103055a142c27c84a10e82371404b80910fd222343f5886f0fe24a845c28b890b3e22248e68c57005a4c547f584d30bde17b429e8539095e37e497e8e4b0ca234b47178e488de738e404887eb10de1bcc7f592a68e830ab432d82978b4e5012048c2ad01220a5c66792650066009c9434297852e024401280a7055a02b43a08df901b607144034741812200941568297015a001400080a725421d046e291811a5a033c62b8029039636023a0c091004a0ab414b80ad037e360401492a6852f0bcc14b8740900f315c0148d808e830c4466746058086454a048c091199e489c302809a812338e405382ad0e8237e406880db1a5a315c4038dc503920c947af80ad1c6a010c37984d31b023faca7480910bda125472548078b4e07940dd819b0032454a3a0c311254e201c0e58d810386371407785a10e8238e42f780a725420ab4404815310ea38d47f78d2d01a61a64716888d16e6146c72593bd11b1201e1568807015a00ec62b4875a54220947da8fb31122170428d931510e9236e40c8eaf0c0d1d06192874090eb134429b932b1c69201e15680ad1ebe005c0218e351b0247046f94741855a068c0d980ad00863602334c05d01ad0a5e04f93d70c09029e71c87411c6a27cc14b8ccf006619a40538e4925422e145c488071b8a487491c8df8900f168446d4741855a19a43a088750cd20a5c667802711d613cc403925d16f23712475c297199e009c43a866900960ab42a684bf0c2a23ac27c85890e3a1c3c481925d1b89240e15684f90cb6391c3248297199e029c72492a1012616845bc87ef0fce231442986711206081448248eb852e333c01380a71c920ab45c28b8909ee169c6e28b7910c2517c69648758cd2012c15690a88cd3029c6c08e3910ea38d446c8d811c720a5c667866924c9236615684d126624e9400b806d21ea12ea43ac297199e27cc88948618fce3abc84088ea900f1fa444685131a5a4b6471c47cf8c6618249d245898cb612663318632852f0ab424c8d810b121f3c6e28861039237e41868ee3015238d401d8297100e315a430c2ad27651f3e0e188608b13029c2c486219f7a37122c4cd2d1c920ab424c8d810b1207446fc81c9276516262c48ea92189162695082ad016e02cc19680531c5a467462b4297808e00ec71a8c570de626aa053c297014e38b42c48ccf036a181645a8df88b13068c156902e852f38e414b8ccf014e38b415685891c8e0c7430280aa8b13029c71685110b123ec47254605855a072418c81cb038637e477180a91b0237142f78e3500764abca7445898a224a84156875f0bda147c4468fb32392170a14bc0a71c5a4a842c48e470c0a38d471c82970fd22234a1080a71c5a162472386051c6a38e414b87e9111a1f3c28886208f9f4a8435f94211c950a5e156809f209a0bcc62b92c31fc2183414b4669a5424bc2310cbeb1c9518160538e2d1c7253249534589814e38b41828589014e38b435e89588b13029c71686bd055a2e2c5c382f321d6491438a86550a224a1476341d98a222faa053c51117162e1c3e78df911b2029c6678669116a076449486051b8a16842c486552266476c31092650a9a3602310c655055a1fb43f48ed3111a1714a2390fc8b1318146e285a111b21f3c6fc80a7199e22d40ec89291c8e0be404f83bb0fda17ac76985c50eb61d7c725877f092a093c2c487c48c0b0ab48ae41d98f9e37e40538ccf116a1814435887503b21fc46e292650c4122d60d781b71b8a188690e8d808c0b0ab4a4385370cd2029c66787cf1bf2144415681d90fce027c5bc926505f200946c08e47097e1954a4c913283b3168446c88fb0cd2029c66780930f9e37e428892a1055a2e2c5c38eab10a6192427c81d90c2a476c72382f9013e1fbc46290b31c9617ec49585b70ced076629b84a706aa0ab45c28b89125a12fc986906b0e0e181400b8c5705ae36043109219123a415486288b51a5a0af415a845703b21f6a334c0a7199e024c46c87cf1bf24a8471a84a100663ba490e8dc50b4206bc93087e70fd61fb43f4885310de3b4c44686690a6e17e40b9892b049e04a42db92ba8cd3192415684b10b8a18543ad86691c8e511c3434ee99c6a) (ReplayFast.packedGroup 6 0xe741cd8ae5163a40c402995050fcd553697b8492aa9709d45ca54b1809a52c2aa0c553119154ce5a28b46aa57138474f5529a32a54caa89c8f7107d541e283883eaa0b3abc47b92f89e07230428f483189a600b402985070a3a491c4ea938911160a6c1f68eaf1e0602cc41894c588b604cc3ed489b8c52226a9fec4d313a942e62f685f11c0d3d065578797156124864cb89990f2e266a258c0331e8212c21f7c92107de247a702c9f527fa27fa1bfc37f2172127a6b4c46106e2127a1b9c46106e6127a2e9c5d30bfd32fe0d481af035a32fc70286051ad136d6232878e99b711943d9849e998353146604c999ab23262659c7531d85328665981ad1941336666d875f19b1094e01f8252995b32b46da8d6a995b06a40d98d5c993713bc276846308ca17a264ccc99195a326a64cc1b303523262a79c1ad1961529601d80a4a29b14fc4eb4dbb836a36ea7a5c0eb117a039a72ac2fb012128d6017914c9463187473249d58a0e3d2a4e6c0031ca916e62dc8a310b7616dc4e645b9946a28fc2dc89d4a237529434c911a946328c44e754c59c1606c46ca4253858e094aa4dd49b197206d46dc54b7962a04042968592a96b06d46b6549b835206bc6634cab835e06b46554cc1998206cc650514d836e49948a68116a893134ca244b53926624d43cb893087df0d5c48e42c187de0a6c1604a078f461e64503498d808a2d4a4c3c1a3130e2632518ca310b7a28fa2f2c4ed09de1792a4cc22d290f118c1014a098f3a2822a2fc9f713f21e5c4fd53b180da14349d8544794021e5c50153fd8f462802129c25305214fde27684caa7eb0bfc7e353e5980a134c67253bfa612132428682a8a62f1e5c52048f191e206624dbc027136d261e2de85bb130d2636499898d0b722662151c2a3262d4e9e200932701064e9a9dec4d12a092d660688b58a0ef033c83b504180c605f482052ab82fa018c26f92aaa7674efc98952bf812a3abc42980b30b3e4afa7fcd229036a3fe29b0c50703a25502054c03b019e02a2991c33920014c5e14f802296a70c245a947518ea21e2a379c50b2662136c379930d80da183c9d252f18a9a4c8a969c53f25494b161508352a583013412a904505fe4fdc278866320ca4c0c37c871f052940cea46926b02013b3e28a8ece94c706b4531448582fa4e8c16882c9090a07bc0f487d110923c82242d3a302fa0384856824d2066121404485611e414aee32d82eca55f00ac03a46118dbe1842953c6f50dde16b2950d4b71c454a6e0e88de484d309a404846058396181244dd1db11354a268ed8884a50f141c46d93e8a50b072c3e741db8a3a076c92352818caa1444899523390da48ca93ec4fb213947d696391f4a4a7169c81b522da77e4d4a903c61d04214776829927d29c9474601081a0820f0044083435186a23a8a8e7c71b0aa61bd47764f0385360d5c7814b8585422e1262bc39907ea0f723d8c7b118ad401e20f90069deb13cc27a875897131e7c5224b8797123bd45c38a92a393018c26e80412192022c2b89427261146f603487d929ce03aa794c4fb1e51468602084dd00c602328cac2b90121458630e8090893717f424d4b898eea2e224f9c79f13e5457e01795069e4f23a48e74e2180924c5a595c30f1655233e2f78e2088ff514c467444f889e11fa385c5091e4d095e3128256874f0ffc1d3463d839218f222cc0f72379062e772818a821b1c2c086440d88b210328aec4ff2779455e01993e4a0ef41dc944507b8d8241ea716c6611c592d860278b609fab06b47ea51258a164d8240dc0971035097e01a825e9a87025c6a1511f8ea213e2882c7f50fd2452a844c537211143f60e792d2a1a7078406c8ee6a19f136c0b9854d228541a602581730a9a41a2865c1d1212942a607b81bf0b4e073c0cd50a389be3ce284ac50700a6484c98a508581be07140219084a11b3c4c92989668937126c88f4ae1835e14240e888990fce2b849134f858a223e12835c3bb0fde1fa429b88c5111a4a6a817c49d29fd400e7f0935909da425246dc88d11b6222a7f7d3af27ea22327ebc02b057201e27d1c4af1152170a12bc2570c823e8a7d8c2b925893d2e28e920722c13c7e07c90649dd307148654ed7a24a02d276ac02d0fc221bc86992b69d93134c9684ec78dea18ca39ac6b30e6a4062754c1a30b8d392e2b593189c93192c9604e478a8a12e271fc2fb0c963b2271cc40923c138d628491d09c5f1a9c76f4e2d86023f5a6fcc04109c20222531c03714c5371618390029b0314fc0db8ed520d934b60db8ed720d9333e018809c98af1aa45f5c46f0f192e2e5c38ef497133bd45c48b878f3e2e1a5c4c79715212e1e3d28abc970b11b43e84a8b8f322a224f9c7970f3a2a2a4d5cf551dc120fe41f80b48e9b0dbc3a6486380f2218c8b048d9a32a1fd245ac48d049d21d635782ab0c1d1f3e1868f5e8d3316aca4d462183623c7c7b342ad8aba16b2048c0911c7d041626d932a814f00a40824091a54238e405387e9111a024428e40a78c4238b405382ad1a5a03646fc8ed918ae034c9148cce855b38e404886211c5a029c95082ad18ae014c3e780df1bf254d490692091b8a073c44785a7245a1f8434c47cf98ae014c0578621014e4a845c28b89199e038c01388b5013646243f387eb1d5e1f847f480b327fa4582156c091015e)))) (q (q (ReplayFast.packedGroup 6 0x1a943e2505fa4ee4d0a4b3c49520bd22d64b392231169430e1938fa1860e3e8255bc72f0e5a131a55ad3431d623afa546cab5156e1e9454650678d7a4912538c64129a529be1e383c3040d29b620084030b35296e33c868309f129665368a5b0f2e2962536c79f0f3629b252eca7114ba1e9453750538ede0c3c9775005a3b64a027d1c3211f753cf612c834527e53c0618884ff0cb61a3c8aa843123c13bee06889b291e713fc02181bf27723ba407448dd8386551a44ec3d107860b6a390cf3d20a91b6677d836d292d1b46346868b0eb618547d142bf85360d6c15f46cf8db2237439086cf0da21dde44e87768db323cc78087770db2155a4a7c42d129d3fd612b912d0df13f3629f84a10b82228c453885310de192487290629e2b3ecc42b92350b853ba618e8f689db700049094ec981be3ba2724c4e1090b17e424248c785f245a445f88c71d5e1fc475f8001268535de17a8f4e9ad70bdc15c93b49ab34e349574ccf869a46f264ac50709a64b5a5f4c0f7037e010c9194bb38cb613fc27c4baf8f661e325c7c41308852c8e1508b2305b52dd6026906528692d2617582ed04b6105c86d4b29a0aa3fd483146ab85f21aac7114935a92e03d4a4e46658cca105c6e246ab85ea1aac49a862d012124d670580910cb6185470993470f7244fc269934118911ee604c949a8d570bd435580908f5b1054177825b22351aae179865b01320d5477d8255291a47849b48d59081236e40e68b29051e0a54012803f16921dbc2128b750d021eb43dc809901d61b2c04d8935124e24c43558faf0fce1e7c2cf8eab20a635da5bac09906aa2d2e075892e96930a8499e844c96530264179948d26d207345a48db923c2196c77d84671ab22cb41aa83a908422ca4075892706ba4eb448e4b29a3c2102412a803f169635ac5948f3d22bd2d2e92f87e71d562ca682a90d9165203b497f4b498cb613ec8f082550c5a01345a44b459d76080a591c3c306a52c0e036864509952c0618893f293ab16bc72447f39f621fcc97c488389fe0c44054483b80a64adc3f98ebe80130cb445f88c7118a0024441884511261c2c1b187a126a50aee9c492470a3a275415982bb11163abc059845b026620ea57dc2fb1f25152627d8f290a924272577c7690df12b9628886bb1f992b5e024900495ab0ffc7994ac188ca40620b0c46d218504360868f1502c10a0e2d285de84ef08d49d3932704ee0a0c9804a2b8e260fe41dc414b82964ba2461c505284122261d8812a909b141c2828c948d47127482f463d84322ea41cec39d0d462e52249c64b0a1222221e7cc99125d0e765e08b95009e050c1e7839d15c90f3e5ca83cf16063f9c1e78b95009e050c1bc818b1582124c57d8ec905e64a32249cb9515ae0f3e5ca804f02860de41ce8aef1582014c269936d248e2ebc57d439d809e18f45ca4379972a0e741cd83cf06060de21e7cb95079e064c584814316890f3e10c8ba884eb550c580421990ce2e5410c8275066e47fc02742759186026413a8193178e41245154219972a2d1410c81bd09220c048274219972a2d144618bc1079e06bc0d18399073e06dc591804b04310f3e5ca88c3109a2b54249809b079e1f9a58cc1cf21250f3e75784d10326199c37b86e5079a0f2c1e083cf163a527c319850700a602cc5e881cf0bf21ccc81b8017162313bc25d4b0f8efe2bfe2fb8f7095ab009c0188ad491d316142bf87ca9187230c4748b0095b706840e648e9808e550c474863d15b62c645b0954516962bfc9428b3095ff46949de91a69187230c0274ae584ea2c4256bc337171923de1cf88ee85bb0f341e082db2945062e47b818b05ba0bcca9986c691ef2e3c0c542dd85ba2f0431e804e85bb0b74048818b03260bec5844379a73e467216ecbb303160bcc37b86e5073a0e6c1cc83790c620b74147437983160bcc1ce839b06f1062e0c581928df7009c54d418b95ca062c76c86fb11ee2f047f392f7161e2bfca888ad69607034c06c8a2b832e2d8247bc18b11ee1bb4473c4db16cd0de60268378906f3b6c7c94379a08e0b761b782e883172f0437d8ae5009e064c41b82dd06f2037c0c592f717524b44048437985ba20dc572954d16110b7647386fb03262b9451582dd06f218549d94379a1c62bec02694b106f2518a16ec1930cce013c37b86e509a22c2406f818b05b928ae426809091cf20dc37d850515ca0f341e583c1073a0f3c1cd88e7199e1f9c7578b1d293e2dd47f448e7809e2b94461d083161120de41b88678082426a41bc83715ca2ea40c9804f02862c2241bcae50df6552402781930c96199c37b86e50c6654ac581809117522cdca8288c28df723dc5f442479456292c3cd87a50f4e2ad2104c209048d0b0637d82c10f2e20dc47388669f330cb4284883e97c3134c9c440098a0a192c45f88830d2e231c4228eaf065a1c2c75f836327a2115400487ff0e8a419a574c399073e2ba2572c8f70326199c36348f791ee2b7c5f082751f3223dc1e683c1073a0e6c16d8b9515ca2f04027954b01a22c7402985072a9e54a4a89554f87323eb2aa5c39b131a1bdc37295290c6602444a3861d21c62ea2a82c61d17513e66aa188f6968b013c5e048f7968a2c745e0950516120e741cd88f725b213447cc86a70d564e4247bc39d073623dc57b55059612064c5e08b452a96) (q (ReplayFast.packedGroup 6 0x3732ad1c49114c5568629f92629fb706ec7ed559f8632072c7af54e38086454c0e295729de7538c77950b1838a42c2acec4ef1f6d566e2d284f894e70d5c53951ad864246b2accc47123e1565e35887c2ab2b19849a353b7a76e491aac9c5a724a1564601f8255267a49ac02f9012ab1f105480d4f8f87b60f540ff8f8eab1b14547d7558b80063542ac4c79b1349561e1ed83d503fe42b29d5d3ab1fad4e161808415270955e680082ef06960d1cabc51d1882a4d3c17780bf23a155e68cb92a8a35f14448d795789d6b23740e180e91ddd0afe1f38eb5057d56167f38c18a59714449658f8aab07329c0e78cb92b03169ca1551f7803247daabfc5110e9655e28b6c53722d955f630a8ecb89fe196c765557b869a0baaabcc51125923b0c27c55778c0a362aabac6051a1155ce074910eaae300e4048556f8ca247e604b91f8aadb194442b556b8a2246baab4d06b013d3eae35e95689deb106477a4f859f563e12ab4c31b0ed24912ab3c41705dd55962f68b42aac71d2c2d648c1881e0d24176436986d223044615561913236e2aafc40f06960c1c7e341a1873e0682a68c01f2245529601080f529a1263618c94a5059a26342148fac82771afc09d555d8d7e0762aadc30d014955661969246806b00d47ea51e98a7e12847d9886d10ae1714831864923d1555e29f85c0a17b42f48384f01808a3bf48f082551e02030c05e8bb300461d5caaac53326cd098600f899c814f00ac446888b111e21b43f084af095a01e413080a6aaa7389c32d93deaaa310249fa47af8f5e1d22aa7d18f23093eae27b8faa9f371d7c2f68f9b0a3d0aee029850700560aeaaa6c1cf03ee43146dc510b8eca442aaa5c59d1ffe166aaa4c2a925990e5e0de841528a10bc632d82f0872b0e541cb87cc87731c7c1fa83b8a143428481355478d564beaaa2c5ab0cbd3ffe38d8ffeaa87168440e5203861a3b8a52ec53726b10b9672880031a65081e07b80430336116410382e52181269e3cd879f134d045e3258a5c8227045c00281129f4f480c9f248359f4e039a384c709106954ce3d58efeaa57406488f878eaa531c3c2a5935893ab024c4ea92c6aa2730140db8c289eaf06d47ab8db8a1c7438c3e5551180c61434a82c4df099153ee26e9318964f10540de8b2705e153ce2ec90188eef465472f442785e2109c17547478e8e1ddaa69d1951ca552ce3c086b6a96304b42c381248013192c0048672814707340518444a7fb00b49fe4edb8a3a3b6c93154a785421ad2a51c1c322a53ade0018d388487090c75b5329878e4ca2a4cc46723c151ce150942e91bf196c46f42bf87ce0afa351c6bf0d454f7e18d93dea38713fc8e153bf80c64efa978c4e125e12e2e23a8b8aa86b00cc257511b8a1a446a5d7c465175d336e1ff8cda8f77010ca39470d8e1a1eea581c50d1605505600d910e81e70e5c0794bdb87322f6a9ddcd4927754bf601692fca24b01a4892474189e21d02a02c02f29f5173e2e79318a31b13848c64b8383662e0a9f2c505284512ce38d84b2a7ab000c074483d848a127a410c82110793ea67d48290a32311848c853bd82660432650cf3519414ece1a982eaa24310f489053ad819208bc06653a7884247829cfc6a91df94bfe1fd92fea71b53948b8821321894dc62f788daa5ab14fc96a52698e2a18c27ecc5131fb1226e27d889a9e8b0f1c7a25097996a06b4651449989e212627e9c65b082a0c3c8e882ee965306f40f08b2a91bf1054187926890c318b467086150d0a329c8f0865b268e10245948cb8908307947e946858c5a338430a946b180a00b43428cc71082529c6724841a8d618b49f28ce08d0b05cc0248b0d16120ec40e3812501f246721cfc39f01fe4d9a33cc0450cf21a1467646798cf201140248ea70c5a006430a81b7035e358ca0a93708cf34e34268862d008a012446f88410cf21a0c30a913f175a218428784f90e964d9c2d18e7291bf00fc3428c7890c318b45d48bab174e4e34268802504ba34f404d88611cf6237c73946858d0a2cb400b850b0abe425c2674f35836e3cd29c6c049008a005c31686150e664dc66768e73229e369a46fc8df0cf219ec84b85110d654a0e9419062a67f005c00c855d0a6a13cc26450978e5a19e4341850b09f21d2c81ac5a326cd3e662d29366996714d49b34b379a6a018469e48e38af214d246fc685165a189431686790d061a1438a88df0ede213c89c48df8e5632cca0248878f563c3c1e18efe90832cdc584911317511d8e80284fb09751c0e1e887810c8d1bf617c8f99065a000442046d79e8e3ecc2f6875f206a425a337c1b729e5099e133866f0e061bf447188df1172221c30f86d70ec54cf612a830727a9017e02f94b2a64f118c23080caa5ff11841b5849e8f771eec56a489f8bfa3c5a102c26504090e9e38783a68e4f13843b64711a2e6133a2acc71115a90efe39383bf113e15628c2d18501994bbe11f8eb6a5d31cb415583dca5af1acc15586b6a5a313ec316868aa51b13ec25c48db8a0e236c28f51ff8ebe17b48ff51ab827a526252ed081065a14248d54a5994b22972424c72f10913c0e2f68f0321654a063b783b106424dc291ac30f0d1948ce0199342a42707b41244b398a0e2ce28ffd33f20bd46763329366a25b2ab455787a5150d446e26f86412721439693b914aa1c7) (ReplayFast.packedGroup 6 0x143433381930caa1af41a195391a361adc7ba86450c8233b46638785039e17648c785db03ee17bc89993191972526c67084d10b42513493d8ca70a6e4886619817903f61ce437c50cb81d617fc4a2494181d6136c4a04b0d838e53d2053c0a71d5a32440298b0d2196335c6708cf909a645062f693aaa1972c34283802b19c2134c7678ced24423b0e3bf855f0bee570a586c66703262c348a04685861e13ec5a493f3003612e2053cead265a338464880a70d0a134c6768cf9198e17b486588092b064832342cced198e157c2f790cb2b2632e2053c6bd1d86195401580530a0e025426984a10a1a33b467c85f90abe17b498a9095244a223405381cf029e21b465385e30bc21a14277888529ee1a1a761c50d0caa1af49648667032617f4676877f0d46157cab686b30ed6431c3208ec2a65b1af428686552592199c0c9914199da1d8e99884db002e1d8a756c34718092f5e89f8ed3111a0c147564b5786364cb2469c2b100e91c9e3ad95c8868f473473f8091068e220c1a38ed916ae51ac8a08727239a397c8a582f50fda3b4c5b6805d09be40742b18b030a2a4e448e6820b28a6199c0c98ed90caa17bca2d92b329ca1d6c74a8da70d76234c4ec83dd0406100c1fd8bd696db47346f24727a8d64504105834728a62d5c33381930a2a19548e6959705ea39cc393949b09f62db484e5597868e51ac8a08ed90a2a195426f91cd1ca213ec84e9133230614dc2cf8d890bde4a928a0d1cd28d60d1c8a095971c352d165a280c6ab2f017426f851501aa05f4064808f064e0ac476e5141868e3b648a08e0297af565c5eb52b38bde21625abc3470caa0d34ae64347868e3f02411c8251046206475792b2868f0d1c5ab95f9239a129c01d806311b713fc46d55f9abe62d5a46dc3252c12454a1a3cb572bf2236c3338193068e34f246dcb570cce064cafc83472c0e17bcaf988db1ba9582632a90390a1a2a54442868f0e9610c42d6852f099e1a9c95d56078cce064c70583478a1a137455b8346aae3002c8b54b57a39a2d5c6a550a380c6428a5abd1cd16ad47962838b4296af2d5c8f285070cce064c28695f919da4a4c7a487e709a23abc7558ab70c0e379471680e72ae12d5e333819316ae58168e68e728e4f39cc3938de4a3cb4734afc8e1a96af57e428684df156e018c80e84fb213a58142b880e721911c9e27d90351fc10dfe2b8901c868f4574302831109fe195494888211ee62d248d8834b068e2d5c3b48417232e007c346872706fe4792756c6151d59581627d88211ee63eac8d855f9a22257e267fc50719fd57e68e695f91cfd22a683188a92aad580e11d8128a50714fc941456983d215a2afcd5f92bff47346a555f9a8d6199c0c980632bf2137c88d95feac030eac16a55ffa03a158c2ae910b239a024472f95b91d2957f69d883dcab630c9cad852db864e073c96d510b8a1a2adc58186bb0bfa122488593baabf71af41829323109e0832afcc0e1092257de35e8339060a0e2a75cc4dd2192416c5818eb89ee7010427085452519058e02483b1038e058c7b955f582fa49faab3cf550499259e35d876f12cd2d5e187956693cf0c844f34ac78f3e280a03fc0451dca2b1c5ab807f1ef557ce01d94a2875f153c1d7812aaaf307bc458557388f617c410f48df837a237aab8c655061e1054abc553796f2489c6dc4bb1a2aa2ec47725023861e24e27eed5ab2ae51eb692e87ad0d32169c2a79536952f11ec2f88a8690b306d49eb87ef0fda210c7da885883eb0c840fa485988f63f720fac3b1204507c60f881f504a62164a4e89e6952b25bcab84a8b94b20d7454a8a8b152d53de2ec844129ed55c695385ad0dc618da342c6150d0a55c425755f181f203dc2d655378dc60ed42d680f72a6d57be95384f8abdb213c8f055eb81ee008a1bfc3fb06fd40d68d984f8a03340d46385005a00a4062af4c0230a660402af3c01d033140d68ca8e589d9f465466b43899d9e3f6481a42c385860e22af2cd9f1be6384a7c2c1cf064e3e12a5fd4bf20264dcaa3cc17328f11f5e18987d6abc7394caf0c0031a69577e1d881c71fc947160db8d0aa05b15340bb81289f47071c7d183b102de47125f7c16f28dd21864308bee926b0ec402482550cc20c1c6e2933d26e64dbc20792f502c240b449a93010296053278fc2550cca523478f8022abbb55ac37c55db8bee4bac2cb873b231d492e190924aabb304bc2bf90faabaf436c3c28282a8f31534a3c55d58ed21132ae9c5370b2957460de84190339566e32c959aab9f196cae6c30f269d3af68d884b6904313ec7f0433189f63af20eec33110420772925c6bb24950d462388350ab972ca46df4df981c205f46fc556d8efa1d9481745618a7255b20b5c16b03d21582569c30515a50cfe19f8e90ab930c1483355c78b4e4e12ae2c1af1b99570e0e785e2ab831d6c7d985beab7f05fc0b59020ab7b17bcaddc1b516852b9632a8ae4a7d718249f555b985ea00c484cc5ed1671360e9b28d82901b42644064a5d80620bd459c46d78bda147c4468f030dae185452e4d3785f247ea4e6c9cd1a6d56de34595b58d1e1dbc36550ff829e43faad9c0df26ed56c620492baab5f03449bb4273839209ca3e7c1c90f9d3f5632d83111fa956b602395ab8392454a4a7c431129d56a601d937eab4f037c4d955a5a32a))) (q (ReplayFast.packedGroup 6 0x249457286a70c2a42d438e870f1eea073c2eb85cb203a13445cb85970b72053c97781a300f611143ef8409103221b40c684af1ba91b4601584ff0caa144427c85a30b3e55ac8b2915d064a181433381930d7a569c9d090eb20ce4b2430a87710df2190435985d525ce131c00b84d11dd2068c3688e271c1635c42f688a88da317bc3688d3d242237524a0c347128231e22dfc88d1f6621b46358c2920c614fc30a91e70b7d2506053866703260d1c6948941008e3f74342c4db28a619541a686849283029c69489411df639cc0158e5f05722f846a54941814e45741a385ff22ba233c69484ff119a195416b894129a63b3c1928a1909fe1a3c51c826b144610fc6bb4941a2ba233c69484ff119a00ac302865509a6350c15c89411d9f3ef454a4941864a233c50c859f0c0a13fc3478a3904d6250451181a31aef10ac95a4d43968214fc6c54d298a1a4574afd4d1b982a30ec9438c48999f01a45b38573099d2f5e0f787890bc5173e2e78a26972f4654ad294d3289a362a572c0690a1a1f6477386a728b929067718f5f037603a251fcb35286217b42838d4e92cf010c0df8f689283233c93c8da68fc717bc623476b83c2403a393c4710e91029e05380908bb72d444664331a03e0282053c0a7066233922e7ca3f0f362902198c3470bb60b5c05390190662173a351c1c728490d7e03487d9223a03aa198c33128a6029c5e0835e8663029c1988e6c8bb7029c1988e6d0a1a195435e92c906aa18f41afc7631cfd0cc60538ce5014e0d1c63880a7068e0cc480c82d706be173e0728e5908d70bd4811435f868e0cc416b80a720320624a8a8e5905ea3e4c3f587e10fde20bc421803928023f5c006805500ae09b41f18e7f237a52ec2af832701d6384c4a1835f08ee0efa198c0a70662029c03084d11cfe098439943318d7a14341a191f100d23a8ca9c86410c8a346c32a92c9066213443998e7e8663384c0da83550c7a5794a0d85371cfe1e14910918e83bb03ac5a240a7814e02420ecd25d183d029e0ec85db014e0d1c0ee8c1518f2318c8a595b90abe1f9c6428eaf15ca4b6c6fd41dd868e176c0ec850d0caa1af496480a70062199c0c981dd066217b42358c790ec631aa235c5eb0cce064c03084d10d7a195463c8c850abe4e94351846b218d0cc601885cf18d60cc427d81af0b421c9c45545cf8a1a01842688c790bf2157c9458c3b035e16845bc92d30fda30a476981732ba617020eec347182a141c0ee8c49244e1f9c7578eab0c0e0cc632a8c7918d60cc461d41dd80c213440ee45cd8b9a17fa0eec5071892510c913801f00a21f9c7578ed683b3029c2ed834703b203940ee85ed0bde17ac018866703260b5c2e7876b0fc6141c029894112ce0ae48a582f50fde1f9c3f588431d5e1f841b3904b21fe01d24b3cb970ec6394a4a0c7771d2a1aec4a4476b894e062426991130ed6014c4a0912712ce39a24a0cbd31cbe4bf48a5476b966e352c6848d550572157c90e8dfb1a2a073c09b45cf9c4e380c70d8ae5057234a20eec5db068e076407280a70b9e0b5c34989410ed6082c286866703261f8c0ee84d1156e1d8c3bb8e5f128a56e42fe8e9483bb141c01881dd05ea3d324a0c20b094e134c4a084d30a0e35dc0ee4941966e352c15c85f91289173e2ed834703b20394053866703260b5c2e7876b12822dc43b18e1a9283029c2ed81d90b9e06d405380310cce064c8f287e3963e1f8a3b5cd3d1ce6394cadc82b9058639f22e7c18909a6444c2e78e031a462dbc17a8956858717dc4a241d98bb6029c16185eb0bde17b40ec86530d7a199c0c9876b0672143432a92c923e21ad432286410ec63a5426d87810ef6350c91190db0b291dae35e850d0caa39cc73e855f0efe1a8c86386b308d71dac2778641235d076635e8e1b03b2389a161c5db014e0b0c4a0833909a6143432a86bd2592199c0c991f117ae13ec1829323225e3ebc829846b20092f5e2688e7329a21cca4a0c20b0a1a195435e92c906aa199c0c9869300c21f8c0eec0310a0e014c912930b111a222c44787e91d5e1f845bc80b3016a4adc099845b05660772161c339014e176c1a380e31282134458186bd060a0b0cafb494180620ce403086bd0a1a0d1c32a86b50c8a25047a682f3071d250628686552592199c0c985070fc734f43b18d4a8bb7029c01883470fc6176c6678c788bb701a428686550d7a0d0c68d91f11eea31e462485d90bb617bc91381b522664c643f687e918d613445eb47e3814e0d1c3f18941199e0d342f683470fb23dd4075822503c20b5c3bb8e951bca1aec2aa4941814e1f8c1a38ccf12813ab62ed84ce9283029c3f1834d1281350e2ae8563221525061a387d91eea03ac118822503c20b5c3bb8de5035e273a3f1c0691a361f8c2f785ed1c36510471347e38a1a0d0c35e91f11eea073c0348d1b00621f8c0fb85db2a6e4c643f484d1111a14823f1c0311c36489c3f68fb51d66369c8538e730b9f134c7784555835e274a09bc1af0b42350a053c0a70b9e04dc2aa85ef198d173e26894d6826f029c33381931d5a00ac99681370aab52ec6764137868e04dc76782d7128104de01581370572335a09bc34701d63b9c0e78f1328a601a467682d7198e338406b85cf231e157c4a28cb929360f7c4a1858b0b4249ec3f181370aaa252a996d45300d2) (q (ReplayFast.packedGroup 6 0x4960538147014e0124277832104ae143432a92c9024a1dc43b486831f76518c01086f90aba40aa092c1250b7e029c02483210e7e0abc26886890c56068c2778a390a6e131251cc50d0caa4b243328ff4898b13ec27f8ef6855f029c19086890a1a19549648125038e0ec40248b03055e1cfc262919120464dd400f84c914724c841fe814107b928e628680a70642195409281c70d120abc024873f098a408c9ba801f099213fc07583b104ba15bc4b4c9a111ae25aa2eac0eb132e235c4b444c5824a071c05383210d120abc024873f160618ac1d882570a1a195422285d5113a3b3c7ac8eeb098a007407c811d0992132c78488c90f8617fa262c0a70c56012412b850d0caa3a844448a390f96213c35984c514d928e62ff87c30a8e3c222ead497014d0abe58180a70a1a195496484ff06420d542ea863d055e1ebc9ba801f0992250424585cb07ba050486a4941aa1634a41c64125814e04940a3c67d2919049605383210762051c22584ef207a012412b850d0caa1a24092862b25ae41d407c8f08828f029c1d883210a1a1a0c4a041258a1a195496480a707620c8490d844d024a408c7f24125814e0c841d8844d0896117c90d8125055e122c0a38201147140f61d880490a1a51bc07b81c128562d6c22c9075296244ec81e8571156e172c81f931914dd463e297852b0b2d461e4678e84a13714340318f69007e426c01195551199457603184df0b3a407429490b4a28300fc7e2512f8a1a018c7b4803f011a407413d814b2939449e31582570caa46ba885c50d00c63da484d85da9fcb00641bfc049025a52c47f28b031dd60a3400f837ea1ff408c7e250eb9b2224f446d50cb927a3642833c6d1225a236a829c9772b12268a00cc019291d408e44e83fb1d9d407e07c812d0a56296a4b6c50d018e3aec4b64c8580c6137c044857d277d1e7e4bb89a10f3e269251ed39f12f125367ac93b10af22c0a3d2c9a313421e944bb444f889e2532504c9510f4a2572496c927123a24b44998931123e1e94133457b87ba172c2bd93b08b972c0c2e549fb8032531a4fccb150045278e2868ed72915269e4f589d306b6278a4bec0690a1a4d8c3538cce92f74464072493d9cfa134c642444f927a113c49f497992fa269c4bd897893ef133c2b984ca93bf08940c5850d01ca01a4a2990f921aa0d3a4e7ca4b262e28f2160c9cf13f227dc4fd82c113bd11c6238952a940f14342b285a3099e1a942f44a05a8be281c5048a04a00b1694a664ead8a1a1a947564ab39266281c4954a8d8a9e04a2544ca8d13e62acc3cd8a889ed31cbca224f4d85b60a8477e4f138bfe03ac865897506ba25524b6c18b0a1a1f6478986a712d9258e94c897c86b325d44b1835912a93c3628686b11ce214a42674f0b84aa0c2c14a4ef799da506c7394ecfa6523b3c16d4ed788e211b435b4ecf9d4a529a738c7171e1936466758da5229e39c26bbd14f1b39350e89f8ce28bab1af428683410baa56647ba4d298686038a68dcb51033531fe8b984d11606461c80e412580920d5431e82af024a52c45818170989f2ac4556879f150d2e5e6f58c7f24da33ca4a0c049298e2502572c50d0d6613042f442af8092007401080f50e620a341d683dd067a0aba2eac0a7062e17542eb82cd01c528e61ee91730ac645ec0a6494180923f9492a812d0ae252c426449378afe1cca46dccf3227e39da44dccf9190a194c73e47af859645cc75046d18bda36b4679914f1ced175e35e83410bad1a16662913f1c11175e8f88465070d175635e834123e211941c545cb8fa245cc80e45bfa49a029a0a3c3431eea1af428691f108e2029c77b8317028e195496483550c7a16fc3c2954f28c230cc9b345bf809211c418b8203218240f413f82790d121ebc1c34347889611241f98f0a814f0d1c2df8c710122029c19286050b7e0d1c2ea90190caa226c2e58fdd0036011c2eb802b05de10246a392b70fbe206443686d11ba241546c845d7814e17541a385cb1fba011c00b889b064a13fc466850d09a240742978733152a16b43a589248b97029c03485cb126e1a122e5c89b00d2029c8ae83250c0a16fc1a385d520320b5c27f88cd0caa55ec1a6900f0036096c95d81cf22a6236c218894f084617642eb85cb0c6e1c3c98c824709a23694738944d1bc5226e7de80a68da3441c6cf45d5814e0d5431e93a109fe0c7487590670e2a1af4466850d0b7e19543028d292b4e459444d91af0da2190435985d5098e1344af28dd11c0e46946c846d19a8e16fe2df8090820b14dc08245bf868e029c33381931282226c3688a3922ba18142df8fdd002e00948e08c29190a31ac29f85ed168116fe1a380a71282199c0c9889b0da20c9427f86550a2213e42cf915d0c0a01a477d91c1144616fc2904a398cce064c19284ff0caa144427c91650d7a569c9d090670ee255fc32086b30baa131c2688d1a944717bc62746d18cce064c4a086d11137029c1928347008e226c8dc8fdc913713fc32a851109f2168c35e90eb2592226a368c0a71282457430283470da2288c7ee8017238228e47298d3d1cfa014c8a04a399472441c437888f192a53046aa4a39805634246c592ed17c1288e1a380a712821b4416b802b09fe195428884f90b46167cab5916522ba0c943028667032601a4a2981fd283e190437c87710d1a) (ReplayFast.packedGroup 6 0xd060538321031614342688ab707d62cf41a043eb8a1a01a45b393190d4e2c5487c885f08990d06268862b0642039412393670a5e14ac2ca813102fe3cca123c7530eae25e478b8444846f0494121414d887e08dc14688e50b3104c6268859281fb029c190850d0caa05343b486830d021dbc07e84351b6a0a3c96b86b707f60dac16d40fd814e05343b795ed0a1a19540a6868125921a0c3b4877109de029c190825725ae03f45ae86f90262157411a9329113a315c92a84c90afe27ec29a423589de44ac7fe85350afe1322098c0fd014e0c840a687710d061dbc0b4868109fe04c4075879f230e26520b4cf170e7a0a3a098c14d0ee2143432a868125921da4053825709fe03f45ae86f90d6e1a0c277832102620e64147912b1ffa10fc2ae84c90a6a161c1278249017e0392098c14d0ee2143432a868125921da4053825709fe03f45ae86f925ae1dbc34184fb13ce23947758131049e068c2ae8a6d0b2e134429b8ef68263029c07e84ff12f5049649e8e8a81fb19540a686810a1a1adc96b92c90ede1a0c3b48771024a13ec27f84ef014e095c3498355092e0d041a1863d1e1e45cc63f83dd0df204c42b380fd099214d429b857f0b0e43540b480e30f3e461c4ba89971336263c1f584550d9d05a60ef8ef7067a313c0b0c161212e06dc6ce41618bda0cf20a6c0a702c24e9c0a680a7273e05a2114ca0912b505a60a686bb02c23c5c05383a90cfa1af40c5812509fe13bc190850d0caa0e648958ffd1ed208d42ff897d01ca27dc4bc86450d4e08a4496833d02d2501a114c429046e08a486a847307b908d60a680a706421954286818b0d7a05841d483990d763c5c27f82471cd208d4133d1871e2508d60538321029a1af435d81611e2e1954286818b07520e6433e8ffd1ed244ac09284fb09fe08d4224897b04cd0cf66558cbb036e359a13fc4692915091e52c8a89048e0684545835d13e61e8c54c42678496093ca9084690af508d60c5850d0346099c846823513bd099e072896321d63a1449e827f111a1fa4133944b209a33ca133c94512aa2664133899682c3053433e86bd014e0c84147816107f63d320b0c0a7029a19f4190828f0d761134222884f02c20cf42ff41618caa14340a6818b0d7a029c33e8321051e1aec222884f0732113409284ff02c208ca1ccc89d26520b6c75282a10d710cf60de814d0d761af44a684fb09fe17ac11d89791d0a24f4290888d0fd22e5a0b0c14d0d7a19f427f80a70642113414781bd2232058213fc2271b5a444c67941a18bda395a0b0c0e513550536053814d274e029c1908689029a0a2c13f828707520e6430a850d0caa4b2409284fb09fe13bc19e81610966213c78b846f0892068c0e684c118fe3b5c3c381a0898317fc83388db098244b2259c77b0f024d9c8b9802301fa14c4afe446f8caa029c19084ef09fe13ec09286890c2a05341d4828704fe0a2c19e816107321434964884f1e2e11240de84b304761b4423785d68da314348b989f70d671ac42eb44b38a1a4b2425989e308de03942ebce5f098b25243598958896745cc3c780230de22c5425981012602165a0b0c3990a1a4b2496b86b702c213142eb87c70f86162c2ba81470992119c00e8adb0891175e78b8b871cd236444678f12898b13143e3889f0f8513161cc8f17170e08140d18cab0892119c1ee937b1bd50cf605383210d120534145827f050e0ea41cc86150a1a1954964812509f613fc2eb89412a1645cc63f833d0046052c07d87110d6240bc78b8b870487236c6508cab1976453c6b3414d814e0c8434486150a1a195409284fb09fe16fc5ae814d20462274767844d088a100c0d18205109e440411942058f863fea0a6c0a709fe04942df8b5d06421a24315850d0caa4b2427d84ef04ae097400c814d0486464410284c5091e1dec63f93670aba14d429b8ea71ded1ace1ab89648bab17bc70044c599b603ac30a85ff093e213c22581a3098a29bc3ec85d50d622d9c26888db0da213066a190b8840b19542868243232213fc2df814d01d6029c1908019024a2d743448615259213ec27792d709821e5424783dd0d661efc0a385630afe14d49b387590832108c64c891d1246247c10289308d672d7424783dd22e603ac19080190d121f0479f85630a6a4d9c3ac841908460f3a260c0eb0bfe28e48658ea711b5090e27f814d014e0c840928655089a08ce9a381cc829b029c19080190b7e2d7432a88e30906123424a95ed0a1a4b248b992d70d660f740a68233048643520a6c3dd22e623a42609223029a08bc74a8a3994722652659c9a1134a1e5c4d148e98a1a051a471c0a706420064344862b09de095c2228d77196623a42fe87c70f96238c7844cb389f635dc26880a7064211340d184450d1218ac30a850d0caa4b2427f84ef109e4b5c35b86b30982236c5c38f3316ba0c8422284672446006434484070b0a32ca6bbc0a7064214346bb94ff1dfa3f1435892429aef2c0c0538321089a068c22284ff024a1a2431586150a1a195496484fb09de213c35b8ff51aee3ccc7fdcb8721d53fd685a85291ff640726bbc321089a00645ae86891aee08dc2038575196719946594d77864211142338b5d0d12488c2ca855d233934a65588aaf0f362a1a51cc9a50f32268a262c1cd0846547a157cd771cd5051e8b991d507b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x495425586a70d4a46f42f286d303fd07a627f85bf03ba03ac053832102622d7407e8f8d09de095c28686550d121dc43b486f90aca4ec42f08ed703d23b3c1ee91ad03e608220f4c0fd09de14347c680a70b7e2d7409883210d121dc412b87690df215942ef93b1249608dc4f383a91dd649542cb8f0d1df907762df813109fe2d7407e8f8d09de07740f480e52af20dfc1dec50d22e6157c2f083999d5a177a1bfc0a7064214344f383a91dc249547568f70846f3c5c4a6828e83d3437c35491bc83bb029c098924b0b7e13fc5ae80fd1f1a13ec277832104ae143434487710ed205a437c8565276217845eb81ed03d203941ee89e7075212347759255049e165c26481a30a6e13440ee8cf9283639f20eec99513421ea44bb4131814e16fc27f8b5d01fa3e34277850d0caa19f409881dd0bbe1e149b380eb1866088e9a382099932073449741dd8abe03f20a6c017003e51da098c0a716ba03f47c684ef0a1a04c43c4878526ce15949d885e103d20f7424680a701fa16fc27f8b5d02621e247c6878526ce15949d8850d09de17840f483dd075207b407286830cfa0c8422682231dfa1ac426784c7003a14d42c287a51342246c4b58701132104c67c684ef0a1a177c2b2919c81fb029c09880fd027310948f040fd827204c4053832101fa4e2c0a685ff091a120c9a88b5d048e15cc9d882db2bb20774122823d0bd60fac28686550d1e491430a83a7041208dca958b5319420dc459a8e7e86e300b401b803317f1091e2868b0304532adc0a341dd8a1a134455b8c7e829b03f409c83eb0262029c190938b0caa05348aa80450c0a56ac7ee88cd0876470c92286150c5a18ac1d3822909a207748c390b9119e5794637424394961e643d18a4c84532d9c98c86a70a5e3dd42a991ab119107760ee8c6f2bca39b20eece73166a00b401b8c26829b04e409880a7064203f49c5850d0caa2d740a6868f0ed210d46da8371051d0536053813916ba04c4190850d0caa053433c867b086a43fa0a6c0a702722d7407e83eb02620c849c5850d248a053403482291e8a0772114d4530a1a120c246908d045e3dd4353834f0ac61c420a6c0a7064203f49c581310c562b5409c8b5d07d6143432a80e5045205344668ac10486091c64c83b11fca0dc61fd8398848f2acc8c3424395822b54349892b0486326421087572be20dfa121c99b12e2248447c422982720394053832101fa4e2c098862b15aa18b430a8b5d07d6143432a8483091a0534a958399041208dc5598161124108261d88fe4829b04c4053842323c104e609880a7064203f49c582570a1a19541aa86bd1f5643a497184910c7a4b246da862b0cf210ec21a85db0df21adc8aa8371203e0f3a098c0a7064203f49c586550b7e0fac09885ff26a204e4345868f12fa1da407288cd0b5a14bc9d891e1086210ac147889d26523bac10441398262029c19080fd271657642ff935107d6185409c846f046e05cc53495df0eae57c209cc0a70c5616fc098832101fa4e2c2ff935116ba576412b850d0caa04e43b486790cf64b2446686f90b3e1cd4299852f0a56446430a85eb01ca05344c1858b0b1a130c3cf8ea110be213c3588443098a068c0958242829b03942ff84d1203a007c0a6822908860a1c78b86b30f3d08a6215884f051a23943cf4139814e1854098832101fa4e2caec85ff26a2082c2f585bf07d61434333924512fa0394466859f048e16b42978139050e3c5c11489790d521a9442784c7089213440d183bd0762090c1ae835712c10ef6227894a84cf31a48268cde8487394489f9279193d04e62958445109e25e49ed858b267e3f12098c0fd0b7e0fac05383212716143432a81311cd204e4345868f03161dc43b48169119a16b4375852f2762463c77589e7235a0a3c7fe843f099e4554353833d07de03949a580ea827316fc053832101fa4e2c1f581310a1a195434986150c5a11bc12187690cf219ec2d687350a4614cc297852b0c8a099c77291552b563f74218918713c60ef435b80bf14222a9c5438ab1150204e4229874684cf39a411b83b106fe04ac0e38eeb04cd090e2df80a70486011488c8fdc8487029c19080fd07d604c49c5862d024a185412183b1089a068c0e386851d0a33cc7788e7688df03f446643eb814e19549a341318b7e029c19080fd2716143432a81310d161a3c3b8876902d223342d6852f2762463c77589e7051e3ff421f84cf22aa1a9c35283eb12da3dd411580ea87d703941a0d00d25323e943d489a8826316fc053832101fa4e2c2868655026219ec4668735223219ec053867906423f741a08f1727b63f121a0c0e50f3e1d24358889d0bad04c609880a70b7e0c8407e938b119a0fac02486050762113422281c70eae213c07585ad2be20d044bc852b0b2204aa1f5c0fd014e0c849c59245026218ac2df9119014e0fac59e80a707d603941a08a3d1e661644ab34341930a25fc3d389728263029c2df832101fa4e2c28684d1156e0d043b486790e7e4d9c466852f0a56134409893970b290d0628684d1156e029c31585bf064203f49c59245031623341a086050762113422281c70eae213c07593672be225e42958fc31e650d0607e80a706424e2c92288cd09a216fc1a083eb00d24c642978b150b5a217c3ab844487d703a477281cd193224cc49587a7124d) (ReplayFast.packedGroup 6 0xfc19094631ed2095c9c8901d03c61dc43b48b1a8107029c166806306421434042808327224074104852f044608d434088cc846b018c05386550d16278c27f91748447029c19086890d4e08d2104c0a7007e0c84a31850d00c63da412b82230d4e082411ac0a7007e0c84a31850d00c63da432a91c301ce20d40f8827f088a4f8c224422d814e01fc00c803f0642518c129850d06820b3c1c441e38d1208b435383591cd1077e0ce80a7003200fc190807f28c6094c92582570a1a195478b8169051e0a5437187710e720e2464282232386111413f8f36833b029c00c807f007e0c84a3182530a1a07a4167819d09060e220cec0a704ae006428680631ed201fc0f4819d1f4608d20cec03f0642518c0de81df076609e45a88bdb0822078c0ce41df837a00fc1909463052a113422180210ee2104468d81df293908d60f480a7003200fc2868063046a09e40118b152a0908d60538019007e01fc785422d8d121a9454441e9814e006401f807f1efd046603184df102501fe00c807f0232029c28680631ed2195447b81e8823308b40538257003218ac01f807f22160c849c5850d0caa17fc11a8ad506ba0b3414382cf04f63d1424f845f232219ec225862b00c600fc26f8023296e046408e833286bb195428682350682464433d846329161184232845f0902029c190807f271608b41cc862b15aa11d42ff8257003200fc885861500c6442434984df13b2022c0468835029e455446681a30b3e0d721ccd187119e17c4708435d8732285c506835d11f10e661cc83bd075235140e88dda877b0ea41108fb51122147c2838d4a875322a46b743999a7638240e88dd286bb285c50a879714250d060538321003200fc82382378a1a018c7b484df1606503211ac07f00320d04053827b046a029c19082368683029c03f8257003218ac01f910b014e0c8401f90470a1a018c7b484df13b22c0c80e808d0aba2c548cb93670ed2104c42f8444846b1da484d422d814e01fc2868019045a08d4053850d09060d740c58341058e0e260318f6909be051a1aec3210caa04e43464341814e0c849d39140846b029c190850d0032018c7b4803f046a137c2bb817d203a08ec04685630aba413c143949d171e4d9a11bc28704f611144668757213508d603f80a706424e2c00c862b0a1a08b479980631ed200fc884832104ae137c0be833322ba40741d881c715d257547ff422d807e0b3c92d817b859e0ea4246817b080d07767a08aac80ff029c00c807f007e018c7bd868309de14347b4865509be2c0c0a3901d0aba4d9c3c3841c82632a1c532835d147503f61e183c5007e018c7bd850d1ed2137c8cb912e80ff029c99e8019814e0c8412b865501fa16fc00c807f0d161a3c0c587710ed204c428683bc8263195405383210d1e1da43b8868b0316095c1e483990df101fe0538019249616fc07e807f06fe08b424f855f193501fe05385bf09fe2d741908019249608dc09880fd04ae143432a807f03ba088c340822d01d6157c9d882db051e46b47fe83b31ed21be480284190852326449642238caa4b2434482098ee22bba0eec3210a1a15949d882db046901fe27f84ef014e006409885bf01fa0c8428683c513ce0ea4775925500fe1a0411689370abe27dc0fa86a523be17a203fc019014e0c841d492550b7e0f144f38eeb079213fc5ae813101fa095c28686890ee21da437c8565099215fc99c81f50bf232640e68b4a803304c42df80fd014e0c84286801927162d7403f9127079e17e43da849f07aa118c2af81dd0bd101fe07e85bf003201fc0538b5d07120394190938b0c5618b409882570caa0f3c79991af0cf6082426885f9119a17440ee897916ee2c4c5e68ef11769082632a80a701fa00645ae850d156e07a200cc1310b7e03f4286865509de13fc33e8209232200642fc849f0f6e2bfa00cc6550a1a029c2df8b5d204604c407e8321091a03ac11183a900324dd47e1801f126d0826286867d014e13fc34184ef0c5604c407e83410abe17e458780a70b7e2d742868655259203f41f5871127620f7407582db06423ccc3d28e69098a54f410486b103e62b921f5ced70f1217a2104d3b105b6525c10443418a1a03f41a0877f09de2bfa1a0c4ff0b7e08b434180a706420ea4226850d0caa19f49648b5d0c5a04c407e919d01d630cc0e693390b0215fc3d28125130508b609885f901f904c62df80fd014e0c8412b850d0caa04c4116868b0d1e062c3b8876906820ef61cc86f907b23da416d80171efd0e662d190388683062c28683c907521be492a85650b460e64503422d814e0c84098938b0b7e03f45ae8341079e08b424f83d508c60774458422d814e03f42df813116ba0d0489383cf06424e2c3158ad50c5a0ef439783d90dd642b416d9497045a154c2cb407f814e011403f83891fb90d061a080fd026245940538b5d0712561c053865503d10d060538b3d014e18ac1908131271616fc07e8b5d07d63ccc1f7838901ca0ef4395834117e50ef605381dd2af20ef21c4d45307110fbe89380a687d7029c1e7c655079207a681c81dd8b463e62098c5bf01fa029c2778131249607740f4837f093e118c458437f87f6279a0f4c1dd0262029c2df84ff16ba03f47c684ef064207a4340837f077a227445891ad03f211a40e6844886ff14341e383c30752)) (q (ReplayFast.packedGroup 6 0x13442698b4f18f110369308d6087e300cc3ca80191bd217b42d081af00d2143c969865b061e23044558dab0f221d6c0e38435050e27d2133d35b1cea17b46e988c326ca06bc4468d930fd2071c13380d5125d058603f81610a0a2b4c72881a11b9600cc1c6c1af16850ade76c8e5284cb012477e82550cca523405e802301f24d9a0c7c4d31e9d058603f801915a6399a0a6c0191cf501fe13280191d0601fc72b8d451cd6053467189b30c0a036c6ce8c6f21021fd4436843e829b09943ca8bb9029a38dc00c8e8300fe395c6a2832d176e39ac5dd82f5281e4bec15b87ef0fce058418788431d5e3aac6ed8a5306c63afc9e581af20f211e400587ff14d6063c42e840c84cb09943ca8667032605341c68d3b1a5600e43ca92ab1826134cabe8a3e871b0fc400c807f0f2a199c0c9814d04ca0e342158505064a18149e99421111a222c4368eaf2102309c21fd57d20c510ae282942111163abc840911118d10fc603f8e5e871b39d47318e431a9a17b4283851f111e4aac3f08c7d09a63ec217ecab118862a1a132c7950cce064c0a6807f0032099413d850505fa0e346998c8f07bf17b4872438d9cbe56e467642fd8a0a333401985ed168606bc0b08dc284f7398c7218cf12b723532132c7950cce064c0a6807f003217b49ad851f111a1fa47288cdf229638ca0b0c30f0cb60fc203fd5a70f2a0d5431e8e7f003201fc792849102c210c43cf823b029a038411884431656099417e8f1884cb10c42f5935b0a3e22343f48265012200ac13d426584ca314217ec65319d909ee6708b791ba909966008c3500622de211fca29171229220b0c14d00fe39fc00c831b09222394a198f0f16ae0c9c1c6840507be0f1478b83551e4a082c33385ed02c216042c58575046208ec0948b2b047e43c42158ca108960a1c28f805111163abc97c8d4a847f006430a8a9521ea296c281846f0a3e1334446888b00a21fa4757844f25f2549a0b0ca8714ca2ac453e8a3b08aa11f4132886510720bf203fc07f064a50eca2a8bb280ff00642308c4300fe10fc0a684810926125c659827b048a08bc11f8a0503ba4bc441084e102c2188c42491b32ba2552a24bc37315a9124e07282d720322522240c0191886120465982450bda0772240c4fb15aa156431484db096d118600c807f087e0534230828920a6039439484fb1ee60dcc89e923488c300643d28b8701ca1e4402083d107860b5408c443f89f60cf618d942c855f19bc6c5407f803201fc15787a5188632ca03fc14d067a01fc00c82af061e1a24a2a896f11be1e2c5c3827b048a08fc2418a0503ba058464b93f3258a2762157c14d00fe0aba215d3ef09010cf603f801901ca0abc3d28c4304f624bc4d1843f0b7a262a157c30f00321a2438786371e66183430583c507864eca03fc01906361244344861512de1e2c5c38f170e1e113403f81c704760cf41578ce2867b17b4694414d967a053400c8461067a00fc8f0830b1dfa119c962842b1f8912064d889c713de4ef44f24431989e10c43d487a1157510c66278a930f3a2a3a19ec4610032053479280e523c23bf423392c506a60f142128f0f0f3e525c8f0936908620cf4497446f8a3222343f4886d089e0dc425744619d2a00640a68f2509223bf432d8255062e4484229879f06da3f1433c828e88a7095432d91210ee223940b486791f89113e65082668897138c87692d32475110e4ff8ac713d510fe4d189a50f2e1e644d0858113290d6e4a4897706b6259221ad44713fd0b2e77e828ba9324b12144c7910f160f0c36f8f32814f029c09742878aea162c264427b847208f451c4205a67a3cca0a6cb3d029a0c84344862d28762adc26883d907aa2cf400c820506a63bf2102c72b0e524ffc2488b8716262cfc8898bb4829b0064190943b0d120534102848305123bf2102c14d06421a2431586250c5a50ec00c820507a20f0c3238f33293209ec967889c84f7185413d90f7249e111453481a30516046407287a521d5081619086890c5618943168615287600643c8828904f63a7439e8287089a068c0e392cf040909ee13d803f023109ee07284c504f50a2631288b306a619941e293670aba1c4213dce69170e06847998995078a15d42c591b4829b124485f83210d121894a1d801904f6542c459866526ce1574267814d0e2109ee13d82cb1d3a1cc4144814b0e211086a2994c287c30f84384441d81323d5a20ccadf1e0110460f6954c852b1bc414a43ef8f2a233a1f5c72b1ce10f3e03590d4877b142c57f43b38e5e3ffa1d4c0dd13190dfe2878cce86e71384a94436b86d651ca1aec03727190d660248888868348c45a443338ec61bca160c5f922490a56373900684ff00645b942798a0a51f213bc3010db1095e1bb827684a702542494235971a4b02116d2a11c15088e26e8740841301147ee41e9805a2f820f1ca2114e6289a0cfc0e71329067639587530df214bc2958598814f161487d408395462a843cb8a9e80ff2b549ed838c803300648e6819d014e01fc925801900de17fc1cc8083033e4bfc77e419f86fe492c190828f033e10d41b9868883bf118c41a419f86fe492c190825d0caa0a3c8d6912b1e2e10d4210843323862494344819f0d7a1ed464c82c08107006426f80a700fe492c0ce83990bfe006411681e901060b34286806303be) (q (ReplayFast.packedGroup 6 0xbe466540fd9cbe3a4407e81451cfe0eec7398c7900062bc42698d4b0122267c02993b71d250eee07e8145077639fa07ece9101fa0fac13983eb1cfe051407e82d718f202443bb82f7005625240688d4b00a64ed49c495071d261344193850d0cc23a7c99584c70d690fae1f58e7f028a33b463c82f920621fbc46288ad0a5e039421a452f809a136c034931916ce15742b1863b19da0be412a8023292a3a4c8b48f9f0c2a0c9c81944438cba29c21f5c14505ae03f46768c7901221ddc76e8949064e03947ba81e1044a15546f2414581fa4aac74880fd028a00fc26f81191e620ac416784df1d2a2f446768d4b0dfa3a4c28686612236091c1f59390828b051426f80fd1d2a39cc5e88ced012217f48b092071d26110c3ad84952775051607e87e51cfe03f40a28e90887f456c27a860f16410fae3818f78828b010474a8bd517a233b4a36806309ba352c1f588ef087e051408c82b1059e527437e8e930a1a198497a94b2887f40742648e9309da429446343eba8da352c26e8063179e2f445ea8bd30082024452e914b0bd61fbc3f38843115a3abc02c8e930a1a2c0c80e8b210c8205f408c855d0ac60b54244873b087e1f241f588c881fb03f470d44c19f7a4dc46e940fd81fa130473f8e73000612ca291c4db0a333a7c9958b67098f182484f44c580c615c458a8ea12341130607e84fd1cfe386c2608c7909b6474c995819f1b4e054c261931901d226542c1891a898715ac2b889c08983386c83b84b39a964dc4240cfbd1bc903f607e8e9088bb136c4c143bb9ce633b463c800300660be426995311a9503f667680fd05f239cc7a58959060e4584a6f40fd9cfe0eec73f8ced01fa386c17c8d4b0a0e502207eca0f1cfe03f41ddce931c361204676419f8bde386a07ece7f0082018c270804f1606143480e8ab70aba03f40738eb92192504c2bb857d0ae2067c84e8f5b073213c4832877b23221f2207ece7f0082013c07e83bb08b903f603184e1203a158c2ae850d156e03f42a585710cba46844f1949c81fb13842868ab7160642747ad84f101fa278c0a3445d9bee333417c85ef08b90eee17b8e1b19da452c2f781b5077512ae013953080130bdc30e8008892f0cb47cf44939c66134c62a44818a0a502a22ec1b527ae0eeea04829d8fde1fa427184e5118a223479783ba80b30be4325832d0a12231c37e8ebf0e1638d49e8869b053a4d5c02c845d10a111f617c843488c338d422ac7fd04a5112e26d9318888700cc17c91ed268510fe26e93ba886b0c1c4ac44258f3a28a43868a4487e313ec76642679ee63ca20efc79504ce077c3ba849703b90e365c3824519650bf677e809084cf1e541f841df8f2a099c69440a98f2a01fc1c68175015239ac7088e5708f638441cc85ff150e18141928d9d036627d40e1843b27961a2430a88a8815310d40ba838d00fe1e5400c85ff1f7a02a42f984ff064a1814488850503be11ec543865b0d1a10ec212929d22a5077e3338dcb1ca232fc0ef8d88815313fc73a8605064a118405495f31a9a4dc46f441df8b423f320bace7f00fe0e343ca85ff086a17cc00c82fd087e067c282844327ca265444680eb0fd221b422581c101ee47bc0ba929319aa2a5c24f8d6903bd112e225929303663292225c5f308aa27d466a8ca5152e418c21b843b100d10fe2f98e7519e200cc0da8b4313ea070422542fd80fe0e343ca85ff086a17cc00c8e93033e244c282804f08fa10fc66a8cb708f62a5c46181a9132a0bf47a2888d13ea521c8fc843b086e143c41a86950d123b7c555447d99be2e9472894f121ca26546c982651c6511be28491a2889f00b4227445580663e9a227c4d328610e3603f879500320e642ff838d063a10d42278e6b08de259c22a8d9c88df46ec63793cb1bb611bc3028d9c88df06a4aab91932219113e18e91bb089e259c2378461063a29944b391bb09fe40a40e1915113ea034c9f2888f0366309c6bf8d0709a63b52237cd9308ab06cc0e189f4889f181418e91bb09fe11542308911089e06a40d98d60889f1414250844f289e16844048d6088c331f44048daa88ab4d6c73a8dd3195a025c2d08913089f3c5444693e4871b39fc676807f0f2a0e642ff838d086a00647498505087e110e66f94f1036a364c0e089f4886b01fc70d438d803201fc1c6879507320c6c73f8e930a0a10d421f8cb7035216849b88c8f1db2300c01684d3262a50c444686151f662cea21fc033036a3e9a21accdf1ba606d49b88fa71a76009c76c8c68871b1e541cc8cc51c3e38447048db9006614141c6442b8066435a206c7510f161d4c27c4295aa3e008414a43f19562310c7928267851244b20b0c4e3115501fe03f8b2900fe05847358ddb279600643ca8efb19c600cc0d78ad31cae196c18788c10f22099c1f88e3705ea02844ed8a6b0fda071c3cc8ed31d8a36721f8c79500320c3c32d88c10f223bec67181af23c20fc44d2892f0f42108c4bb43f1a3c210245de8bb904ca49843908d9c84cf0c3c77d8ce3035e2b4c72b82671c6e0bd44ed8d81038e3672133cefb19c606bc8f0840904ce47746ce81c7125d099e5de8bb904ca4b4c6ce416180fe058477d8cec82c301fc77d801902c2099c01983f10a0a10342f690e5168606bc6e1440d864217b4282803326a62d0c44681a3036e1fa4436840d0532) (ReplayFast.packedGroup 6 0xe7c82b87e724da457c611439fa09236e21c4d24d062638346368d99036e499482487e71a823abc2838af5064e41149358fc70c9214d46ec4373824a43d483d42a7854e49921b5d2650fda3ed4aa18eb318690d4e27f830f0cb63b2c171c68f0ede081216fc6690b4e474216acb5d061e196cae7841505de008412c825b06a650bc1ea83c308da3f4ca8f84ef0ee23fdc347411f81de00dc2d081a91152418c82c82131df1046610285ff0771017e12a91e1007e107c02f839f293a44a2046c5a104a501fe03f808f023e1b1c884807f040a047c363876f011e13ec24a804100c6137493e90a7011a3f8433f86230bfa473408c84451d3a43dc7f19308859f28ac22642c780b2161a142c8ef08362c520bdc5051a71023e047911682df141c76d40db85f212c2047c07f011e036c102408f82de035403f87d902f60064047417b8d8e1a9c26f8b6682df58140b7946a823f01fc0bd811f00fd09ee17c8059013905be0b7827b003218da13dc07f0d8e05bc0bdc205007e062c24a80630a1a137c88d9511208204647b4939124b215742b1949d0d4a05ea0b7c16f04f60064aff91cd006602448a587e70fd63abc4028e931b4e3afca0781b7229e14fc005826902290a067588e3484f701fc363811f840a062c28684df27221a94353811e82df0a140e3816f007a01fc0c5827b2bbe2fbc10286c701f2125431285fd049204648e684df0a1a446ca8882cf170a203c4248281272109ee0b781c7076a140403f818b040a1b1c31285fd228a137ca8888490aba09ec32f42858032071c03f820526ba17f47969145239a3d5432942818f0205ea13dc50d00c605bc01e85fd0232137c8e6951105be14ac58193910ade16b48a4874b21c5081636680190d9501663f780590fcd023e06a817d00fe137c17187d926322d9c851808f0e9a49642ae86cb0e761b842fe954082f717f43b390e30e6e1be42098473044a111c1408448823f018c26f901d0e5e158c58184890bfa157428684cb223605f43b390e30e6e1cec37c838905aa104c4ec808f08e628ac112844680ff01fc08f84fb1fc2188c314910928da0a140bd836b1f8200648e69257099a068466a93651b1105ee7e0807f023e13ec7f086230c5200641b5910928da0a1402091cd0232495c266827b056233b40bd832d07be34aa0bdcedd278635fa03fc11f06d6473403f41458ed21a3208fc11f028a399208fc36b040a1a140a28193050a047c0208119058e0b3c26e946d04aa0c1c0bd411fa39a17b4a36811f19de35442838a5d1b0508160a28e8682f71aa421f41458d0a05141b5879502f60dcc102417b89c205eca36804104aa0c1c5a381190d52176a21ec2f912b1051634287e50289056e01882fb247e3e4493b41458d0a51b41b5815b028a47340d08cd51c560bec0188b391a65056e72c814582b6051421cd1cd199905160ad868509c251b40a2836b05ee473436b8507191d056e34284e128da05141b58439023e0be40ad8cff0dad10e601891fe88173dbc416415b8d0241b429b87ef26b2231430a90b2828b05141b58685041605f427084d5137e297c270806f0ebe2a942208439087a10bc4f68a83205a29dc53f84790212056c651880b035e216c20544d58d0a05f40a2836b094e082c037875f09aa14ec0818145094e01bc26c453b90fa205443b885b00de056c4dc89c3088210e421e842f136226f481689bb08f2328c0d7840a89b3367c6728bbf17861364340940510f6150429d864d0c9e2202342d2ab0d0a445a354d55f048d1a5697a8fa08d0b1a14a7e4689a39a337a342d60528d63f041b58683806647fa340c1b70ebe41b4a0287ed09d25072305ca0104762aba06dc0db0c1519f6246848307b919ee0d792e1000a55c233cc4c9272a27e2337c2a9004519560f281bd04950dae8e6836a876b0ed4546436b81fa44441b544cd8a0e20ca1b5c0fd02fa1954a36910906d639a4679801923420ac474d866f1c890dae00c84e102fa17f44248041251a208431486231ee651b48d08063284e13349c885630ade13d4a1f86f90eca1f2c3e0836b091243dc821466fa81e353a32ace950caa03f232ec2cb225119562fe8019092a1dbc3e587c70e6e43dc18791390d11194e24a85fd09be05f44ec9281038e2d3c8a282d51ea6092231bc03f05960462315ccb9289a329a312c1c72be91836953865e8c170724afa459d89b6071c8e9804b02e651e42a68db709da12f42ce801d20c2132a2edc2c7087d175e0b981c7049d16fe39684cc8b7b244c8fa4059908622b475780588b230ec402e803f04aa0c1c99e802326de53622c3c2f920d915f6a4e82368af7420490793528aef09548ad4567805a113c2698f7d2711115625084552101159650d809087eb1fd405b42e3807e3c9a16fc50d1606407426582d507ea100c094823b1191079e034850f008e13f40688f4316b23b8c3ec8ee705c6079c16f95e909f1047e2a6811e8ab30b5c4a4452d838e36da294c0630a5a14a49df80228aab013478f45358812415a142c0db050914ce3718ec6823f3d6c2708041097213b45908609208205f492b811f0e3a580c978452f81d2480a142c4fd213a3f84771905b23920a1475c4435a8d2008a1f5c327039e2c9a1ddc02721ad0ee61cc8994823f010484e84bd09da4184590408d823e0ee4046414585ee)))) (q (q (ReplayFast.packedGroup 6 0x2a6c3f387f1060216bc2db8eaf04a624347f4854b0945056e02980270cce124428286930f2a17b43af909902c2230c361815b05e6068c445888f1d5e1f847f480b3064e073c1c382b100ea053c048824928f217e42a246378b5e4b1a29dc63d0a76189667a860d866633b229dc63d0a76170e19990a709f6141432d93df0a890cce27d84db0665151674a93c31b4d14ee6a885050a76014c05981cf1fd20c9c26d86931d22142c2af85f9272a3d74902453b8fea1fa493692651bda41a46d744a38a8a0c9c7f8834085770c9caa89056827744f481a412b829a04ec09591b91d25034e06991028257053409d9049057604ac0348f6b043b46e4676412b8c7a009c1a18f75039e514c28a84db23724c649aa855d094617bc91481b50fda05847da821d1d66053c6d38e950096474c2a686bf09e212f44f186b729b61deca8e812a894746e470d42bba372074e00c8e90827705340e982bb0a7604ec67b84a3009a009c02985071d26136c2fc90cf26624e946d8806d21ea06dc25d916b09de545a251c4a3004e014c28384db012248fc17d87e721323abc74d80b30bfa073c7499331274a40dc00b806d21ea2c42199c50b156e0cca251c63d094504ee15d813b003218f42ed8e90827749342e182bb004e18f428684db0bb62c0c55b809105f6183435f849d0bfa04ea306d0991d29176e28884a509b62ada2e1c1d30b8633b209dd3bb0276083432087810ef61eac86d953e8b87014c15d81d30c7a141c2fc85db0b8617b428f888b1d5e02cc0e790ad0949176e2fc86bf093a352425245c39626129229dc14d057614ec6a941618bda1d7c0b095648a7718f4295c50d09b62adc6a584a589b62c0c28685f90abe4e945eb86412446575c8a142bb83a618f429582bb094a14ec251ce9909f6128a29dc5ef0a0e14ec01395ba8a77006467a452b83a614ac29d8e252a6a014c2838cf7004e06d48b59565039e37bc749936b1d35164e2af85f70b2514ee0e9852b0a0e14ec2e1924d0bb60244713923f05f638b43f38db91d5e19ec7f48f851c35176e2f6875f02b602422e1c0270a83141cade453b998e54d47168cb88a6732e467c83df19d914ae6a981d30a5632449268e5524da1fa44468f9b0a7514ae6a98e2d1a29074e84181d289b3143427e84db1d3e4cac55b85330e36427c295860c83a7074c31e84d92a6a150470f84db26623a7c2b7d3a500da43d22a0d5351c362dc429544d989fa1364693854123a634322a0c5ef0052054c26d932b0a6e520c8c991708a77352c29ad55d1aa914ae26d932b1d3e13f49d2956b1205136631e84fd163e352c26d93a52ad6135674f89032655074e0e988dd1bde00646f644cb9a32006468b44a59c4a006471144a39d322fb41998e9288f3349400c8d268577354c00c8d5083a718f446e81d309fa474c6b141d39b72074c0a980290bde199c68a922509a23a7c9958def1bca427c32093a483a713f46f78b5509b63a7c9958de50c5e189c2a295dc829b31ac15d814d03a63f9c7de80df2b4e4dfc18c81c92a1a005c00d924109da13c473c864b0a0a128c23c805305d60c9c97c92470ff61344456869b0c76132a251c8fb0946014c1758327089a491a251cd131a764704a7544799a2606b468141d3829a3f9c0e944738a1e01a42b1855f1689074e0e98e0a843f192c2d0850526a647d4446888b094a128c7d990570b863c143b0847283a7053415d8fbd03a617bc282831908f218140e58d3f1bae014c23785a103a206a43fa8823043e42f47d98475271d11e67de8d3d0a0a3654029890f1ba9074e18c81d30086072ca8680ad09e211e42f793531116192c2828d1304f206a482b890708120dd417641d3995a074c23cd5351ba9074e282864b0bde4d4c44988ad0d2e22347d9888b162e344c68185a104f251d482b94830b86129425181d31e0a1504239c75d0db50f9628293af1c150afe029802902a60f9403a82bf04410aee6358e7b029a3f9c69e8e7308e605345d38bab0576470400f90aa88e739ec236d24d012110fe077909088275524a0f414d829a33821c4c30525750dce2fc9036829b053463542a789a247049d2806d06e5053615380270712053428295bd0826382c21f926d24ca2eb46ea81b91b2910fe248831b0a0a1a4c3f387e91d5e22344618d3d1cfa014c05986c10ede41ec2fe90bf039e51543e3896f206e1e4a209ce0b1cf2104c44687e924da48fc9328dbf16f606e46bd44138c961414013851f01224c4c69e85eb05f648fc2688e7300a62a6c3f785bb115a2c648b5414d854e053473c8e7b01220bec91f87e9111a104a1c4c2a7071210fc282922b00d211368e08e72887f0e2491481b50fce3aac21f801928b2515c9338dd9039e42ea21fce7b1cf20e2491487e9111a024417d84139f3639f4aae8e728713412470542a7854e18f41c443df8abe564a1c4c255291a525ca0b838887734d1c1cfc4f724b90e265d690af0f5d0dae82b87e6854f33841c4820b198249341b582a72a46308c6818027108e3e9c6c981cf03a2366c2fb92531ab90a9e6cc82a71a810dae1c485ef04aa493486e94e106d6548c0cb8d9686d73664a8c836a87133384635839f071236542828313036e49943f38eaf1a7a2bd4193904524d63f1c32485351ba90e7e1c4850504aa0c4ca708337194241147e386490812) (q (ReplayFast.packedGroup 6 0x17b43af804b0a8a41e426d8b67263222cc15585630dc21bbc33e8773155e0a1c5c345458a1e01a487c9363055e27d2025c5450096136c2a68b671dbe12f22a2c50f00d20e369b1859c86770bc48dc850f00d2447433386c701fa1e542f6875f20f20cec2878069223a0e5c2d5877311ce1b84459433b8a1e01a4557828707190bc619d8e6523720bc226ac4fb0cb60c3ca5c928923b656d21bdc4fb0cb244dc75e42f18a1e136c5b39319272a1574a5c92a70b5a22cc3ab82f086772ca473242e790ea3b7cadb4291806a0b9c19d829101d20dec00c8ee30c7a0c7c26c437b85223ad419d4341864e073c40642e7806a0cec29780351a6a00d419d834105ce18f40b086c7012a372c1bd80fd1cc2398c2d08ee31ebe17b411d85bc85cf00d41a0833b14820b9c1bdc2f30d8e0dea173c1bb09fa0a5c173884086f73984731836901f90d06ad6833b8522335c69a8507004e56f470142918c7a058472f417b8a0e05ea0a6c04d1dfa18b4185825516460a42082c6c1205d00d60a68035020a46e463c43398fd22064a559226857f301c0cb8bfc82b706d40db8c1e820b18f40828c152106056c18c8eb52b3e3d7c0d18c3b189230a42d0928703a21344862932b1d5642220adc2bf0fc50416082834106f6038c6028c83067630542838e2d067249344ce830104b20e3c35f8a230a3e056c44680311f6630c4620949118b911fe624937118750cee716833a86f718f4082834108fe075c1bd816109aa141c7168c39289e4934180932318aa102401882fb0dfe056c61385eb0b3913560b08c7a88ff18f40b08c0286f7304c0b0c5db02c10d0600c8c8283af058463e410583ae420c18c8eb51ebe068c082433f80a24cc2082c1050c7a142c27e84db274a3a7c9958ab712090416a2787e30a0a147c4468fb3020a170215fc5ef057e2b4426d93a50b4a135219dcc1718964dc461e42bf8a1617ac5118f8b077a136c9d2877d09a9075e31e8c0518f20cec19f837b0682277428281d7057e2d0c28f8001000e222c757847f181a4c4460b447fa5f20c9c2858545208a13dc7c7437b866631e219fc33f068317bc624433f8a0a4d949e08c28867731e43498160857f14140ad851f26ca001c4458c1d262230aa0ebc50502b6147c0038031111654bc62c41b98096071c26d8db72306474c2a6817328f2167400e84ed097a0ed49f589f6818b06e4062925c82b7147c44687e902772de461d412f83a2550a095cab7027503162798ab6806b053409580351fce031206ccee70a1e01a409740c5829a04ac01a863d0a9603640cb864b018a136c5b391b90a0a1a4c1bd81cf198a35bc0db92650fce558415494e081b318f406291b90d2603640eb8cef0d26075c8dc815a83af136c98c856316ce46e4287831b0682136c5b395251eea0cec0eb40d98c7a031426d93190aba46e4287945301b217bc4678e1d027641ea06cc63d057e031426d93190aba46e428794530a0a03640add457039e388c0ad8da8857f031426d93190aba46e428794530a0a4a5467a80d989f60c6c09d84b70a6e44dc28f91330d1e22342cf95c0818b136c5b3863b2372143c03494530d26036423f80c50fb20f1419382bf067e3e7c46588ad0fd2224c06c93530bd622d40d1904d19d90afe06c87d921a6143c4598875057d152e2a6856f09b62d9c349804b097a4c642b191b90b12065c2a5837a8b13429c8dc8e908adf11fc0bf8b0c825f04bc5a2454b8a96080c1e890f48a97136c28780690d2650a21bdcee701b2386a1a0c20307a2191c30782bfa54e44ca11ac37706f6101a09dc4fb0c5204ea0ebc4fb21ea183c345415b8bde054c310412f87ae052426786470c1e57ba01ac15b006a136c74f869303aa352a01ac63d02b600d48418eb5025d075626d856f266104be18c8f5f0346567c841864b0cce014c02384fd0a0a136c29d8e9f265604bc2f79535275e2234449888b111e225403e88ad1d5e1f844148697016a075c0ea8327065e0d0412e8235057e2c921a0c54b0b1218cc3748340825f136c097866520ca1cb49d28b68825f152c26d86670c6618249d28e1a806b420c75a84db26563a7c27e80470a760c648418035025e0954332862716ea1cb49d28bd8825f427c30493a51d2100d626d83192b3e014c27e8505066604bc32d820127be233c2ff8e1b01224a6c6f28da7121200d2326d29b241918de2828e232412223c3f089ad1b5d189671192871bd9170e12d82ea85770c1432d804d0c5a3bf415d92d08b5f13c429dc4db1c8d0aee1b7903a82b718f40ad80e3057614ec648850500a6331ca9a93af11163abc05980b5039e0c9c65c95c719d914ee28280272b7a348c02980270c960c0429d809109b61414ade8b710a8a35c4753926526ca45ac3f785eb039e22b48498e1a8a8b0954a0b8301291a15549ba801d0f5d14ee01380930c960bec57d8b391536240431b87e685770aec31e86248577056c31e82ba894756f4691438785420b6215dc0270a0a56f42e18e2282b714ec349863d02c233b431e869302c2056c6a5416189b6142c998855f0bf24e9455b801700da43d432384bb0dde13bc81b85df03de1e34a9e92231f01056e0ad864b0cce141431e8e950bfa16740b0809100a6009c6d381b724ca45ac3f381cf1d5e53747f482bb1bc90586013864b0a0a0bec57d8bd51672) (ReplayFast.packedGroup 6 0x3cc47584d30bf6125432a85d7065e134c8898d8a82f334040bc8d8e865f32c45318c9e863b458433b43178cb613e218ac01919ed079ea5e888c81e703cc7f381e68607387c5c18daa851f1afc90a849b070e0e2a0f3c1e7051e352c926803509a600b42538019260a12bc437888f298214d20f3c28f003203cc01a84d303ce0c0c19780191d22037c2698daf2a76568c6f64303803242141818e9083cf00d414781e708d90b16283802d09a648bc0e7931d2096053c3fa91f30f750a3e07980350c7a0a3c18a8d53058a0c74ad38448858b133418b82c5082600b4269931324c6223c29b87e11b79104e01684d3094e104c904888d10da4c14257456b805a134cad04315862a354a2a5c1bb242d0c5618b8315089114f66918b831a11112668488091a450c5618a831d863a13fc18b804311e63ba40d18505005a134c2508d230bde4824446886d095e185468a8fb30b424fe48fc4315858a129c2248615260a0c54a308d510086134c25094eb163e345491780f703e607e497244498a0a113a209cd2526da347218bd085058b141401684d32b423422147c0f3006a0a3c16283171c3e014c2698b83250e4fa46f4888d111e2fa46d54317806a134c18b8e1b1706369c479864c862f05e402984d3062e4a1c9f48de7111a223c43687e1069e2e0c6d4434f80864fea18bc1791c390b1601a80f3051e134c1628317069e104c7128b831b61104e26988f31c4a4a1c6f7434f89a638a45c19287241a36cc8548df0865f388c5c18dae8607134c1814317806a03cc14782c509a60c5c31b84ff065e46fc91b9552865f35c4943865b052e358a18bc4d30c0a0c0e3128e23245e073c90642c589a605e47128b832a6a48346d890a91bdd0a3e14782c52b4e0c0c269834f286e441c6d442c582f2079c04884d31d9250dc8838daa851f0a3cad380df09a654ec1818ded069e568c6d7428f89a605e40f380911d9250dc8838db083cf134ca1b8ed082f3141c04a802d09a6128432593132336498c22787d5111a224c2d88f47115a19b434b8830826b159c8b040f3806a03cc00c813529923a4401a80f3026a134c00c806124020d0ca6484a71eea07dc6dd913f1de249341164135806a03cc31e813519da006467a90110a2a0d0ca2981fd1eea507c322954f0abe07dc0e7802d09a6331c3158cb9293617bc0bc85a124f614dcaed8cf929823efc805413599da03cc01a8019005a134c253924d2aba4b7c257886f111e530444d40f381e6112401a8135051e41240f342af8abe17a2147ce9909a6141491590491c45079e0b482ae826b03cc22480350c7a04d467681698a1e104a09ac02d09a633ec282904919922e0c9048ca9111a21b4257861525be01240f38049058a40ea079c03509a6018467b803509a601846488035089205a40298505005a134c250851d2862498c0f493fd111a222c29e853f0a720fb4757904b25f204cc1978053012a331c585813501e600520b4c20b0a9605a42b58c8e82d332442af85f90a0a33d418b802d09a650c493181e927fa185429b82b1029e0a3c2cb871320f605a22a5c54b1922082c2b5c0530a0a134c28e81e927fa1f54446888b07da21b4757904b25f2116c099832f27e2202c58287da8a97324428280530abe17e4285802d09a6128428e943124c64ff4445861525be14dc0a78eaf257e165c8258649039e40dc2f184ef0ea6221c5d78687124a0df41264449806a11242a594c919ed152ea6481972092331a224c035299233dc01a94c9109a112426984a12626223c3f094eb09a600b4931853f2862185412a82ff226232e465380492bd5112601a84492992134c67b84a126da065c65e94eb21a632ba224c0352992213467b802d09a612849b6864b2626323457c8afd2862498c446809510623d1c42b85b10ce9106620c8ee4825704ac33c44358cce148a1c6c2fb1c550afe5fb82bf18110d3e02180df29dd0d062838af50682412a157c50f00d2515c9669459217e0aa479d8202852340ec3ee8fc4850f141474b427d8a0a2d0a0f3c069066e515c8248255086a4fd20cec72f0b7d041687b924f0ede1122025c76f020900d601a804b18c5028e75590728107143c0fb85a71eea17a4193935e8097012c01a8e52809700d431e829128a601a4287804b0032136c8dc8b6726324d542b1855d069e079c2ea828709fa011c74f932b0a3241943178f3f0ad615c43a595450cbe52dc0ce84730eae008c750885f04fa3d7c05194871eea1a9c07e89c1010601cc4e74287803203ac3ec86a7050d079e025834f09b62c0c9aa931916ce46e42a581e70c7a514c7b281e10aba158c00c82af0cfa0e3411882250aa203f42f689f48aa30814352873b27cd0e3600c87d90d4e1ac407e85ed0f3e15d44ca434f89b601a40d594ed0032143c034838d02e6153426d93190ac6514c31e8b0d069d110e98190650aa2110c837454ba16e012a261ce690ebe33640d78dce8097012c26185458a1e01a426d931908e603ac02381ab0cf1130e8dc804b0baa15142a586c701fa1e542ff84db16ce4c6474f932b153a509c26180731475152e31e94530a1e15140cac04722a60c4432d8bb321a206522a2c04b0a1e03ac1af82f109f6136c5b3833b861e0b9a178c6c7050f03f43ca81188097079c178833b2372199c363850f00d2514c31e80fd0f2a))) (q (ReplayFast.packedGroup 6 0x498c29b844f295e0bd44cf81890126444c9368137034654ec2fc8cfd070e261a06bc0d702f2035c26980a5262622343f4904d0a0a113c0169263295e0bd40c48093026f14145e9817e81af01a42878099014a0d543338193003246f40fe80eb1dce3aec8f180d7039e081c2af84cf05523b7c974830f013202941aa80eb005a134c88995371b621fac7dd83ab10de465416b893b286a04dc49c826b1b8d081e01684d30a0a52bc91586aa83fb0264052835503da17e419d41e782f6194442b869d0d361d1430190f282ff1c1c25085b30ac105ee39187250d3d05e600c8e9282d305a40528c7882d3012c0ba80a5006a129c31e816902f214042688733003e267426892bd0e6601440bd83ed052d05ee0bd8bfd057e4d845fd417b894200cca9b87e702f61504172417b989a36e49888c4a82f305a46028019094e00cc62492270fd222340bc88c3190505e600c82a682d3129c0b4850102f605e41c5817f072a2e0c0438bf882ff30cc2af93b10a16514c034939b03fa0d0c7ec917b25ce553c37c83ab0a9e1ce411a9321201105ee6028033010e312c1978c8682d305a400c93c102d505a60b4817a82d70dc40b59113183e43b491c417b82f601841624169803205a20b5cbfd17062fe2062c5071825012e0ba80a5006a18f4025937f002e52149bf83190392037c9bb950d2b4e12447de8017248213b47b4802501be129c062824902fe480414791610c6a12bc4c0886f273a223c0b5944b2616304a0b5c5f90abe05ac0f7824f276240520bfcc3f14c630b2062cc3d14c630aa025c175014a00d40bf81e7009654ec160404b980a0c6c0de8491006654ec082804b28960314641951304f9031610384d10189081e869817883cf301400c820682ff05d40528035094e0c04824817f0032267428693230a02007c7d7841702f213448e082ad203905fe0ba80a5006a079c0ba90bf20920c0424880a5006a18f420e817f02f2134463c824d09c6213428b92d321d9093632d90490a1617e43998ab7003e014403682ef24461024126824f182a30ec0e781a3217905fe824817909a231e485f865b0602142c55b855f0bf21ccc9d2953d003e01b40bf92050b360dd46ab90f5110a177a20ec0a5083a142c63c441d806a05d485f9049014a05e42688ab718f213440e3863d238254f400e801715890fb6268930d23810e5600c8c80871700645fe8c4b069f50f4043432f8a0a48e2172cc0d182e09e460c42c597ee4a1c5fe42c19806050c63d42498a0a1284a7592d51839081e0a18c8083cf32040a18c0482f701845fd417980c230120bac0a518c503ce36380fc814b05e40ba80f3006a079c9ea800309a6129c16085d505ca4c54446886d220e05ec0528d8882f7134c016886d095e129c1728003094205ec68f82491a21029602181bf2772029427782068583134c1608e031706362a160c4a71c060b0416295e28583129c16085072bc50b0601684d3094e1284904888d10da12bc6e682499f6617bc2d09287035247e445b89cc83cf00d4079817502f2079c2ea84d30032540498a888d10da441cabb41e782ea05e407981db01d2142c00c855f0622196c887941527e60bbc00b840f27ba133a0edc3111e7a144c00c80690abe133c87a835282f305e40ba80f3006a00b426984a703ce000c1728e610a3a498c227888d111e14fc30e886d0fc2076c69985671af1076e26995e100a60d3c0bdcdcb00a6129c17284d317222e4c0ed8e6082f305d4079803503ce05e42fc820b005a134c250863d0abe4ec45eb95e1012a141c029817b1cd208142f692cb262a489484a888d1116223c099886d1d5e0e543f084ad095e4be495b853714620a6c22d83ed021a0efc91185971e2e29e20bdc50709a637ec0e7904b1d5e4bca0bcc00302f600b4269953b05820924931853f02f23632124c55f000605ec2fc802d09a607140b9851d24c6222c29b8eaf0252165c8258f17039e178c3d982488583000c25384a1139a3adca758d1083cf03cc00c803509a605d477d817b005a079cad08d8a83cf03cca71418f8f5a105494e417581e605d401a818f19ad068620e925e831f063c00184d31c063d2469a418f8032134c7018c21245505d607982c119aa03cc1978e690582068401a84a702ea0b9498a818f03cd0b9628382e4831f024c01684d3094e12840c79315111a222c44787e910da3abc3f0925f095e16cc42b866b139a2e6c5cc8ed524e905d601a80f3065e39a416084a700321b2c0ba42c181e6335c2fc80f3065e39a401a84d3094e444c2f682c10a0223ac1c5956b1b1617e490e8173038e0ed44958773098626621c5c6c913290b062f6803509a6444c2fc80f3005a006416080e502f64c5444687e910da49b492f84ad034614dc4c383872a76356a1c3c1732a06175a160c03509a6444c07983870582363a1c3c5f903da42b4289863d02e6059c0e392130cfa120c24691850556507a160c5052626224c45682c0865f03cc66b8387065e0e2c01a84d3222603cc6c5876f092a17f4079803502e64a040e3824905ae0784ae284d3283614dc3bb85b88827012477e8f0b075a2b5a1c5c32f070e03cc0f685fb0677144c00c91bd206e507c277833a865f0e1c079803501ca397c2fd801902f6134c24a86550bae0cbc1c58d1114c634021c5c4d327310e1e0798e5f006a) (q (ReplayFast.packedGroup 6 0x2f5c58f8d15163a488c09d8d0929d251342f681cf1bf6355209dcaf101222c7c5eb802d09a607147798537168217b46aa959d218d035e1aa80031aa5016e022800d014a0d540018c9100ab00b42698e4d2061011600680a506aa562a004c171012a01140ed813b00b6002425087e323ea3ef4a274045808a3ef4004404582e2015426880d702e20cb404a81db0276016c0048505094e1284a27825323b221543fe84930c764be4022831f039201449fb80ac83b700247de80d702e204ec02a818989a2061e39993a500a218ec75f91a9092d015606b832d012a04ec02d84a1262655648cd91fd111a222c005872510323abc02a8e3507262b240c390d882e3003406b83550006016c60a40d780123ef406b416b803a01448bc8f9481af016c02580d708fe016c349800d09420b94607413b801a016c64040d78276002202dc009001a016c05240798d8e264202dc4d3005a141493183550006113c4cf805b1f7a134c016850524c6267c03c84a129d614fc67e407995e2134c016850524c614dc989888f0fc2267c25094eb1b7a343a02dc35500061854253853f1a1652349824055865a025428284a1262655648cd91fd1126000402d88ad2862498c38586190c2e18fc29388ba801305c403c80d7001a05a41aa800317ee301c55f800917fe01545fe85050d264ebc449888b180622b4757850b092e3afc1dc863b00a243340b5417180f2015406b8bfd001a301c250827917f5035e006816906aa000c03c80550a0a1284049803301ae0be43258d372686417c26887ef0fce210c4568eaf258e1a5c2cf8171065a016471a8363042a2b320b8c505181e17cc60d8c13077a41449d240d7801a01e464040a3a6360744140407980aa141400684d3014a267c9898355111a000c3f4886d19220d54001802d09a651248268d372a8e452c17981a31ece34bc14c8d0a80af0d540018c1480ab012c0068055180a1414250803300ae4d0c82f87ef0fce23144ea4057801a320202ac3550006134c016899f262622343f4850500aa015c2b58c8880af4d0c8e2904c80ab134c989888d09420d54001802d133e1fa402a850524c614dc22784a716b64c1202ac05526864cbc8264055992653ac645400d803201e400680a2804b1d6c02a400d8312015c30280d706aa1414006817101d23f748a88017004a070c39984d10a3a498c446888b0a7e20647578c1f1816181c60e418980ae56ac00d8017064a142c06b835509fe00642af84cf02ff0b9c580417181ae015c0aec35503b50566268873300db0c4403640d78146015c06b84d1257a1ccc00b805129461814282800d185200dc2508c151faa30ea06bc0570096141406b81590bde146c446888b10323abc3028505001a2e0c605860729a9056602b813b9fce05d202bc019001a015c64140d7801a312202bc00d180a141402b800d00f700ccade8c4880f30034641405780320034641805702d201ec051807909a20d5400c830f0e6601b632d801f00da0bbc8ac93f280f300cc98994af111a0bd43f48033001a54ec03c9261186101ee03d80a3801a31e203dd43d02d24c4c44687e9006652bc17a800d012201e632d93470275015e0068c0480ab196c94b400d81ae02941aa800d00aa01e418a8fdd0036011430282f309a600643338057057207a468691070cb63ef4177886b0146132a03cc0a50a0a134c0169263133e015429f9575014a267c02a80d71921015e2698d311b0a3254883405580aa029402b8efb0c0a0d54269801903b60c0a02bc01900aa035c67b4055814a1414227861506aa0d4c282844f0c2a035c333819300aa0574269802d0a0a498c29f8ca680ab134c016850524c614fc06b8ca709a60294016850524c614e4989888f0fc2224c4568843111a206400682f301ae0d540b880eb0fb23b9c19381cf02f6331c8ca82d700f201ec1b2800b00ae01540ac8477042e4d3448e81c108e6250c2ab88a115e6209a0b8c4d3005a14149318537038e514c33381930cb6230479e817102520eaca528f65079e0f720aec06928a6104a006c00d02fe035c052835509a600640c480e919ee454430281c302ba32548838d75250e35920c4c0d7014a134c00c83150c0a2cf46a98c9503d2441c15c8d8482ff029428284d3005a498c4cf800d01ae14fcaba8c9082bb0064333847917063432006c15d001a143c06b80a506aa134c00c817f19ee0c9430284ff21da0c0c404910710d63aaca0f841105ce3dd20bfc0a5001a035c1aa844f0c2a0d4c18a415d801a035c77d8314801b0294282844f0c2a035c1aa8667061e00341a984d3014a4c4c44988ad10862234282802d24c6113c29c870706aa128407587d911fe0c9c1b082b9160e079a006c20b09a64c4c44787e11126210c446882b0a0a00b4931844f0cce064c29f800d0a7214fc77d865b061e1c1c29b861528a612840c4817f031e05720c4c30f1e7a196c460945324463bec0fa8ca682bb2bf457c956f195d003615c8fd700f60d9c006805507d205741d2826c82ff14fc64e41378616478477e91291e163cf42338c5681af0264052835509a6006406b80e5026e05fc17982f503fa444c0c441fd89a6141c96c81e911160d5ca1c41899a1a34c4a4b865b0aed05fe269802d2a6200646a9413789a64c4c44687e92452551c2699313111a1fa48268505005a) (ReplayFast.packedGroup 6 0x6247394083808a011c27e84db0976075409d4045801a199c09e804500ae0024ad783e51126222c456800d0c96141400486971c162e9c2f78fbd1baa025c0d49057043e115c44c407980d201e202bc0091cf501160068667001200d41aa813d00d21b1c16b919500b618d448580d1148608b42f78a3b06fe18ec73d850504f20f944498045115a157c399808300ae186c6df413d8a1e01a402384fd09b6474c28c90290cf101ee03d8a5082771f3c266932b0a6e3a7c30a8009006a0d5400680e91dc63bbc17981a3027645a491688bf1d5e42042f78d208277003470f85ef1fdd04d615c93c508ea00ac28380532096356459c40a581a24862006c0a5001a3202095c009025600d2052c193001a029463c412b9832302452e8c5a814b0ccc052410d8a3e4d4c06cc507183102960048c6a80f7462c52a405589b64c642ae90a709f601a4287812b09750036004803506aa0034052807b00aa035e1848ee30f9e03a202ac0551d22003403d804709fa015426d93a51d3e131c25c40a5801a0294184807b1dc603448128009006a0d547de8544814b0154006852300f7002402a8e7880af00242bf858d0ae628cc4da8a3702a2054c2928557112e150a02ac00d001200d41aa80550412002401a835500ae011c7ee4057801200d41aa801900da015c7198fdd00362c041938d3b00a61fcc03cc0090899015e004803500320d54188806d09fe142c2af84cf055205fa02ac00d28a63bec28780190326002401a835500aa06542a24055801200d41aa805528a610642878bb31f7a2a541a940558012057401a400d801a33d40068e91001a015c0138055032635440b085072b7a388a02dc355232a156202bc00d001200d41aa8057069a46f47484057801200d400683550d8e01a4a29802700aa064c02d828701fa17b4872851f168622343f48f931c82155402b405ba372015202bc1b529521aaa02ac00d001239e2006c009006a064c1aa8019001a02bc0728055029a0b5c306919508d6024202ac00919c2002401a801900a602bc1aa80271cf63afc19687f5122e1fa4048809b23c23bf41458415292e3cd2006c193001a01541998d4a80ab196c287945309f60064004803506aa0c3c26a805501d6046406c876f206a1a3a02ac30f1e7a196c287913300322ca4953864711cd00360c9800d00970024670400d801a01160048e72801b0064004800d1cf6009c0048d3d0a0a002401a806926664704a5792390d5500360138009006a00641aa80e501d6514c03491c11cf64c4ca57888d0fd2026ca9d800d04ca3cd2006c2f5244e2de4ae586aa8013011463c800d009601e402a8507008a00242538c83238231242af805126c230ec0e1816b2b263abc092888b2845003602d805500ae141c28e888d10da441c025800d06aa4f5403c8045210e30a40df847e80b7015402b805b2492012c03c804518824a1ca38405780ae05d4025805b00aa01147168c49249a4fa4943888d11c230c202bc07902ea0c64025804f00b601540228009001a129c5768c4d27d24a1c5c1888d187e30b443681c3008603dc76880ad18b613bc3eb946f08b2066c09e87308097011463c85f900f6134402b851100b6012c1aa8079001a129c2af8b03156e4e945eb92f70c82488c0a391430b3629b41fc8eed0e763eb4092820522c217b4554407b80ae0154283851d111a21b48838045185217e42af8bd72762016c025924900f207140b98055008a2b9c0488ef30a6e05bc0e7959d206d01e603c8045180a0154283804500f501e603c804518f101e602b805b0a22012c02284a700f2134455b8b030bf2157c39992f7180a2f5c0358683293e488c7c0812480f3012c02a8507008a147444687e92466301202dc00d008a320202bc0450012320a02ac00d008a015c022817502d201540b48175008a0024ac24055a7423052022c0a506aa003402a93d5008a016c03c850709a600b464a84af026a3a4203cc4d300a6141c1aa87d503d24ff428e82b5057a222c75792f920960cac0e78133077e157c06b807880b70294022805b19da0024052800d06aa011402d805519ee4f54029850709a6491c3ea81e927fa1474194832b057a222c757904b039e04cc1df80d78abe37ec102899080ab029402280550012141c269851d11163abc825805325f20c9c0f482bd056a0ae49fe87d50416016c0168c95095e035c086813b1f96458209dd3fd0a0e134c28e888b1d5e412c099805325f21f547f5802d095e1c1c9f8880b1022531445c86d50c3d043628384d30a3a222c757904b00a64be49fe87d50266134c9f8880b17ba531206bc13309a64fc44058b052989016e283802d09a607f48fd4055841602940228c951fd614dc01684d3095e014c283800d06aa002402a8af11a6e491c3ea81e927fa1474194832b057a222c757904b026604341df850709a614744458eaf2096073c9fe814f00a6491c19385f90abe165c7ae916100b637ec1028f1714f5016e7e48cf680ab064c2fc8c951fd614dc253855f00aa3a645eb93b117ca488c80b8597038a010c093812901ea0fe41ee4055992a3fac5ef8be319ea14fc0fe8956808b02940228355001a016c9ea8af106aa000c269809100aa14f4a568c9080b70034052805b06aa000c6a5405b80b6002400680a506aa000c02280d70bf2134ca9d855f2762))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc565805125f23ac483f405b8bd6001c28684db156e00ac0278a230fc61dfc998855f274a0ef400b82830c8213bca7c404b8bd6001c28684db156e2c0c0048035001a00ac1aa866723724c645b393550fc6512c2b1855d0f2a03f40c586a709123dd42a88f648003012c02d800d001200d4015804520be0be428f90e500e2222c7578001000e198403c8af707d602ca03cd595182101c60048035001a011417c888d0fd200ac038405b801200d4006804505f2147c44687e9013e00ac4ee805b09de16ac2d4804f001200d4006804505f2147c44687e9013e4394003802b2812056c56884431881016e0158009006a003417c851f111a1fa404f89dd001200d4006905f005e0be4015940903b1012e0258009006a003402282f90a3e22343f480070056016c038d07f1875016e034876a8097002401a8045000e026402d4007805601e4003850501b1001e03c8083000e01c426d802b001200d4006804b02c1001e04184db00f2001c0228009006a003417c802b0fc6061ca048c0e810700ac575808303ae3132041c009006a0034a05804480f346e4038c009006a0034003802b06aa199ca25879501e5001e015800700e214148dc8c7c80e3001c0048035008a003417c851f00e2223427487e91e8e19d42da809e800f002401a8045001a0be4049802b021a22343f48f47013a027c003807923ea3064283802b001a002401a810d05f2024c44687e9013a001c8fa8c1915ee0c9c04c812b2926215a03cc4e90b6a19d2038c009006a0034022905f005e001c8728093005647d45768aeb18b630b40348554808b0114038802b180901c6004803506aa015e3e7852e8097061c561404589b600ac0068667008a30148128518808b00ac02b8c04805700240158e73001200d4006804b20621f9c7578045005634f494f81cf15ea0cb473d802705f254c42af8dfb23fe0492022c009005639cc038850f00d200340048035009640c43f4888d0fde210c01382f9005601141aa91bd283e470435386af0d6247ec29091ff1f2217ac73e875b100501c6004802b1cf6012c0138009006a003417c802b00f252ba025c02b008a012a02dc355141d00ae072802b0106016c0068009006a40c43f38eaf004e01c48ff81351a96430c57a413589b6143455b84a503162c741a08bf081cb016c0048035001a199c02283550056039404180978d8e11f202dc00d001200d404190310fd61f843f38eaf0fde210c17c804506aa00ac07280710cce024402d8135031614ac3634083808a2c24038816119d900ae0158009006a003404182f9004e40c48fd87ef0fd21394462888d0ce6089c30a8097009a136c25d4097801a002401a90310fd61f843f38eab0a1e01141aa919501223b747c3832700163dd48de835f039e1a446f2402b89a24c64a29850f00d201c40228009006a0d54015804d04aa008c0a58531012e3f3c1a68b03201e0d7c87c81eb045604042a68ef2812f020c0138009006a0d5400686670d8e46e404b402b89a22d9c98c94530a1e01a40388045001200d400683550cce4654048802b01063b741938f75237a4eb49b181eb0276062c36393550b9615742a8413b801a002401a83550cce025e8ff80fc8107011410e4071810601140068009006a01c404b813b198e348c17c84aa827701140048035001a3d8c44687e9206204f4648409780e20114004803506aa03ac00686670fb20d34363845c80e3020c026825d009e01140048035001a199c04b80710276014c09e8cc705f21bf4a8390c31c4904f60228009006a17bca9a814d0af6009c09e413b808a3244013813a80e3020c0268009006a00343338045009e097404b84d106aa03ac1588071027605446638b6f16d60be404e8b3900b2067c71283071efe3e849d28e2f08790546041804d001200d40068667008a013c12e809700e204ec0a6c507008a002401a95bd0bde54d42bd813d9972565467b413b808a002401a800d1922348c17c809d036a56f42f7829c812f13441aa80eb00d2143ca298ee70fb24c645b38ebb055605243e893a906aa025c4a48c571eb225a204bc073123610141fb896881070114004803506aa03ac006866700b61b1c7e782050f2a024401582f7232a0b5c0418097198e02743f38eaf1c363b0c94f4097808a141ca0495350a65020e0228009006a0d540758d230bde0b0c6a54045812e020c0a6850700a604ec0228009001a199c0e4831f1f6e13c409e8d951f7a37542d081ad087d04f60b9813c812f020c0a6813b008a002470595352b2a3752041c0830276053404b8009006a46541aa82d70a0e014c022800d01220bdc015883f27120c9c2688661175207241868fbd139240041758dd5081e008400d81ad048e2b146ca4097801a199c31a8009006a46541aa82d701d2016c4a38205045a17bc04b8944829b04ec04180091a7904f628693cf2bbe0ed400e80211f7618c478d856d25cd04ee09d8083001200d41aa80d7232a024409e802b27121f3c691413d8f9e134474f932b001a199c84f86f70106011475a84d88277002401a83550106082c297408380d2011459780090106382c02290250bde020c0068009006a0d5416b919501220bdc1868a1d1432081404bc5f71ce5020e0229025086a003202bc00d0cce04f2022c0450106015c0048035001a34f4029832d248e) (ReplayFast.packedGroup 6 0x960009341000e000404780e102560036012800d02f2013a012c0390126082c28380af000e0004012809901ce428c8ab95bc804b024c283804f0002011404b800d018a00ec27f86052be6454c0d185ef0a3e22344458fb310da3abc71a81d11ac2418c29f8615004a171a04bc039013901160498001021a473400384c08073024c022809701b6141c01c95bc81b7000402791bb28d5025e02280930a0e2b8c000804f237610e2022c0930a0e036c022809681b7001c000804f23761a2204bc007000247347194093801a386c0038001011e03840be84df00974e8c954800105920b4403184df033a013c33381930032196c182912306de0cd40a38f2121e2158c025930880b707448b5404f809e53f4000404f8002047c45e95ff0002036c057805b0132024c1aa807f009e018c26f9175033a06040b6869500b6024c00080db015e02641aa807f01ce025a06dc05b0126047c91987ef118a141c019905f05f2458418e85b701b5024e00091170002024c166803f000e0bfc477829109be27648fb86f50cc605b49a381008127024c04ed1170001024e02d811f0a0e050c000837922c20244108923f0fd222340499423001a0004031808709a2067474a8e930d7e1434a888b03041a158c3c084871e42299a02dc00d023e031402d800100fe22f42598e1a80b703940489161000e18d404e800101ba00ec45e8e1b1a96141c031819f00b6264c26880891e72160c6d3853f131104ae01f9040823f00340038e72821b001c67040e58752000206cd0f5099d02ce29f811e813b56a4000405b9ea24822004c56907b9001e0038019001a3a4406c8001013a01fc006800900b6386a004c0070166525404e800d01b203941c6800881cb000403f8e0081b300040599077018b003467640b38002018c26e819d013a01fc02780b3000e0314073905b203a03648ba40c58a1a2c84320806309ba067480e804109fa3a7c995862f0a520eccaa280c481b305042008694818b06ac26240b3800e00042868b210c82137404e807f0032010475c90a109fa039a04ec00100c613740ce8007203a219c02080790107158c790823680f30c04207932280b70be4004405584ce46343b48ef4808b00c4ade40358bba3f4a003c045006a013c000804100f2026400383f100aa039a003c05b006a013c0008041010617bc03c8099006a01140068007009e000426e8063033a0a1cade936505e200c40738e410b2236a203cc079006a024e0068e1a80f300d40278001008201e4041c055000200d4020927d07e20114073800d099a14dc2f7851f111a3ecca4194a31bc901e60068035000e000403c907719dd01e60068035000e0a1c2f780450a3e22347d982f100021374073932b0a6e520c7de8de6808b000401a804f008a01c626e84fb204e18a431183f124fa018c0ce822300820c14294804b0df24c242b8876d06da0e041c4874f06790116022805b806a001c7114045808a000476c800d099a00d4027805b221201c4ade80311a5501c600084dd09f6409c3148623221206d4031819d275e53c4ade9371139600c46e181cf1afe2d4407b91670a91016e02280011db200d40038d5100023b6403c804f00c61374038809100621502022c00d000201e46764035800200ae0318df900fd001e015800d099a001c33380350baa147c4468f4705e2039c73186670002137474f86c70c2a19c407e403580560114041800109ba018c03c9175000200d4027805a8107020c7128e550011020e000807919ed011600080790056013c03184dd008a01c68ba803500b70c4c26e8063033a010412a866500e216bc832404580020034027866709ba12640cf804505e6016c038407989ba037474f91c9265501c626e8063033a451c17583352826465c1b6876c80b7137412d939509da4b0a025c2a9228e43d2022c00100c613749168615204e4d6401a84ed0a6e1db486484c906ee0e04530403580c613748014009a7ae1fa444685ef0a3e138c27280088057001c333800109ba018c0ce8ed920ee2d9c31d800d2a021b1c66a8e6300023b642ea851f111a1fa491f80930cce03f43ca85ff112622b47a3804f0c961a6c2de8e011c560c9c2d093d70ce23dd46e582f30c2a07c2003c007001a0d54333802b01ce0bc2015c00d000e13341aa86670002137474f932b0c2a14dc36380fd07de3c0c3af942105e622347af8fb31d51001e00683550cce0004031850f20ee1b1c07e80070a0a48ec70f82f92565001e006866706aa1b1c07e87950bfe0fbc000907700560be48728a6506d20c1c003402b801a000426e8b670c7653ec83b804f00c6067494a851f112622b401a82f7005633c4325869b064e3dd40e78ccd28ea564465b403586aa199c01a836901e500d6000907719e100ae26e8063033a32f447785552b222c52006d1cd00010026000804127ae06d4835400799a250246fe4001801200040158c6a8003000401580070096016c03880c4800f136c000802b000e0034a0180c4801b46e4038400789b600042818007001200d4022800d05f2026401583550cce03ac03c80c5188e01a45b387d910b21a9c07e40798002141c022802b23724cc46078017036a000427284e3001200d4022800d05f255a2000c0010096016c038802b18f101c60038009006a011400682f900560584998953b1586)) (q (ReplayFast.packedGroup 6 0x18c05990b1009502ce0ec8019028202cc025822d026a043c03793d50105064e02182c6826b043c03793d5295a018a087c10f239a04d2087c063015e0974087819300c504d69ea822b0107458404140f1a5ba43040ff40b38282012c059822d027a018c0df802d00a601bc02184a1015e072c18c950d015a13c40bc81d10b4206a42af93b1249a18d48b089c513e223d416c89d113fa0dd41c189e113d20a6c1f38451026a0efc078881a837f018c91781f303f206fc0218355073a157c9d880f7158a04ac1ee40b3809602cc0a3419386b2523436e951a8167018c06e950c80c700640ec822d04ca018c05981410a2207542fc91130abe4ec45eb819283ab00b4029813d222a054c7b3853f229e134451a87eb0c2a458439983a10fc2234c8bf40b382821444031855f276202cc2fc953b17ae064c88388711da614fc0bc85a1035a51342e281cf0ebe37ec09d4193aa7617e42af84d1156e1ccc15a8179244645cc2d081ad0b2a166c53691cf0e760fe409d917f0ebe458494140b38326157c29f802d00a61344399804b027a054c0d991a702f2564c09d80b32396052c45387e1100a21bc03a811320c60c64158941904d1064e8df813c816717c4141408b812a16840e890e6810718d400082d7128d018e0ec822d0116018c1329161229d018e045814703b208b403191cd040e09948b0807f03fa02cc2404079a53607f2031c2752a2214340318f69133a01e400d8082811749341a5814701321434057807f00c63da404581d509be5444581828522e9022e045807f015e018c04c84df22ea2c0ca88850d1ed2064c142408b807e0264057807f01ce018c26f808b056254448ba8b030a1a3da41c3923305f21fbc421836104de0a121c3d51100fe02bc031809909be45d4581850d1ed22e54142c285232d0d2e0a3850d00c63da413a803f2a22158c2be82858cc20d2c1428f8286630bd419892ae86cb02bc1b24381802e0074351917286ff01fc0f8437185f6493406d436f8d5605f21b5d56309f10da6402917086b319846e2839b12690b1e0e5955a850711ec3af88a4816302bc058427d81da0d62107c17d04fa0a0c10e81d700b2551a0bdc18b04f205f413e8283058e0872087c0e9295a031204fc1b1005e0cb428482f90b0e2ad404f87eb001605ec402810f07220b1a04fc8cb11a222b43f4884524de083c04f4367835206d41364365809a18b432e435f865a1aac41b435d864e073c18140b18602105492e81c109ee2e8c177801b060203dc92e87d30d32070420a84f70b520cd447893ed05de0f6c058421983620b020a2c31b028901c61aa821900e10d5e177887505d10b2682282ff05910d4e30e867081733aac9be80b8868347e43fa920a86773ef40a843339f7a0b1216ad36905a900c60188e3e865f51942c8432b84b2451a194c5a9266d0c8e27d9034863b14fc1ae43178e961dca0cfc101031a08ac01788c728ce067a18ac1af06d62de2189c5ab2ba10c0ea4484f727090bde2508509012a192c17b418d8202039415f827b045502e67578eab017256c40c642f790fe475a178d10521010bae8ca883a85cf07640a1822c85cb169c18b42cb87ae191c93842c98cc609547d4405f91de478420d805e8003000480c42c580024f2a161c001212d09d6000827485830004a5a415f8002057a15fc00115b10af60008e8c856f000474442b580022f02156c00116990aae0008ce8854f0004673429d80022ee214cc00117750a460008e16851f00045e5428d80022cc2145c001178d0a1e0008b7c850700045af428180022e0213ec00116c509e60008cc284db000465a426b800233aa132c0011b3d09360008bc8849300045de423780022d9211ac0010be908b60008e86845700046394227800238ea111c0011d01087e0008e8e843b000470a42178002368210ac0011cb5084600084d6841b0004727420980023972103c00119c507f60008e1083e3000463741eb8002319a0f4c0011739079e0008ba083c7000473741db800239aa0ecc0011cd9075e0008e0683ab00045cf41c3800236720d5c0011b45067e0008c24833b0004651419b800236920cac0011665062e0008d6c831300046c3418780023a0a0c0c00118e905fe0008e5682fb00046ff4179800237720bac0011c3105c60008dd082df00046af416d8002377a0b5c0011bc105a60008dc082bb00046ed415b8002378a0a8c001186d05360008dc88297000472c4147800231c20a0c0011cfd04f60008e1282770004745413580022efa095c0011789047e0008c76821b000462241018002317a072c00115b903860008e3081b7000471b40c58002314a04ec0011be9025e0008d7c8127000471e408f80022dfa03dc00119b9013e0008cd280970004672404580023412003cd470003013c00c8001004a1414022811f006656f400091cd000e0d5403f8e1a800f0004003800d9db2445a003c07b008a00340038d35166e1344025800d008a00cc28284a28097012c000407b801a001c00082b71a79012e070817d009501160278001018a220c000800d2bfd00ee165949680470bbc87080228073078c03d4025a39a3a4a006c0250a0e047c571800d009e0314191804f001a455401c8001007e02bc00c91e11dfa0954214828b051900e601c80250a0e2b8c08f40398002013c8dd88610019) (q (ReplayFast.packedGroup 6 0x192c17d861d0ce5015602a814b00a601c43f38eaf000a06fa038c05500563e4c7b3836e80ab015402dc03503b10156015813d00a63d9c3f38eaf1d56139c02a800500b60adc2848fe920960c9c0e7830305fa05b202dc15300a600bc7b387eb0fc201d440281b1015e01841aa82b3229e12a41f0811280ab1284029802b005e025402a82fb15f648f430e87ef0fce1fac41787e1100a04f40d8815300ea041c12f4055805604f400282b702a6014c0178f670fd61f8403a82b10fce3abc75584e7036202bc03084d106aa18f4015809900de038c28487791fd20c9c04882ff1f8e0e1422f926b09160ab4a9e929a806b024c04680352212051a01ac093011a00140158099015e00d408683f100e2039a01ac035005e024c0f984e1011a010494685370cb606c40058051000a00ac0818099015e489c09787eb100a0c3c02a8111269e0b540a7876d06da022201ac02b027a023401a850900b6024c0158103013205ac02a405b836200bc02d416b811a0c3c32d80350a124d3c1939381016901561878b5d039a0544156882104ce1da420b8346806b024c046800500560a44145824d03022084097816b030e46348d9803500a9024e002802b005e014c0bd818d035206c40a981d50126082415c833083ab05ec0a5802b02f606a40a9818d00a600bc75f87f70fc2465403a41a9800a0a440be850906bd06360bd808d000a0d920bdc02b027a236400282b70a123fa48258327039e0d5431e802b013202bc03780e3011a00bc0db92650fce1fac3f68eab0fc23ed415d865b060a448c1c4832b0036096c204838f21a24154360817b046e07546dc417ba246096c00d830506aa18f40298153135a01d426882b1251a0e1423a82210bd617c41cc90ad02b606a486d408d811a08b204fc005057a4204300408d800a0adc04f810f24ca1fac3f087e71d5e192c284808d15c205ec0fc8327031907e67f480b503e70cfc0f8418d8a120c0c0e7904b028d05ee0158099015e038c002802f02a20c040298fe902a60c9c03a82b1185d0236057802b013249943f38eaf0fe2038c28481b7020607cc0e68db911f6023204fc02b020602640bd818d00de027c0a5418da4ca1f9c757802f031a42040a541f3821a1de41ae8fe883a70c9c181409fa4ca1f9c75787ef10860cb471a933505f2027c3a1836282c30cd4a08402b800a0adc01581d3065a18f40b0814083ab13ec0d4853b0df100ae0ec81d303aa058c19683270056014c0178095094249940a587e7060a448c32d82510f9a03bc9a7817883ab00ac029802f000a08b417382b7156a052a0e9c02b02c614249c08fe8837f3afc15b41a98dbe1bbc20f8294834f12841294149882a532c593402b8292051c01581d882c7001415b4149828e01fc1aa863d029212140a0414989a21ef207bc0f7066e0c1493392cd28ae3cf421081910036417209bc279054e065c155412da8a6143c93392cd28ae11a410183c702920aa43884125836e458a031c1b300c5047e216901b0399046e32d830f13ae0b7c0e64023861e008a004c0490826019409b4005801200140a082b502c102ce03f88671c91020e4978441134501de03f814680af15741944005827a046c041805700320504004800502da08540e881a70abe550c19c8217104a474cab984ef24a2087a002c11b00ae02bc0a08009000a4cd409d93310abe005c00f8076800b015c08d8083028200240a681d1034e02cc0c4800523a64ab4734411b827a006411681410106015c0a5933507be04ea02bc083021e002402580af00ad043e8e6814081e30ab44878194800b16840da85f10ebe542445588a3000a3aac7b640b3805e2074271833f22d5020e004814104c24cc2035c15308f63fe2031c1a902dd00260ec8019045a02cc031806b0282006407885f90abe2f5c9d891cd243a05cc04c814311d6020c02482dd029648cc0bc87eb025606bc437810f09a250d4a0d91890c2a14dc158930f1de6046c1d68008821f473402482dd07021cca078d1cd028d01de0788dfa80d7076409a80b3037e02bc031806b00ee13440308163023e1f9c0a58eab05f2051c0bc89b7029e04f40da941b0a6e09f47b6407780d606fc05780b30132038c00c80330a1a018c55b8b030a02050461993a50e66190400e8017003e0144ab581d5023e020c3f582dd0fc21be42a78e21076e074c0a78eeb025a043c102807705264dd421b812524d21c3c3d241d5986600cc1aa8087073a54dc37c87ed0a9e3b4c0e9812502f2524409e41d38e6e164a035c0b3015e01ac2688061029604f499a813b07be0502035c0190166026403185010a1a2adc58181410b4e157c14b93a50e66564c356801700d617a40fc81d3051e0e7499a8b6083a730cc07b917d07ba45ec1d741c59246235c49841bf83b206fc8e681d2837f018c05981bf214602bc04c80e6837f199c26f806313b2428c8e680b306aa0b44166837706f2091c31a9161037e106c99141bf815e080403c83711415043e080810f04550686949954682c72354048411f80664d0c0d0410f821a4cd408f40b381660504087804b03b20064116816300fe0064000863505ae45842b2814a82c7018c0b981c5076a2b3c2fc80191f6e0ec40b1831f23d65204aef84ef09e23e340108fbb1dda3c6c377827f054219f417092a30ee504d600c822c821f) (ReplayFast.packedGroup 6 0x128422a91f908c2232c385877500b2073c01d807880c300d494281930c0a05740b88015239a4f5202dc03502c618147de9285042a053410684a1001605f400a817e8017168432585090682094c005881f1ed901460028222806b00d4028805b000a07f202dc03500b60054111405b83923ef40a584ff064a3d7c00a81c3058a058c284809506fe05740ed9081035a47a43fa40519f7a00d4002820b02c6052c03c8e350fea20640e18035000a082c03c82c5034a057201ac061239a052c01a805b00da014402a406d829600d402d8163015e3ef41628079040223f42304061829600d402d81631ad6192c1968509021a014c19d405b82c635ac02cc01506fd00d60a5803500fe3ef40b1805902d2054400a8273058a11540b8405982c6168402c8273002a07c422a81da80b3005406d403580aa058c325814b065a142404a81850b420144029818b013a06b4077831f1dc6075c01a84a1006e14fc22a88cb09d61c2c31c84b51da6044408a90c52aae171409983e30f32057a028c1630c960cb428480af01d201440c5805380b2003c009c013230101460b1864b0a124d04045800f121d00b67f885c30df10016116816300c2181413280610a123ef4029802d000a016c02880710b4207440d284b50ff202dc1938b0104b609648e3405b8a12243c02acfbd02f100b601691cd0219014e0308fbd0c0a0c4428484ff005a0254037805300b6062c6dc85a1035a0154a0a8ee31602075c19391e9211d015601680610c0a062c7de8db9035a168411b865b06222b7c27f8005012a02bc074832b217e4f7c02a832706ea01b405a8ecb067a05142f587f51dfe20648f490c503ae073c8d8855b0bc5015602a8b0080db18140c58fbd1b7206b42d084ff064e0dd405a833d0fea1d6c9ec405b80a601bc0308fbd0c0a196c1888adf0a1213fc01680af01e2018c02d80e927be01b40b7819b0b4207448c085f1017242f407688a308120bbc176825b06ea3b2c19e81450eb61c542e3916d0df101b60298509121e05e202dcfbd0c0a196c18884ff282a3b8c0558b0105de0c9c20480b5129e1fd430a881910da4e1c0b7906302e101660e891f907e900d60eb8db9094247e2016c02b0096005600a814b006a016c00a839d000a17e401682ad01be072424883190156092c12784f103de0cac9114035a10a099402d85f90a7e00dc0d680ef01be0724248824b049e073c0a78816805b037c0f281bb00b2210401a87550bc9005600282b700ee0d5400280af002a13449d2863b022e05641164015802a01dc02d835500fe001403a401580ee42043fd88ad0fea21b403e832d0a12016c01680532a76157c2858355094217e40028095015e14fc883906309a24e94399863b022e022442b864900da05b407781ad002a04548488263044d0226274859f26f21a8203bc35500ed01d601684a1056e0d54057850921020bac3fa8265243a2ec40bc822d0c9647e202dc1d90056016c0259083016602bc06b807502c602446b5814a80eb0184ad6822c80c300ac025405b83b202cc0a3405981be12742a5403583764a3c7ed402b8056099401a803e8077142c157403582c61424029802700b200ec0da916b039e050401a958102f1016601a8141243a05e201dc0351b7202c401d403582c614240138b790fce3abc7f48327007600d434981410cb60c14195912300ab007c12d91c68077052c013803502c614243498141015e0d54196908105e220dc3fa87e916f248a4355921d007605a201ac0590282058c02a8035004e014c55a90810fea1fa49148b791c4648746f64035806a052a02cc0350056362c02a802702c6014c0158ab51b5d015601a8163021e01640804035806a00fe0878146806b08b402d803f028605042fc817300aa153497583550c7a00d202ac141243a082c0b1864b004e1424349817103d2079c5bc83150fce1fa42048eaf00c23fa426883270a16157c7e88054807f058c3258509005601d40c582c124522b843bc87e7007e05ba03ac163004e01d4a9b87e71d5e05e4237813c80eb4f040a04061804e014c01587df0fea218a02bc54700ad017e1cf818e80b700ac13240358a9a05cc2968301038e0ed401080f901ea04a47f89417075600d202cc355057e0394115819f00b248fc0624055a36e132201fc1cf1d5e074c7f4403586560f72015c03f02c600ac0578355006a00140818055041e02243f38eaf05aa01d202ac055006a018401f816300b60bd401781b101421f9c75780750fde23141aa8005020602bc76082d5013d016e02d8163007e0d5401a8005005600bc08180af01c202741408287014609ec0b482d5044d016e015803f006a016c3fa87e900be0226aa381d680bf236402dc07502c600fc75f805100aa00d4017805b01120a7412481f10532017c13d94fc80eb058c01f8e351d7e014402a8035005601e402dd1cd256207aa01fc005056e00fc015813c807f016c01f805500ea4734080831b0cb64ac400f934500aa04bc038407580aa043c0f8407196da0542030d60503d500fe01a81d900aa3d9c3f788c50fd600fc03a8071001620140d8802f015e453c30c808d00c2052a046c4a90422044408a887902aa3c42044d273057d01d602a8600807f015430085091ece1f9c75780b50fde231402a803500e20c9c0a3814b012200fc16682c880e3)))) (q (q (ReplayFast.packedGroup 6 0x15c7ce8147014a14dc28985e10b3e4a2c12e87950416013c0a68027035e026c3f587ed100a3b4c90f85c5046a22bc425800f031203bc088811502ae1c1202bc5fb03da144c2f085e30f06168c2d28f5d215a4dcc0328067003e005c05e830705de0e6c33e94bf04e24d9c83291ce80ab0814a3d8a0080a704941614025804a1e9c3d08a4e808b514c3118edf0596191c3768f7507a20c8c1014033806601fa021c50f000d00f62898006800b001c27f800501a60c9401e9325006a196432b812b165a436a01ecb2d007a144c0a0403d808a00f4021404580321bac26a8140807b00f40a04043825646c201ec5132b3500de5248a450f2e291a01ac2e30d15001627f80071df61814002813c80673b640034025945e1e6451640238e2e0c5a006c6f526750016003800d1f7a05040ec800d000a008c001801b832e08b2002c1d9003600dc00240238a260b9200dc1d9001a008c00d8025028d006e00d80331be5008e0c281d90032001c0018343006a3dd2006c1d9001a001c01180378356006445e8014804705e40118147221a3184287806910023aac86281cf019a00cc00c8343000500ce2688054804714fc0bc8063117a00644418037055500360bc82650046051c0ec80630d26003429b8033006f00dc2d0925f103a4a943f5821306d100ce0ec8023028e001c45e88830095008e0ec802318c2134400392bd0281008e0ec806f002a00160028044803700146a9401180220034003801900350086054813a803722f40ec400d80220764003802100a622f4011800d000e3b6403f81cd0cb608cc18782df01b50036021800d05ea001c76c807f00a6008401181cd003622f4019830f007a254c29f8264807b001c45e8ed900fe196c18791d105be167c492875b0ede0e642154033801a00840d18043000e3b6403f802300ae07f2011c007117a0c3c79e801b1db205dc0fa8021038200f402180330346003402e925f0fde1f9c421882f1d56137c78382b100b205a42d080232c024c8202cc30f05ea01649f9832706c1016612891992641006e00388bd061e00840d18043001a001c76c861500fe44fc268914f117a014c02e801b05ea016404b865b0465006e0218615000e3b6403f8021034644fc268914f117a014c02e805b039a0a340ca84150cb608cc79e88c105de025c8cb82510036102a02dc0070042068c0218615227e134402e80599e0e509c5b3404380a6012a010c053009600440ec80071db201fc01080510086003400388bd0cb60c3c0bc95cf268e2cac05f8929123e14fc17a8096808700840068053000e3b6403f81851932010c45e91cd00b21aac0c5830f229901660d087e70fd61fb475588051da60c740e14057800e22f40298ed900fe1aac0c5853f0235008600881d900a6012c0038177025222f48b7802122ee017401e8f7b02ca015c1d580590b4200cc00388bd00ba00f476c807f2a6e1f9c75580238cb6008a02cc2ad0cb6404c213400d801a001a02bc0071db201fc3dc947f00a1015695e818680a7001c02188831179010e0ec8011800e010ca4a801080a306dc16040438082001c27084b909e213b40088051008213849a3804280a3138419781770e5e1ca42cc4043800e017433c4011a52201040088f5b09c24a343088043000e3b64363807f01e61e541cc85ff2726077a021c00700ba4cc2008c04b09c2001c76c807f027a024402084bd0c2a001c02e8ed900224cc40bf4011800e52840e7803505ea001c02e92e12a86004441682b11e0e099201dc2190366067201ac14103ee05e2003c005000d005600a8147006a09940a5800300320264075803b03421f9c755804305720bd418790ee8087006401d809d003200ec18781b5011e514c02f80690a1e031c0e7847302d2133c83882a908120d5a01dc50f00d203241a29453061609540248b2d2bd6002423980d8806b005413280030c0a012a00ac03504ca01a4a2983550c7a0cdc09a822d259a499c182825904b6471c00a812c806b099401d80350fda497c7f3804a80773f9c01d82792a1e0d9a01dd50f0f7100d67698141094e3f9c3338501006a5634aae859f0276402c09e40358cce0d3c09b402d832e0ada015c1fd032e061a00ac05701ee107c2a7802c8027007c89a400f8bee07b40b992b88017169488f40058056012c00580352b4e0012005c0510026005406d80150666002c01a800501be543418c81c9248213c4276800f02c6192c1aa863d0a12025442982f7117e21ac29f83531da2066c26881610656126c1144015802a0012009c0352b660012007c4a1001700d40029083002a076a002c13d001e058c02a800b0009003e00781c31f7a01e416281630a12004c6dc90c5096a207c3fc803b2096043201dc03502c646ec8cf821d034e075a009cfbd00f20b1401a816302ba431425a881f0ff211bc0f891bb233e088c0d381da801f00d4021860503960c64a86959f015a037427784f1027a003c7de83550c7a058c2848051001605a40b88151055a0574195816122f6004c29b91d710e621ac4628eaf06a6412c87e815a8027049c09480f52691003e02181cb006a0c6405684f104ee5432005c00b001e1424009800a806b3ef401a860500a200d402181cb061a02b4277928502c6016c19685090c960184029803b03b600540eb403b80b6058c2d085090c96) (q (ReplayFast.packedGroup 6 0x54c78e85a100be09b2027c093040e4cd40fe402980fe00343af8017012600ac0198029040e013c0c3402b8056007c05f404583460114029407f802e3b8c0124017802e01fc0028eef004901fe03f8017010724bc3ca809e80ff005c029807f00f206cc13c804580f61054af3804480ff014c187803f05e606dc7c980e90fde1d7c462866d016e1054009406b8be201aa00bc30f002d01f604b807e802f005c2168013802602fa00bc795007e00940d18035086e005c06c4045817601ec279807c802f005c3ad8082802f480c00087a5002e0384497401781261e542ff858b0b02163c00b835b008a025c3ca90792b12020a00bc40327b612f425b85e7002e13b4046809d0165038600680e081b325dc04187a71329034e069805281631d7c1534021801a13bc27680d300a627ac0108097015e02c442780128043003401084fb0126036452b820705f2088a06cc4ef01a6014c4f5800d004213ec06c8441085a25dc00684f109da089411d810720f23f7c051402180421402087c3c907aa0252083c1071a521e9c3d08abc821b292451d87a10849041e6948a930f322a42082c95f0f3a1e843cc895b12a21c344ae410388e2213c056400fa32a003a080c2a1011d032e06580948023032c00840fd87820f2c04a40f987f6023a07bca7511ae2a3a07ac2a50806023a079c0ab007d01be0378182815701bc055408f80de023a046c06f0119022e037808a810b02140a340818102051a019c033028d01060208146811302240a3407380e6051a02dc79500b503ae075809281e301ec0a440538002014a005c03d001503be03d831281db000413240e98002085a072c001038502de00081aa80f300040ce40558002066a021c001031500560328043099d00461fd809480134c1c83c807e8003002400080038006018c0ec40098002000c0ec80110002002407480ab016e03743ca809701c5002600081b90049000600090a703b2040c00a803e8003429c0e3800901ca17f401980550002022c3b785b880ab4a040724009801a006403c800900a901e6090811d00ca19bc03c400981d20024025407980ca010c9e64009825614dc15a80ed006601e40ec84b10c2a00240008033011617f4187876f139228642dd8a1e80f317f40b9800d00320bcc24a92b90ede041403a80791e7e1f12076c17324fd03ae355827881d30014001928503b10056037801481cf00cc37d814681cb003402ac09f0041009600181d880231534008400f804a173a003c00f000d006e00d80548027004c003405980b2001a00ac015000d038e00d80f28013002400340e1823e001a06fc01b1e55037600d811881b3006c07e40d786a2001a000c01b00010356460800681a70e5c00340d1803620f2067d021000d033600d8f4481974c9c00340c980361b2a063c13f000d03161d180068187478c00340c19ae6001a001c0070036000a05fce0f000d02f681280068177514400340b99f12001a05bc7d9000d02d69e3800681674d8c00340b1a1f2001a057c869000d02b647680068157006c07540a59d46001a051c0cd000d019e033800681431454003409f8036081204ec345000d025e1a68006812b006c24f40938036052a048c349000d023e00d82da811b006c169408b80360b5a044c0d5000d021e068800680ff032c003407d818e001a03dc1e1000d01e605d800680ef02fc00340758182001a039c0cf000d01a6061800680cb01a40034045923225cc039893e806b006c362402d80360f141e8849e80574024003401b800e412409e802b0032006c15b402b805a01940a0401b8d2601d400d800709b62d9c015844b08e615748dc850f02560d5431e84fb06f644cc022836b0d0e0df4492401b800e00d404c801a80eb001c01a8099032e08b434983550c7a01d4003802b025901864958061122901d60038513006a076495e941f09a2021c11680072a92019600380650d7e006401a802b1db2051c1168179027a04ec2d0875f0be20eea032c661133a001c1a18019006a026400f8ea326621404003851309f2176483e4035806a012a015ce2d006a001c032802b28b204da015ce2d005501c6003857f1c9500ae0038fed000e434c04c802b28b2001a036d12d00da1e9c3d18a8e80db2a443d48ab88057001c015822280cb434c003402d806a08b4016800680c746e400340618436249a02fd58f000d0176ac6800680b754ac5c34059a01210bc89a40578e2a12fa01acfe7000d003e00681a306ce3e5c01d400d800e52ec007800d03da00d2027c64b1ec1012602484be806b01a47c4878d0b4a0dca007c1ed0bf23192006c2b50abe07b42fd94bb0a263d742f085e317ce13bc2d28783006a01a47ba91b9099e3b7c00681d90b2e000ca9987b10d0d00365f394bb03da17ec7ba80690a26133c4598643001e3e7416b91b90e6600d48568585001a059c8098489080e048c90940498c26436a01ac1ed0bf6178c3c18513215a56fa007c55f03da17ec85685131eba178427785a50b462f9c00780492606076401a800280930e6c6e2400f8bf607b428985e10b46015c00786e51ef601340248552801f013c0f685fb17ce015c90c8f9d29ce0c9c05285130bc2168c2d284ef1eba4a2c856800f00a600d447591b903c601ec85a855305f21c7c9c182b1279100d619093670069013e0f685fb17ce) (ReplayFast.packedGroup 6 0x1400587950032027c0078095001a3c9403495d90861003e3ca80090642114c0054009801e002400b80a100161e5402c8097003e028c39380508013002403980890129003e01f800f00161e5400b8093002a00d400d83990bfe0254012830d1ebe10ec098401b8012021c0c380db044600c41034015802e00540078083012600243ca809f232a006c12282410476039411f89b513a63c5c0848a24803704340054017801a00f400580090f2a02ac002802509fa011c18b802300ad0056004872b00161e54792800d1dfe0f4c1e583d1078602e400f80ab061a02d2007c0090052022c0198008801700243ca800b001e0fec00a800d011208bc1228239002e006c04680670542028c05284f3188601fc035401b8f2a00540068009010e005c012800f04720914117808900160fec026808f0202019c1ec83cd053e0a9415180a3014a13b427a8c4300d6014c07780ff20ca012200bc01700120054044808b0015005e004800f002a08bc00587950642005c03382a10056028a00bc009001e005404480f9001500563ca800f021e00b400583fb019a03f401f803b0119003e0078005001600243ca809f012a003404480a90116006c27d862d014e0c844d7805a801f005404c8095003a1e5404f80150132002c004800d0112003c00b8053004d00763ca809f002a0094049801d08f6002c0048b87020e4f6c2c585810042179c014c08b0111008604c8025001202ac10e804301d60204a968680802b002c0048021010a00a42bc80f500290086005879500524f6c010804a80531e5404f801d001600245c5806d0bd600a4039808b003602f4332878c805300243ca80b101e6182c0078052803b1e5404f801c80433a7c012401d803a2a443af8093152e088c006821c803b01c4012801d00121e549958a91016200a425e84b70082008405540298002002c004879527b64f845c380290eaa11142238257047617342cc40298f2a4f6c00093e101260ac401483271dba03da014c0a10f2a019403180b30bfd0076005801d00120214548875f01d215fc2c68a85137a042c0a989eb0476087200ec06d0b0a2a4454385b71509006e1e883c3011d005e201873d011e1b7c1e8878e801f01ec00681bd01de0072005c795013e006c004800b0112024c043800d001e1e540d1805300f603bc00e8b87048a005c0609194803b213c3c5878f0332007406b401b8012002c3ca809f001e00a411d8245003500a6005800f001201b411c8e04804f006c11d806c801700fc005802700121e540558029013e28a2014c00501261e5423d821d0ebe027c523400b801e009c3ca800b013e01b2005c00f004e00a40048795012602ac00285ff004a00f42e484fd00ba002c017875517d602e400f8fb9232900a63ca809f170d009e013803f0f2a003c0048093009e02ac00280251ebe011c27e842308663f140568035005217fc1cc8c4303b900a60078795007a465401b84650051009e0048027006701cc04a40278f2a027c0078027007200dc3ca80df07e600cc00440398f2a174a013c79501be0fcc00480270067024c0558fad2329009e3ca8463001e005ca7980df07fa002403a80cd01fa043c01380051f7a009410181fb09fa3fca013c0ab0011003e0048795004e003c1178044801f0024013807701261e540078087044a01ec029809f134d003e03c8009004e01d403b80930f2a009400180950bfe0e6403984fd007200cc184800e80f30064041802700121e540068231260e01e2013c795004e024442780ad0f2a02441448026812b03cc0044027804e0246001800d0107002400280f280d302a401240278f2a009c028c09f015d009e0048795007e009c0288069047601e604f810680d300240438069012600043ca8079134e00d477e830f059d01e63ca8f1705c101a600081a300a603040788a2b05c1014601f80090f2a02ac2ff8005006a041a013c0830012014427984f500d2009c03c806b086e108c176408380121e5412285fe80f313d41878079074e26ba013c0090f2a01fc013804f01a901fe04380d280a30ffc39480090f2a01440138087047201fc02980c5082a033c07d819880ff0ffc3ca8027001208e4068806b0cb60c3c04f8079815213ec346406b8f2a00d44fa8a010f32280a028c72907a60f2c1e8809108be028c00f82e90cfa013e004830d015501161ff80de8077095418380b48067040c206402f805219842e84029aa56002c3c6402787fe025200bc243139d0046063840100dd00263ca80170052004400680270012041400b802700520044017800d0f2a00244af80e5036e247c4aa823d12a21e6c69681bd0589002600c8008805f00a40028011001a081a013c011005200140228027010500260048f25019250ea013c011037a00a4019800d000a024c10382f5004e026c3f38eab01ca057406d8e3920a900ae04f943a802300a4000800501261e5401580eb08f600ec06e803d00be073449380cb00220fcc1ff891d12463c8c498402b8052001400b8795000200ac02f8053211500ae2ff839912a900a603f809300520a9c074802b007e01ac10e402b80520034111402980fe005c049875f005201e417c93350086039c325802b016d00a63af807f002e0004014804f013a03ac13c802f00a23ddc325802b052102763af8093036617c499a803f08f6))) (q (ReplayFast.packedGroup 3 0xfc105800b0156000e002800280170044002800b028200f400a4011801204ec0048011007a0284071401180120094901801501c6003c10580252406000400881cd00fa06440094011804a480c00a80190022005a00cc00117ea003a00bc00f007e24540a980e48023003c01f80930002082c00880c7123a01bc15c873b07ee071200ac009001e00fc0498001041611d406185f700be014c0e6806100de00441fb873b123a248ca678930801f04f40068140801704ec004c009060e003c004800b0f2a005c38c8014802f002400b800f004a013498f4017801e002400587950e2a00563328772801f002400581390012) (q (ReplayFast.packedGroup 2 0x2a001c003028100460078011007d0016002803e8023054c076400b80be07340054005800a00240a0800d013202ac01e800100be014c0e68927002201540ba80cb02a60ff448a40118282003404c80010156017c0e68053001603b40a9813c801700144938141018600340008915091e01ba002c141001e) (ReplayFast.packedGroup 0 0x240008141001a0014007803f0022000c13580f3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37292 : (runProg 6 (evenMask 217) (s37292,get4 s37292 0) p37292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h47 h52 h56 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s37292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,(R Z5188 u56 56),Z772,Z772⟩,⟨(R u91 Z1428 91),Z6721,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2488,(R Z7429 u47 47),Z2488,Z2488⟩⟩,⟨⟨Z179,Z3663,Z179,Z179⟩,⟨Z920,(R Z5689 u56 56),Z920,Z920⟩,⟨(R u94 Z1634 94),(R (R Z6878 u52 52) u116 116),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2793,(R (R Z7809 u47 47) u104 104),Z2793,Z2793⟩⟩,⟨⟨Z455,(R Z3991 u8 8),Z455,Z455⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z6070 u104 104),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R Z1957 u104 104) u110 110),Z7041,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z611 108),(R Z4862 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1246,(R Z6371 u104 104),Z1246,Z1246⟩,⟨(R u108 Z2261 108),(R (R Z7211 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z803 u8 8),Z5333,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1527 94),Z6752,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2565 u52 52),(R Z7482 u47 47),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3724,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z967 91),Z5772,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6907,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2832⟩,⟨⟨Z503,(R Z4754 u8 8),Z503,Z503⟩,⟨(R u94 Z1139 94),Z6162,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7077 u47 47),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4898 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1307,(R Z6539 u104 104),Z1307,Z1307⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7269 u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z821,Z5402,Z821,Z821⟩,⟨(R u94 Z1546 94),Z6779,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u99 Z2632 99),(R Z7558 u47 47),(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z335,Z3811,Z335,Z335⟩,⟨(R Z1013 u52 52),Z5954,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u99 Z1799 99),Z6936,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2900⟩,⟨⟨(R u91 Z548 91),(R Z4789 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1183,Z6233,Z1183,Z1183⟩,⟨(R u46 Z2136 46),Z7135,(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u94 Z703 94),(R Z5038 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1378 91),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7312 u104 104),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z887,(R Z5477 u56 56),Z887,Z887⟩,⟨(R u91 Z1584 91),(R Z6824 u47 47),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7679 u47 47),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z396,Z3861,Z396,Z396⟩,⟨(R u85 Z1070 85),(R Z6010 u47 47),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1859 108),(R (R Z6997 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z591 u44 44),(R Z4815 u8 8),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6318 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2203 108),(R Z7183 u47 47),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u46 Z3175 46)⟩,⟨⟨Z752,Z5109,Z752,Z752⟩,⟨(R u27 Z1396 27),(R (R Z6690 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,(R Z7375 u104 104),Z2430,Z2430⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z776,Z5192,Z776,Z776⟩,⟨Z1447,Z6729,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R Z7448 u47 47),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z189,Z3670,Z189,Z189⟩,⟨Z925,Z5735,Z925,Z925⟩,⟨Z1642,Z6884,Z1642,Z1642⟩,⟨Z2801,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z471,Z4227,Z471,Z471⟩,⟨(R u85 Z1127 85),(R (R Z6086 u52 52) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1974 37),(R (R Z7049 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z639,(R Z4870 u8 8),Z639,Z639⟩,⟨Z1250,(R (R Z6387 u52 52) u116 116),Z1250,Z1250⟩,⟨(R u108 Z2265 108),(R Z7233 u47 47),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3475,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,(R Z5369 u56 56),Z807,Z807⟩,⟨(R u94 Z1532 94),(R (R Z6760 u52 52) u116 116),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2584,Z7486,Z2584,Z2584⟩⟩,⟨⟨(R Z296 u69 69),Z3746,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z977 91),(R Z5839 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1726,Z6914,Z1726,Z1726⟩,Z2841⟩,⟨⟨Z508,(R Z4759 u8 8),Z508,Z508⟩,⟨Z1154,Z6176,Z1154,Z1154⟩,⟨(R u121 Z2093 121),Z7081,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u46 Z675 46),(R Z4902 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u94 Z1344 94),(R (R Z6554 u52 52) u116 116),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2320 101),(R Z7284 u47 47),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z826,(R Z5414 u56 56),Z826,Z826⟩,⟨(R u94 Z1550 94),(R (R Z6789 u52 52) u116 116),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2700,(R (R Z7562 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R Z349 u69 69),Z3818,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1021,Z5965,Z1021,Z1021⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6943,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u91 Z557 91),(R (R Z4795 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1188 85),(R Z6261 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2152,(R Z7150 u104 104),Z2152,Z2152⟩,(R u121 Z3132 121)⟩,⟨⟨(R u94 Z711 94),Z5073,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1382 91),(R Z6624 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,(R Z7335 u104 104),Z2411,Z2411⟩,Z3315⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3620,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z898,(R Z5503 u56 56),Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z6843 u47 47),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2758,(R (R Z7684 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R Z404 u104 104),Z3866,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6018,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R Z7014 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z596,(R Z4831 u8 8),Z596,Z596⟩,⟨Z1228,(R Z6332 u47 47),Z1228,Z1228⟩,⟨(R u99 Z2214 99),Z7190,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u94 Z3193 94)⟩,⟨⟨Z757,Z5142,Z757,Z757⟩,⟨(R u27 Z1400 27),(R (R Z6694 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2434,(R Z7390 u47 47),Z2434,Z2434⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3436,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R Z5294 u56 56),Z783,Z783⟩,⟨(R u94 Z1476 94),Z6734,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2529 121),(R (R Z7463 u47 47) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z193,Z3692,Z193,Z193⟩,⟨Z932,(R Z5748 u56 56),Z932,Z932⟩,⟨(R u94 Z1646 94),(R (R Z6897 u52 52) u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2805,(R (R (R Z7843 u47 47) u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z481,(R Z4657 u56 56),Z481,Z481⟩,⟨(R u85 Z1131 85),Z6094,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1998 101),Z7056,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z647,(R (R Z4879 u8 8) u56 56),Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6473 u47 47),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2269 108),(R Z7249 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z812,Z5383,Z812,Z812⟩,⟨(R u94 Z1536 94),Z6765,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2588 u116 116),(R Z7523 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z989,(R Z5849 u56 56),Z989,Z989⟩,⟨(R Z1737 u38 38),Z6920,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2850⟩,⟨⟨Z512,(R Z4765 u8 8),Z512,Z512⟩,⟨(R Z1170 u21 21),(R Z6202 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),Z7093,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3052⟩,⟨⟨Z682,(R Z4917 u56 56),Z682,Z682⟩,⟨(R u94 Z1350 94),Z6562,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u46 Z2335 46),(R (R Z7288 u52 52) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3295⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z830,Z5424,Z830,Z830⟩,⟨(R u27 Z1558 27),Z6796,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2712 37),(R Z7647 u47 47),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z381,Z3825,Z381,Z381⟩,⟨Z1032,Z5972,Z1032,Z1032⟩,⟨Z1818,Z6957,Z1818,Z1818⟩,(R u57 Z2917 57)⟩,⟨⟨Z570,(R Z4802 u8 8),Z570,Z570⟩,⟨Z1194,(R (R Z6277 u52 52) u116 116),Z1194,Z1194⟩,⟨Z2163,(R (R Z7167 u52 52) u116 116),Z2163,Z2163⟩,(R u121 Z3142 121)⟩,⟨⟨Z726,Z5082,Z726,Z726⟩,⟨(R u91 Z1387 91),(R (R (R Z6674 u47 47) u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2416,(R Z7354 u104 104),Z2416,Z2416⟩,Z3321⟩⟩,⟨⟨⟨Z157,Z3637,Z157,Z157⟩,⟨Z907,Z5508,Z907,Z907⟩,⟨(R u91 Z1598 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7747 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3879,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6034,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R Z7029 u47 47),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z603,(R Z4842 u8 8),Z603,Z603⟩,⟨Z1235,(R (R Z6336 u52 52) u116 116),Z1235,Z1235⟩,⟨(R u108 Z2253 108),(R (R Z7198 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u94 Z3202 94)⟩,⟨⟨Z761,Z5166,Z761,Z761⟩,⟨(R u27 Z1404 27),(R (R Z6698 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2451 46),Z7395,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,Z5320,Z793,Z793⟩,⟨(R u94 Z1483 94),Z6746,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2558,(R Z7467 u104 104),Z2558,Z2558⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨(R u27 Z938 27),Z5752,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1650,Z6901,Z1650,Z1650⟩,⟨(R Z2828 u56 56),(R (R Z7849 u52 52) u116 116),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z486,(R Z4740 u8 8),Z486,Z486⟩,⟨(R u94 Z1135 94),(R Z6138 u104 104),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7066,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z665 u69 69),(R Z4887 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6481,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2273 108),Z7255,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z817,Z5397,Z817,Z817⟩,⟨(R u94 Z1541 94),(R Z6774 u47 47),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2593 u116 116),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z326,Z3780,Z326,Z326⟩,⟨Z1001,(R Z5869 u56 56),Z1001,Z1001⟩,⟨(R Z1760 u97 97),(R (R Z6928 u52 52) u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2858⟩,⟨⟨(R u27 Z531 27),(R Z4784 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1178 85),(R (R Z6219 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u46 Z2122 46),Z7116,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u108 Z3094 108)⟩,⟨⟨Z698,(R Z4962 u56 56),Z698,Z698⟩,⟨Z1357,(R (R Z6610 u47 47) u104 104),Z1357,Z1357⟩,⟨(R u46 Z2342 46),(R (R Z7303 u52 52) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5461,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z6803,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨(R Z1039 u116 116),(R Z5997 u104 104),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6979,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2924 57)⟩,⟨⟨Z582,(R (R Z4809 u8 8) u56 56),Z582,Z582⟩,⟨Z1203,Z6286,Z1203,Z1203⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),Z7173,(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,Z3155⟩,⟨⟨Z735,Z5095,Z735,Z735⟩,⟨(R u91 Z1391 91),(R Z6680 u47 47),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2424,Z7360,Z2424,Z2424⟩,Z3337⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3653,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z911,Z5625,Z911,Z911⟩,⟨Z1615,(R (R (R Z6874 u47 47) u52 52) u116 116),Z1615,Z1615⟩,⟨Z2784,(R (R Z7763 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1111,Z6045,Z1111,Z1111⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z7033 u52 52) u116 116),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 Z607 108),(R Z4856 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1240,Z6362,Z1240,Z1240⟩,⟨(R u108 Z2257 108),Z7203,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3234 u47 47)⟩,⟨⟨Z766,Z5176,Z766,Z766⟩,⟨(R u91 Z1424 91),Z6714,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2468 108),(R (R Z7407 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R Z5189 u56 56),Z773,Z773⟩,⟨(R u91 Z1429 91),(R Z6726 u47 47),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),(R (R Z7430 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z184,Z3665,Z184,Z184⟩,⟨Z921,(R Z5713 u56 56),Z921,Z921⟩,⟨(R u94 Z1635 94),(R (R Z6879 u52 52) u116 116),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2796,(R (R Z7810 u47 47) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z459,(R Z3999 u8 8),Z459,Z459⟩,⟨(R u85 Z1124 85),(R Z6082 u47 47),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1958,Z7043,Z1958,Z1958⟩,(R u57 Z2951 57)⟩,⟨⟨Z612,(R (R Z4864 u8 8) u56 56),Z612,Z612⟩,⟨Z1247,(R Z6382 u47 47),Z1247,Z1247⟩,⟨(R u108 Z2262 108),Z7212,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3247⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3469,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z804,Z5345,Z804,Z804⟩,⟨(R u94 Z1529 94),Z6754,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2573,(R (R Z7483 u52 52) u116 116),Z2573,Z2573⟩⟩,⟨⟨Z287,Z3742,Z287,Z287⟩,⟨(R u91 Z970 91),Z5773,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6909 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2836⟩,⟨⟨Z504,(R Z4755 u8 8),Z504,Z504⟩,⟨Z1140,Z6170,Z1140,Z1140⟩,⟨Z2064,(R (R Z7078 u52 52) u116 116),Z2064,Z2064⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z671,(R (R Z4899 u8 8) u56 56),Z671,Z671⟩,⟨(R Z1329 u30 30),(R Z6550 u47 47),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2313 101),(R Z7270 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z822,(R Z5404 u56 56),Z822,Z822⟩,⟨(R u94 Z1547 94),Z6781,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u99 Z2636 99),(R Z7559 u47 47),(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨Z336,Z3813,Z336,Z336⟩,⟨(R Z1014 u52 52),Z5958,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u99 Z1801 99),(R Z6938 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u91 Z550 91),(R Z4791 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1184,Z6237,Z1184,Z1184⟩,⟨(R Z2141 u44 44),Z7136,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z705 94),(R Z5052 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1379 91),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z7315 u47 47),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3312⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3616,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z892,(R Z5484 u56 56),Z892,Z892⟩,⟨(R u91 Z1585 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7680 u47 47),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z401 u104 104),Z3862,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1072 85),(R (R Z6013 u52 52) u116 116),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1879 37),(R (R Z7011 u47 47) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z592,(R Z4819 u8 8),Z592,Z592⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6319 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z7184 u52 52) u116 116),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R Z3180 u30 30)⟩,⟨⟨Z753,(R Z5111 u56 56),Z753,Z753⟩,⟨(R u27 Z1397 27),(R (R Z6691 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,(R Z7376 u104 104),Z2431,Z2431⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,Z5216,Z777,Z777⟩,⟨(R (R Z1468 u21 21) u30 30),Z6731,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u121 Z2519 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z190,Z3689,Z190,Z190⟩,⟨Z929,Z5736,Z929,Z929⟩,⟨(R u94 Z1643 94),Z6885,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2802,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2802,Z2802⟩⟩,⟨⟨Z472,(R Z4299 u56 56),Z472,Z472⟩,⟨(R u85 Z1128 85),(R (R Z6087 u52 52) u116 116),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7050,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z640,(R (R Z4872 u8 8) u56 56),Z640,Z640⟩,⟨Z1251,(R (R Z6388 u52 52) u116 116),Z1251,Z1251⟩,⟨(R u108 Z2266 108),(R (R Z7234 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z5370,Z808,Z808⟩,⟨(R u94 Z1533 94),Z6761,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2585,(R Z7507 u47 47),Z2585,Z2585⟩⟩,⟨⟨(R Z297 u69 69),Z3749,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z980 91),(R Z5843 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1733 u38 38),Z6916,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2842⟩,⟨⟨Z509,(R Z4761 u8 8),Z509,Z509⟩,⟨Z1156,Z6185,Z1156,Z1156⟩,⟨(R u121 Z2096 121),(R Z7090 u47 47),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z676,(R Z4903 u8 8),Z676,Z676⟩,⟨(R u94 Z1345 94),(R (R Z6555 u52 52) u116 116),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2322 101),(R Z7285 u47 47),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z827,Z5415,Z827,Z827⟩,⟨(R u94 Z1551 94),Z6790,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u37 Z2703 37),(R (R Z7563 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3820,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1026,Z5966,Z1026,Z1026⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6951 u104 104),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u91 Z558 91),(R Z4796 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1189 85),(R Z6262 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2157 108),(R (R (R Z7163 u47 47) u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u94 Z714 94),Z5075,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1383 91),(R Z6626 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,(R Z7338 u47 47),Z2412,Z2412⟩,Z3316⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3632,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z901,(R Z5505 u56 56),Z901,Z901⟩,⟨(R u91 Z1592 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2760,(R (R Z7743 u47 47) u104 104),Z2760,Z2760⟩⟩,⟨⟨(R Z405 u104 104),Z3868,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6022,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7015 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z4834 u8 8) u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1232,(R (R Z6333 u52 52) u116 116),Z1232,Z1232⟩,⟨(R u108 Z2250 108),Z7192,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3195⟩,⟨⟨Z758,(R Z5144 u56 56),Z758,Z758⟩,⟨(R u27 Z1401 27),(R (R Z6695 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R Z7391 u47 47),Z2435,Z2435⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3437,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z784,Z5295,Z784,Z784⟩,⟨(R u94 Z1477 94),(R Z6743 u47 47),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R Z2537 u97 97),(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3694,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z933,(R Z5749 u56 56),Z933,Z933⟩,⟨(R u94 Z1647 94),Z6898,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2806,(R (R (R Z7844 u47 47) u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z482,(R Z4659 u56 56),Z482,Z482⟩,⟨(R u94 Z1132 94),Z6100,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1999 101),Z7058,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z648,(R Z4883 u8 8),Z648,Z648⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6475 u47 47),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2270 108),(R Z7252 u47 47),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3509,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z813,(R Z5386 u56 56),Z813,Z813⟩,⟨(R u94 Z1538 94),Z6767,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2589 u116 116),(R Z7526 u47 47),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3764,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z992,Z5850,Z992,Z992⟩,⟨Z1755,Z6922,Z1755,Z1755⟩,Z2853⟩,⟨⟨(R u27 Z518 27),(R Z4766 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1175 85),(R Z6204 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),(R Z7113 u47 47),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u46 Z684 46),Z4937,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u94 Z1351 94),Z6566,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u46 Z2336 46),Z7290,(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u65 Z859 65),(R Z5427 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R Z6798 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2714 37),(R (R Z7648 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z382,Z3830,Z382,Z382⟩,⟨Z1036,Z5973,Z1036,Z1036⟩,⟨Z1831,(R Z6974 u104 104),Z1831,Z1831⟩,(R u57 Z2918 57)⟩,⟨⟨Z576,(R Z4804 u8 8),Z576,Z576⟩,⟨Z1199,(R (R Z6278 u52 52) u116 116),Z1199,Z1199⟩,⟨(R Z2168 u110 110),(R (R Z7168 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3143 121)⟩,⟨⟨Z727,(R Z5084 u56 56),Z727,Z727⟩,⟨(R u91 Z1388 91),(R (R (R Z6675 u47 47) u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R Z7357 u47 47),Z2418,Z2418⟩,Z3322⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z908,Z5535,Z908,Z908⟩,⟨Z1603,(R Z6860 u104 104),Z1603,Z1603⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7759 u47 47) u52 52) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z429,Z3880,Z429,Z429⟩,⟨Z1095,Z6037,Z1095,Z1095⟩,⟨(R u101 Z1895 101),(R Z7030 u47 47),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u108 Z604 108),(R Z4849 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1236,Z6338,Z1236,Z1236⟩,⟨(R u108 Z2254 108),Z7199,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z763,Z5172,Z763,Z763⟩,⟨(R u91 Z1421 91),(R (R Z6700 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2455,Z7399,Z2455,Z2455⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z5321,Z796,Z796⟩,⟨(R u85 Z1487 85),Z6747,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2559,(R (R (R Z7479 u47 47) u52 52) u116 116),Z2559,Z2559⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3718,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z941 27),(R Z5757 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z6902,Z1651,Z1651⟩,⟨(R Z2829 u56 56),(R (R Z7851 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z491,(R (R Z4747 u8 8) u56 56),Z491,Z491⟩,⟨(R u94 Z1136 94),(R (R Z6153 u52 52) u116 116),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7067,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z666 u69 69),(R Z4888 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6483,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2274 108),Z7256,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z818,(R Z5399 u56 56),Z818,Z818⟩,⟨(R u94 Z1542 94),(R (R Z6775 u52 52) u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2594,(R Z7543 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z331,Z3786,Z331,Z331⟩,⟨Z1003,(R Z5870 u56 56),Z1003,Z1003⟩,⟨(R Z1761 u97 97),Z6931,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2887⟩,⟨⟨(R u91 Z541 91),(R Z4786 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1180,Z6222,Z1180,Z1180⟩,⟨(R u46 Z2124 46),(R Z7132 u47 47),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u108 Z3097 108)⟩,⟨⟨Z699,(R Z4998 u56 56),Z699,Z699⟩,⟨(R u27 Z1365 27),(R (R Z6611 u47 47) u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2345 46),Z7304,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5462,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z6804,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7664 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨(R Z1040 u116 116),(R Z5998 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6981,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z587 u44 44),(R Z4810 u8 8),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1206,Z6293,Z1206,Z1206⟩,⟨(R u108 Z2197 108),Z7176,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158⟩,⟨⟨Z738,(R Z5098 u56 56),Z738,Z738⟩,⟨(R u91 Z1392 91),(R Z6682 u47 47),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R (R Z7372 u47 47) u104 104),Z2427,Z2427⟩,Z3341⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3656,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z913,(R Z5628 u56 56),Z913,Z913⟩,⟨Z1626,(R Z6875 u47 47),Z1626,Z1626⟩,⟨Z2790,(R (R Z7764 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z443 65),(R Z3979 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨(R u101 Z1937 101),Z7034,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z608,(R Z4857 u8 8),Z608,Z608⟩,⟨Z1241,Z6364,Z1241,Z1241⟩,⟨(R u108 Z2258 108),Z7205,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3239⟩,⟨⟨Z768,Z5177,Z768,Z768⟩,⟨(R u91 Z1425 91),Z6715,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,Z7408,Z2471,Z2471⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z5190,Z774,Z774⟩,⟨(R u91 Z1430 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2493 57),Z7431,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z186,Z3666,Z186,Z186⟩,⟨Z922,(R Z5721 u56 56),Z922,Z922⟩,⟨Z1640,(R (R Z6880 u52 52) u116 116),Z1640,Z1640⟩,⟨Z2797,(R (R Z7811 u47 47) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z463,(R Z4039 u8 8),Z463,Z463⟩,⟨(R u85 Z1125 85),(R Z6083 u47 47),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1961 37),(R Z7045 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z618,(R Z4866 u8 8),Z618,Z618⟩,⟨Z1248,(R (R Z6385 u52 52) u116 116),Z1248,Z1248⟩,⟨(R u108 Z2263 108),Z7213,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3251⟩⟩,⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z805,(R Z5348 u56 56),Z805,Z805⟩,⟨(R u94 Z1530 94),(R Z6756 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2574,(R (R Z7484 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u69 69),Z3743,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z971 91),(R Z5784 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6912 u47 47),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2837⟩,⟨⟨Z506,(R Z4756 u8 8),Z506,Z506⟩,⟨(R u94 Z1141 94),Z6172,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u57 Z2067 57),Z7079,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z672,(R (R Z4900 u8 8) u56 56),Z672,Z672⟩,⟨(R Z1330 u30 30),(R Z6552 u47 47),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2316 101),(R Z7271 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z823,(R Z5412 u56 56),Z823,Z823⟩,⟨(R u94 Z1548 94),(R Z6785 u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u99 Z2639 99),(R Z7560 u47 47),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R Z347 u69 69),Z3816,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1016,Z5961,Z1016,Z1016⟩,⟨(R u99 Z1811 99),(R Z6941 u47 47),(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u91 Z554 91),(R Z4792 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1186 85),Z6238,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2145 108),(R (R Z7147 u47 47) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z708,Z5067,Z708,Z708⟩,⟨(R u91 Z1380 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7316 u52 52) u116 116),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,(R Z5490 u56 56),Z894,Z894⟩,⟨(R u91 Z1586 91),Z6827,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7682 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3863,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1073 85),(R (R Z6014 u52 52) u116 116),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1880 37),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z593,(R (R Z4822 u8 8) u56 56),Z593,Z593⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6320 u104 104),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u99 Z2207 99),Z7186,(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3186⟩,⟨⟨Z754,(R Z5123 u56 56),Z754,Z754⟩,⟨(R u27 Z1398 27),(R (R Z6692 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,(R (R (R Z7388 u47 47) u52 52) u116 116),Z2432,Z2432⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z778,Z5251,Z778,Z778⟩,⟨(R (R Z1469 u21 21) u30 30),Z6732,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u121 Z2523 121),Z7451,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z191,Z3690,Z191,Z191⟩,⟨Z930,Z5737,Z930,Z930⟩,⟨(R u94 Z1644 94),Z6887,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2803,(R Z7815 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z475,Z4335,Z475,Z475⟩,⟨(R u94 (R u85 Z1129 85) 94),(R (R Z6088 u52 52) u116 116),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7051,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z642,(R Z4874 u8 8),Z642,Z642⟩,⟨Z1253,Z6390,Z1253,Z1253⟩,⟨(R u108 Z2267 108),Z7235,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z5371,Z809,Z809⟩,⟨(R u94 Z1534 94),Z6762,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2586,(R (R Z7508 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z982 91),(R Z5847 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),Z6917,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2843⟩,⟨⟨Z510,(R Z4762 u8 8),Z510,Z510⟩,⟨Z1158,Z6194,Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u46 Z678 46),Z4906,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1347,(R (R Z6556 u52 52) u116 116),Z1347,Z1347⟩,⟨(R Z2325 u110 110),(R Z7286 u47 47),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z828,Z5416,Z828,Z828⟩,⟨(R u94 Z1552 94),Z6791,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u37 Z2706 37),Z7564,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3823,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1027,Z5969,Z1027,Z1027⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6954 u47 47),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z560,(R Z4797 u8 8),Z560,Z560⟩,⟨(R u85 Z1190 85),(R Z6264 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2158 108),(R Z7165 u47 47),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z719 u110 110),Z5079,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1384 91),(R Z6628 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R (R Z7339 u52 52) u116 116),Z2414,Z2414⟩,Z3317⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3633,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z904,Z5506,Z904,Z904⟩,⟨(R u91 Z1596 91),Z6846,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2762,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2762,Z2762⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6024,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1889 101),(R (R (R Z7027 u47 47) u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u108 Z600 108),(R Z4835 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1233,(R (R Z6334 u52 52) u116 116),Z1233,Z1233⟩,⟨(R u108 Z2251 108),(R Z7194 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u94 Z3197 94)⟩,⟨⟨Z759,(R Z5153 u56 56),Z759,Z759⟩,⟨(R u27 Z1402 27),(R (R Z6696 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2449 46),(R (R Z7392 u52 52) u116 116),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,Z5296,Z787,Z787⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6744 u52 52) u116 116),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2541,(R Z7465 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3696,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z934,Z5750,Z934,Z934⟩,⟨(R u94 Z1648 94),Z6899,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2817,(R (R (R Z7845 u47 47) u52 52) u116 116),Z2817,Z2817⟩⟩,⟨⟨Z484,(R Z4733 u8 8),Z484,Z484⟩,⟨Z1133,Z6114,Z1133,Z1133⟩,⟨(R u101 Z2000 101),(R (R Z7064 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z654,(R (R Z4885 u8 8) u56 56),Z654,Z654⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6478 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2271 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z814,Z5388,Z814,Z814⟩,⟨(R u94 Z1539 94),Z6769,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2590 u116 116),(R (R Z7527 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3775,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z995,Z5851,Z995,Z995⟩,⟨Z1756,(R Z6924 u104 104),Z1756,Z1756⟩,Z2855⟩,⟨⟨(R u27 Z520 27),(R Z4767 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1176 85),(R Z6213 u47 47),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2112 u97 97),(R (R Z7114 u52 52) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u46 Z686 46),(R Z4948 u56 56),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u94 Z1352 94),Z6568,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u46 Z2339 46),Z7297,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5457,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1560 27),(R Z6801 u47 47),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2729 101),Z7649,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z384,Z3835,Z384,Z384⟩,⟨(R Z1037 u116 116),Z5974,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z6977 u47 47),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u57 Z2920 57)⟩,⟨⟨Z577,(R Z4806 u8 8),Z577,Z577⟩,⟨Z1201,(R (R Z6280 u52 52) u116 116),Z1201,Z1201⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z7169 u52 52) u116 116),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u121 Z3144 121)⟩,⟨⟨Z729,Z5086,Z729,Z729⟩,⟨(R u91 Z1389 91),(R (R (R Z6676 u47 47) u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,(R (R Z7358 u52 52) u116 116),Z2420,Z2420⟩,Z3327⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z909,(R Z5604 u56 56),Z909,Z909⟩,⟨Z1606,(R Z6861 u104 104),Z1606,Z1606⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7761 u47 47),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1107,Z6038,Z1107,Z1107⟩,⟨(R u101 Z1896 101),(R (R Z7031 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z605,(R Z4852 u8 8),Z605,Z605⟩,⟨Z1237,Z6342,Z1237,Z1237⟩,⟨(R u108 Z2255 108),Z7200,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3211⟩,⟨⟨Z764,(R Z5174 u56 56),Z764,Z764⟩,⟨(R u91 Z1422 91),Z6702,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z7403 u104 104),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),(R Z5323 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1488 85),Z6748,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2560,(R Z7480 u47 47),Z2560,Z2560⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3719,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z945 27),(R Z5770 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z6903,Z1652,Z1652⟩,(R Z2830 u56 56)⟩,⟨⟨Z492,(R Z4752 u8 8),Z492,Z492⟩,⟨Z1137,(R (R Z6154 u52 52) u116 116),Z1137,Z1137⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7068,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z668 u69 69),(R (R Z4890 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6537 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2275 108),(R (R Z7267 u47 47) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z819,Z5400,Z819,Z819⟩,⟨(R u94 Z1544 94),Z6776,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2616 u52 52),(R Z7544 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z332,Z3789,Z332,Z332⟩,⟨Z1006,(R Z5871 u56 56),Z1006,Z1006⟩,⟨(R Z1762 u97 97),Z6932,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2889⟩,⟨⟨(R u91 Z544 91),(R Z4787 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1181,Z6224,Z1181,Z1181⟩,⟨(R u46 Z2134 46),(R (R Z7133 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u94 Z700 94),(R Z5008 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1368 27),(R (R Z6612 u47 47) u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 Z2348 46),Z7308,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z5463,Z883,Z883⟩,⟨(R u27 Z1572 27),Z6805,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2738 101),(R Z7665 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z391,Z3858,Z391,Z391⟩,⟨(R Z1041 u116 116),(R Z5999 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z1848 99),(R Z6993 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z588 u44 44),(R Z4811 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1212,Z6310,Z1212,Z1212⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7178,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R Z747 u47 47),Z5099,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1393 91),(R Z6683 u47 47),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2428,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2428,Z2428⟩,Z3351⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3660,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z916,(R Z5634 u56 56),Z916,Z916⟩,⟨(R Z1627 u30 30),(R Z6876 u47 47),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2791,(R (R Z7765 u52 52) u116 116),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),(R Z3983 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1117 u21 21) u30 30),Z6047,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u101 Z1938 101),Z7037,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u108 Z609 108),(R Z4858 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1243,(R Z6369 u104 104),Z1243,Z1243⟩,⟨(R u108 Z2259 108),(R Z7207 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3240⟩,⟨⟨Z770,(R Z5179 u56 56),Z770,Z770⟩,⟨(R u91 Z1426 91),Z6716,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2480 108),Z7409,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z775,Z5191,Z775,Z775⟩,⟨Z1446,Z6728,Z1446,Z1446⟩,⟨(R u57 Z2497 57),(R Z7445 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z188,Z3668,Z188,Z188⟩,⟨Z924,(R Z5734 u56 56),Z924,Z924⟩,⟨Z1641,Z6881,Z1641,Z1641⟩,⟨Z2800,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z469,(R Z4175 u56 56),Z469,Z469⟩,⟨(R u94 (R u85 Z1126 85) 94),(R (R Z6085 u52 52) u116 116),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u37 Z1962 37),(R Z7048 u47 47),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z622,(R Z4869 u8 8),Z622,Z622⟩,⟨Z1249,(R (R Z6386 u52 52) u116 116),Z1249,Z1249⟩,⟨(R u108 Z2264 108),(R Z7230 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,Z5366,Z806,Z806⟩,⟨(R u94 Z1531 94),(R Z6759 u47 47),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2577,(R (R Z7485 u52 52) u116 116),Z2577,Z2577⟩⟩,⟨⟨(R Z295 u69 69),Z3745,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z973 91),(R Z5819 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,(R (R Z6913 u52 52) u116 116),Z1712,Z1712⟩,Z2839⟩,⟨⟨Z507,(R Z4757 u8 8),Z507,Z507⟩,⟨Z1148,Z6173,Z1148,Z1148⟩,⟨(R u57 Z2070 57),Z7080,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z673,(R Z4901 u8 8),Z673,Z673⟩,⟨Z1331,(R (R Z6553 u52 52) u116 116),Z1331,Z1331⟩,⟨(R u101 Z2317 101),(R (R (R Z7283 u47 47) u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z824,(R Z5413 u56 56),Z824,Z824⟩,⟨(R u94 Z1549 94),(R Z6788 u47 47),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2642 u116 116),(R (R Z7561 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3817,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1018,Z5962,Z1018,Z1018⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z6942 u52 52) u116 116),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u91 Z555 91),(R Z4793 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1187 85),Z6254,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2147 108),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u94 Z709 94),(R Z5069 u56 56),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1381 91),(R Z6622 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7318,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z896,(R Z5495 u56 56),Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z6840 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,(R (R Z7683 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R Z403 u104 104),Z3864,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1077 85),(R (R Z6016 u52 52) u116 116),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1881 37),(R Z7013 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u108 Z595 108),(R Z4827 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6330 u47 47),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u99 Z2211 99),Z7187,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u94 Z3188 94)⟩,⟨⟨Z755,Z5124,Z755,Z755⟩,⟨(R u27 Z1399 27),(R (R Z6693 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,(R Z7389 u47 47),Z2433,Z2433⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z780,(R Z5273 u56 56),Z780,Z780⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6733,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u121 Z2525 121),Z7452,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z192,Z3691,Z192,Z192⟩,⟨Z931,(R Z5747 u56 56),Z931,Z931⟩,⟨(R u94 Z1645 94),(R Z6896 u47 47),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2804,(R Z7816 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z480,(R Z4539 u56 56),Z480,Z480⟩,⟨(R u94 (R u85 Z1130 85) 94),Z6090,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7054,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z643,(R Z4876 u8 8),Z643,Z643⟩,⟨Z1254,Z6394,Z1254,Z1254⟩,⟨(R u108 Z2268 108),Z7236,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z5372,Z811,Z811⟩,⟨(R u94 Z1535 94),Z6764,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2587,Z7510,Z2587,Z2587⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨Z985,(R Z5848 u56 56),Z985,Z985⟩,⟨(R Z1735 u38 38),Z6918,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2845⟩,⟨⟨Z511,(R (R Z4764 u8 8) u56 56),Z511,Z511⟩,⟨Z1167,(R Z6201 u104 104),Z1167,Z1167⟩,⟨(R u121 Z2102 121),Z7092,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u46 Z680 46),Z4908,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1349,Z6558,Z1349,Z1349⟩,⟨(R u46 Z2332 46),(R (R Z7287 u52 52) u116 116),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3294⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z829,Z5417,Z829,Z829⟩,⟨(R u27 Z1554 27),Z6792,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2708 37),(R Z7644 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z380,Z3824,Z380,Z380⟩,⟨Z1029,Z5970,Z1029,Z1029⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z6955 u52 52) u116 116),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u57 Z2915 57)⟩,⟨⟨Z565,(R Z4801 u8 8),Z565,Z565⟩,⟨Z1193,(R Z6273 u47 47),Z1193,Z1193⟩,⟨(R u108 Z2159 108),(R Z7166 u47 47),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z724,Z5081,Z724,Z724⟩,⟨(R u91 Z1385 91),(R (R (R Z6673 u47 47) u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z7340,Z2415,Z2415⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z906,Z5507,Z906,Z906⟩,⟨(R u91 Z1597 91),(R (R Z6858 u47 47) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,(R Z7745 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6030,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R Z7028 u47 47),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z602,(R Z4837 u8 8),Z602,Z602⟩,⟨Z1234,(R (R Z6335 u52 52) u116 116),Z1234,Z1234⟩,⟨(R u108 Z2252 108),(R Z7197 u47 47),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u94 Z3199 94)⟩,⟨⟨Z760,(R Z5161 u56 56),Z760,Z760⟩,⟨(R u27 Z1403 27),(R (R Z6697 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2450 46),(R (R Z7393 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,Z5297,Z789,Z789⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6745,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2547,(R Z7466 u104 104),Z2547,Z2547⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3708,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z935,Z5751,Z935,Z935⟩,⟨Z1649,Z6900,Z1649,Z1649⟩,⟨(R Z2827 u56 56),(R Z7846 u47 47),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z485,(R Z4735 u8 8),Z485,Z485⟩,⟨Z1134,Z6129,Z1134,Z1134⟩,⟨Z2016,Z7065,Z2016,Z2016⟩,(R u121 Z2978 121)⟩,⟨⟨Z656,(R Z4886 u8 8),Z656,Z656⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6480 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2272 108),Z7254,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z816,(R Z5393 u56 56),Z816,Z816⟩,⟨(R u94 Z1540 94),(R Z6771 u104 104),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2591 u116 116),(R (R Z7541 u47 47) u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3776,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1000,Z5852,Z1000,Z1000⟩,⟨(R Z1759 u97 97),(R Z6927 u47 47),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2856⟩,⟨⟨(R u27 Z522 27),(R Z4774 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1177 85),(R (R Z6218 u52 52) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2117,Z7115,Z2117,Z2117⟩,(R u108 Z3090 108)⟩,⟨⟨(R u46 Z689 46),Z4960,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1353,(R (R Z6609 u47 47) u104 104),Z1353,Z1353⟩,⟨(R u46 Z2341 46),(R Z7302 u47 47),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u65 Z866 65),(R Z5460 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R (R Z6802 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2732 101),(R (R Z7662 u47 47) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z385,Z3839,Z385,Z385⟩,⟨(R Z1038 u116 116),Z5990,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R Z6978 u52 52) u116 116),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,(R u57 Z2923 57)⟩,⟨⟨Z579,(R Z4807 u8 8),Z579,Z579⟩,⟨Z1202,Z6282,Z1202,Z1202⟩,⟨(R (R Z2194 u35 35) u44 44),Z7172,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z732,Z5093,Z732,Z732⟩,⟨(R u91 Z1390 91),(R Z6678 u47 47),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,Z7359,Z2421,Z2421⟩,Z3331⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3652,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z910,(R Z5613 u56 56),Z910,Z910⟩,⟨Z1614,(R Z6862 u104 104),Z1614,Z1614⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7762 u47 47),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1108,Z6042,Z1108,Z1108⟩,⟨(R u101 Z1901 101),(R (R Z7032 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u108 Z606 108),(R (R Z4855 u8 8) u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1239,Z6348,Z1239,Z1239⟩,⟨(R u108 Z2256 108),Z7201,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3233⟩,⟨⟨Z765,Z5175,Z765,Z765⟩,⟨(R u91 Z1423 91),Z6713,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2467 108),(R Z7406 u47 47),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z801 u8 8),Z5325,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1493 85),Z6749,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2563 u52 52),(R Z7481 u47 47),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3722,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z964 91),Z5771,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z6905,Z1657,Z1657⟩,(R Z2831 u56 56)⟩,⟨⟨Z501,(R Z4753 u8 8),Z501,Z501⟩,⟨(R u94 Z1138 94),(R (R Z6156 u52 52) u116 116),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7070,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z669 u69 69),(R (R Z4894 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6538 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2276,Z2276⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z820,Z5401,Z820,Z820⟩,⟨(R u94 Z1545 94),Z6777,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R Z7557 u47 47) u52 52) u116 116),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z334,Z3810,Z334,Z334⟩,⟨(R Z1011 u52 52),Z5953,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1763 u97 97),Z6934,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2894⟩,⟨⟨(R u91 Z546 91),(R Z4788 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1182,Z6232,Z1182,Z1182⟩,⟨(R u46 Z2135 46),Z7134,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u57 Z3106 57)⟩,⟨⟨Z702,(R Z5017 u56 56),Z702,Z702⟩,⟨(R u27 Z1377 27),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7310,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z885,(R Z5469 u56 56),Z885,Z885⟩,⟨(R u91 Z1580 91),(R Z6821 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2740 101),(R (R (R Z7678 u47 47) u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z393,Z3859,Z393,Z393⟩,⟨(R u85 Z1069 85),(R Z6009 u47 47),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6996 u47 47),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z590 u44 44),(R Z4812 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1222 u8 8),(R Z6317 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7180 u104 104),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z751,Z5108,Z751,Z751⟩,⟨Z1394,(R (R Z6689 u52 52) u116 116),Z1394,Z1394⟩,⟨Z2429,(R Z7374 u104 104),Z2429,Z2429⟩,Z3352⟩⟩,⟨⟨⟨Z173,Z3661,Z173,Z173⟩,⟨Z918,(R Z5668 u56 56),Z918,Z918⟩,⟨(R Z1629 u30 30),(R Z6877 u47 47),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2792,(R (R (R (R Z7808 u47 47) u52 52) u104 104) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z450 65),(R Z3989 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1122 85),Z6062,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1941 101),Z7039,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 Z610 108),(R Z4861 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1245,(R Z6370 u104 104),Z1245,Z1245⟩,⟨(R u108 Z2260 108),(R Z7210 u47 47),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3245⟩,⟨⟨Z771,(R Z5187 u56 56),Z771,Z771⟩,⟨(R u91 Z1427 91),Z6717,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z7426 u104 104),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37292 ok37292)
