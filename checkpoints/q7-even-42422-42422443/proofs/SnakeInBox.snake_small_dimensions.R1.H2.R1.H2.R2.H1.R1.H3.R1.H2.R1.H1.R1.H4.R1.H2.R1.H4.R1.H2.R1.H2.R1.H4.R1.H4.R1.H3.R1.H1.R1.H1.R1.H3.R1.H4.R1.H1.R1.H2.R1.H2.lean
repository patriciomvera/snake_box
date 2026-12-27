import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s42182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816699) (lf 6493947549655459119124) (lf 57349)) (node (lf 106113677910169) (lf 878294296514854936) (lf 106113677910169) (lf 106113677910169)) (node (lf 1532059) (lf 9150296715071022415900) (lf 1532059) (lf 1532059)) (node (lf 70925010329633) (lf 1062947927746248716) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 92369178402948) (lf 141304359002353) (lf 122056528871456) (lf 92369178402948)) (node (lf 26940786663433) (lf 1135023667417153620) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744801) (lf 8855401012569777553438) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274597) (lf 12013928496) (lf 7047274597) (lf 7047274597))) (node (node (lf 10671562903) (lf 3326245) (lf 9445804944504986124382) (lf 10671562903)) (node (lf 15906250925) (lf 92369580261406) (lf 15906250925) (lf 15906250925)) (node (lf 5704933395) (lf 8855392014166615818286) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590573) (lf 6051162634893771505672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506572230805) (lf 3539303) (lf 121506572230805) (lf 121506572230805)) (node (lf 417811) (lf 139652204838996) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 9298239993616737894484) (lf 14967070931) (lf 14967070931)) (node (lf 2023669) (lf 8560009903114404757516) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335431) (lf 141304224719069) (lf 8117306064141126238228) (lf 1335431)) (node (lf 10699552943005363372067) (lf 1080971123556745246) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953493661) (lf 8855220867485170778140) (lf 12953493661) (lf 12953493661)) (node (lf 6913040483) (lf 1044933529370951694) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593097067773902854) (lf 141303419248833) (lf 140748495257636) (lf 9961593097067773902854)) (node (lf 128104984289447) (lf 1035953271707844708) (lf 128104984289447) (lf 128104984289447)) (node (lf 1859779) (lf 7822257249148155150376) (lf 1859779) (lf 1859779)) (node (lf 8121032745) (lf 14764925020) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214797321) (lf 3359031) (lf 2214797321) (lf 2214797321)) (node (lf 11879702671) (lf 123156577386536) (lf 11879702671) (lf 11879702671)) (node (lf 134155184283858) (lf 9371900854828492554298) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332299202606) (lf 6051252706886319079432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 52229017165851) (lf 3424627) (lf 52229017165851) (lf 52229017165851)) (node (lf 16443154581) (lf 136354877866086) (lf 16443154581) (lf 16443154581)) (node (lf 123709890978005) (lf 9372081019704308629600) (lf 123709890978005) (lf 123709890978005)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000375941) (lf 141304358756543) (lf 9445804903823055896596) (lf 10000375941)) (node (lf 95119098552483) (lf 1080971124496269356) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592315) (lf 8412724189696705167388) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 806232304564568090) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10134659219) (lf 3244301) (lf 8781641067768174051376) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 85772107743256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876623) (lf 8855473075661373751336) (lf 876623) (lf 876623)) (node (lf 1117024664621449384) (lf 17181335680) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 85232590831888008332066826) (lf 3227975) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 26941189365801) (lf 131952938975276) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510272597) (lf 8855401031261475225664) (lf 6510272597) (lf 6510272597)) (node (lf 70926084202605) (lf 129751499767816) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606352326799) (lf 3359103) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564823) (lf 7822131139562495524888) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 806222407751811080) (lf 1826911) (lf 1826911)) (node (lf 16980549813) (lf 8191020979543525720078) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134610055) (lf 70927023743073) (lf 8560280126788628873242) (lf 10134610055)) (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 108203214755541699262988326) (lf 990890335050367008) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 99516071190675) (lf 3195163) (lf 140752387571806) (lf 99516071190675)) (node (lf 59926672416781) (lf 139648178307096) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 9150539918246993887276) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930661) (lf 1071977669606621276) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143888236557) (lf 3162463) (lf 18143888236557) (lf 18143888236557)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 991329) (lf 9150548947436481200212) (lf 991329) (lf 991329)) (node (lf 132507192074417) (lf 8117234002149041668108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 35736342749213) (lf 13087703092) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416622761) (lf 7896161310237346398232) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 1153019920025387016) (lf 140202833862815) (lf 140202833862815)) (node (lf 136905641238713) (lf 108861181181966) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 286727) (lf 70926889607277) (lf 8781343814799604269076) (lf 286727)) (node (lf 123705863938201) (lf 1080971123154092056) (lf 123705863938201) (lf 123705863938201)) (node (lf 16845856923) (lf 7822176177757792567324) (lf 16845856923) (lf 16845856923)) (node (lf 8657838113) (lf 720654013691068430) (lf 8657838113) (lf 8657838113))) (node (node (lf 1155085) (lf 141304358969569) (lf 140748226822176) (lf 1155085)) (node (lf 57727112224777) (lf 1080981565829988363) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559281) (lf 9150666011339979096094) (lf 17248559281) (lf 17248559281)) (node (lf 62129454243881) (lf 1112497971423395888) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14429642899) (lf 3178801) (lf 14429642899) (lf 14429642899)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 9372080992216517935150) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 8559919828922833928200) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88521223348365) (lf 3309933) (lf 88521223348365) (lf 88521223348365)) (node (lf 1466515) (lf 138552827412566) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 9372081013107238862932) (lf 16846119067) (lf 16846119067)) (node (lf 2007219) (lf 8117306059743079727116) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597603) (lf 17249050845) (lf 122055723565076) (lf 1597603)) (node (lf 1368227) (lf 954870334661230632) (lf 1368227) (lf 1368227)) (node (lf 16980123805) (lf 7896071240443822080028) (lf 16980123805) (lf 16980123805)) (node (lf 15369789603) (lf 1112477078823108628) (lf 15369789603) (lf 15369789603))) (node (node (lf 96217938911367) (lf 9482770506746634698944) (lf 8781641061171104284708) (lf 96217938911367)) (node (lf 128104984289445) (lf 1144039662764933220) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023044231) (lf 7896161319033439420456) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 14899142750) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 88520954912905) (lf 3522871) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015240155279) (lf 136350717116456) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364884) (lf 9150666026733141884986) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192058031) (lf 6493992579054663139336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165839) (lf 3408249) (lf 52229017165839) (lf 52229017165839)) (node (lf 466983) (lf 138554572243056) (lf 466983) (lf 466983)) (node (lf 121510733455517) (lf 9298240002412830916708) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121131061) (lf 8781641047976964751372) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1105927) (lf 9445881521099734106302) (lf 8707583863400931000346) (lf 1105927)) (node (lf 95119098552453) (lf 878307492130979886) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341807) (lf 9371954881531346681884) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 16577151002) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161207443) (lf 3162383) (lf 127556637229126) (lf 14161207443)) (node (lf 15772016813) (lf 95667712540696) (lf 15772016813) (lf 15772016813)) (node (lf 876635) (lf 9298275998224501112872) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 1044943977214443590) (lf 8255283307) (lf 8255283307))) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 62125695688745) (lf 105564793733166) (lf 62125695688745) (lf 62125695688745)) (node (lf 794711) (lf 9150593972437638709312) (lf 794711) (lf 794711)) (node (lf 70926084202545) (lf 8707754990291166740488) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 105014032031887) (lf 3539327) (lf 105014032031887) (lf 105014032031887)) (node (lf 2023575) (lf 8264916047727113371672) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 806241099449761800) (lf 69825364451359) (lf 69825364451359)) (node (lf 9298276040562678857908) (lf 6051252710184853962766) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13356032135) (lf 70926889590881) (lf 8707908122574102265882) (lf 13356032135)) (node (lf 11342766243) (lf 1008913531800387648) (lf 11342766243) (lf 11342766243)) (node (lf 35738356162593) (lf 8412490003615593103390) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 806241101328810020) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117108257235077) (lf 3490077) (lf 130857722298476) (lf 117108257235077)) (node (lf 11879686285) (lf 98966515908636) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 8412724198492798189612) (lf 7449731143) (lf 7449731143)) (node (lf 13429788193594314408036) (lf 1062971569863491678) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129237069837) (lf 3293535) (lf 51129237069837) (lf 51129237069837)) (node (lf 132503030833321) (lf 126456722931776) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900407449786155032) (lf 8486511196778003169364) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 141303419347177) (lf 5903651734897633214476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 53328528777241) (lf 14227767363) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526425) (lf 8265105198911463276568) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 806234502648332300) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153058410315284664) (lf 129751902421006) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 548883) (lf 14020102025499227619436) (lf 87970862596116) (lf 548883)) (node (lf 1008894837821505688) (lf 878296495806578716) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 16980123835) (lf 9150341751067296202780) (lf 16980123835) (lf 16980123835)) (node (lf 17248821471) (lf 9529876494) (lf 17248821471) (lf 17248821471))) (node (node (lf 9887652997285959254020) (lf 141304224751857) (lf 8117360116132747804708) (lf 9887652997285959254020)) (node (lf 89464347790445215167578120) (lf 1144031961552699403) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197630113) (lf 8264916056523206393896) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642341) (lf 1062947930162167856) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 61027123601455) (lf 139648580960286) (lf 61027123601455) (lf 61027123601455)) (node (lf 8043744303020015894674) (lf 8265096207105371308084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574823) (lf 5903624711100845686792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832378013) (lf 3260783) (lf 14832378013) (lf 14832378013)) (node (lf 11363716797751741530132) (lf 131956428636256) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555767837) (lf 9372026971011221946454) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023603) (lf 9445471633052583362572) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409359877) (lf 16980484317) (lf 140747421515796) (lf 1409359877)) (node (lf 55528088969251) (lf 1035935127954047016) (lf 55528088969251) (lf 55528088969251)) (node (lf 16979959965) (lf 8265096193911231774748) (lf 16979959965) (lf 16979959965)) (node (lf 1876069) (lf 9933086740) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3227907) (lf 120958090969136) (lf 95668115988614)) (node (lf 101716705222793) (lf 1144040762276560998) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575395639430) (lf 8855392010868080934952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 15570231400) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 720660063086346376) (lf 3522875) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16040452263) (lf 98967589650476) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 9372062984415078187066) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452463) (lf 8707601867903835865096) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572064459407374) (lf 3187075) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564857) (lf 139654889193596) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 9298240003512342544486) (lf 139103322218653) (lf 139103322218653)) (node (lf 7852564533) (lf 9445732841830971326476) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4764803079) (lf 2105473) (lf 96767358402586) (lf 4764803079)) (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 8855473069064303984668) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229092) (lf 1044933530176258074) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 29139004497941) (lf 3293455) (lf 122060555403356) (lf 29139004497941)) (node (lf 102266259734690) (lf 116558433779736) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925325) (lf 9150395803058917769260) (lf 1925325) (lf 1925325)) (node (lf 1941739) (lf 999920075568562268) (lf 1941739) (lf 1941739))) (node (node (lf 120409073901723) (lf 3342675) (lf 120409073901723) (lf 120409073901723)) (node (lf 62126769446957) (lf 131953073193006) (lf 62126769446957) (lf 62126769446957)) (node (lf 712729) (lf 9298239982621621616704) (lf 712729) (lf 712729)) (node (lf 70926084153393) (lf 9445732839631948070920) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 122608365592719) (lf 10201096216) (lf 122608365592719) (lf 122608365592719)) (node (lf 3825639465) (lf 7822257240352062128152) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186910) (lf 16577003528) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 2040055) (lf 90169483231246) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9740061028098481635332) (lf 70926889394241) (lf 8117306070738196004896) (lf 9740061028098481635332)) (node (lf 11745419427) (lf 1144021520621748288) (lf 11745419427) (lf 11745419427)) (node (lf 11806492703664705568800) (lf 9297942726354516951070) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266394310) (lf 16577232932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822122132367603810436) (lf 3277089) (lf 9445732873716808532038) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 117658213859356) (lf 15906218149) (lf 15906218149)) (node (lf 7449731087) (lf 9150611975841031946284) (lf 7449731087) (lf 7449731087)) (node (lf 13429788193594314358828) (lf 1071984266676387944) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 51129237020685) (lf 3375461) (lf 51129237020685) (lf 51129237020685)) (node (lf 8855301943827497320616) (lf 139650862661696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255152219) (lf 8486529211176512684116) (lf 8255152219) (lf 8255152219)) (node (lf 16175177905) (lf 8117261023746805940236) (lf 16175177905) (lf 16175177905))) (node (node (lf 10625756950164884652056) (lf 15033983072) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711622809) (lf 9150611964845915668504) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621446814) (lf 16577036300) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8389615675) (lf 8560280120191559106574) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204357) (lf 17249050875) (lf 8707583860102396117012) (lf 1204357)) (node (lf 1008911880453062808) (lf 1080949679992627228) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12550774941) (lf 8412490002516081475612) (lf 12550774941) (lf 12550774941)) (node (lf 15101304993) (lf 891811142040076302) (lf 15101304993) (lf 15101304993))) (node (node (lf 112161730035853) (lf 141304224686273) (lf 122056797306916) (lf 112161730035853)) (node (lf 97318121824421) (lf 1080987068958376032) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 7822203205952626606120) (lf 680003) (lf 680003)) (node (lf 7047258153) (lf 13288529990) (lf 7047258153) (lf 7047258153))) (node (node (lf 1677910025) (lf 3424565) (lf 1677910025) (lf 1677910025)) (node (lf 11142112670088899641358) (lf 102265856147496) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7852499029) (lf 8265096210403906191418) (lf 7852499029) (lf 7852499029)) (node (lf 110621361578709332567834702) (lf 8781316786604770230280) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14832345229) (lf 3457393) (lf 14832345229) (lf 14832345229)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839366271999406669852) (lf 9150666047623862812768) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1859795) (lf 120955675049996) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483200005) (lf 115457138711704186634747966) (lf 9445723839029763080212) (lf 2483200005)) (node (lf 55528894341157) (lf 1144021519011135528) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135012671697289372) (lf 9298113862040845713436) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 64328745918501) (lf 1062947928283119636) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 5570207763) (lf 3178761) (lf 130853695766576) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 1144046259834699888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047012361) (lf 8412724196293774934056) (lf 7047012361) (lf 7047012361)) (node (lf 9150666052579048063144) (lf 15838666860) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 828750302635262088) (lf 3440961) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 9150539929242110165056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144046262788341934) (lf 108860778528776) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 122606352326811) (lf 3416479) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564851) (lf 7822122132363240767512) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 9372063014101892137072) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114389) (lf 5682263785514463297550) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 9597689991) (lf 70927023841345) (lf 127553684439066) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1035935128759353396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 9298239962830412316700) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611172) (lf 10737836064) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 83418980732527781374738436) (lf 3227925) (lf 140752253354076) (lf 83418980732527781374738436)) (node (lf 128655344124066) (lf 126454038577176) (lf 128655344124066) (lf 128655344124066)) (node (lf 128657491853506) (lf 9150449846254446313516) (lf 128657491853506) (lf 128657491853506)) (node (lf 1925347) (lf 1062970465587003443) (lf 1925347) (lf 1925347))) (node (node (lf 981886983818403986) (lf 3244381) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11216124835161333678124) (lf 131953475846196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510256153) (lf 9372081002112122585152) (lf 6510256153) (lf 6510256153)) (node (lf 16175194349) (lf 5682263784414951669772) (lf 16175194349) (lf 16175194349))) (node (node (lf 8191210140627843104910) (lf 13087522846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362543129) (lf 8265006119719660945432) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 1044933528968298504) (lf 140202833862875) (lf 140202833862875)) (node (lf 2039929) (lf 96766553096206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 83572078723204) (lf 70926084087873) (lf 8707655924293503942688) (lf 83572078723204)) (node (lf 15503515783) (lf 1026937276360065108) (lf 15503515783) (lf 15503515783)) (node (lf 12953575585) (lf 8265096195010743402526) (lf 12953575585) (lf 12953575585)) (node (lf 9076870067985174806694) (lf 1062947929356861476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957885309060) (lf 3522851) (lf 9445777921807710224476) (lf 7822230220957885309060)) (node (lf 11879686309) (lf 131951865233436) (lf 11879686309) (lf 11879686309)) (node (lf 1966284) (lf 9372062976718496792620) (lf 1966284) (lf 1966284)) (node (lf 139104396091621) (lf 1153051258992459884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805813403) (lf 3359079) (lf 10805813403) (lf 10805813403)) (node (lf 1080969475564863656) (lf 126458065109076) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967087323) (lf 8855473099850629562452) (lf 14967087323) (lf 14967087323)) (node (lf 17248952497) (lf 6051252709085342334988) (lf 17248952497) (lf 17248952497))) (node (node (lf 10625756967207516209176) (lf 16643981379) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11585104751532957909018) (lf 6641539521041959993372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329693) (lf 999897532962947084) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980599003) (lf 9445732842930482954254) (lf 16980599003) (lf 16980599003)))))) (node (node (node (node (node (lf 155653) (lf 16846119099) (lf 84672327663636) (lf 155653)) (node (lf 123705863954585) (lf 878307490654584856) (lf 123705863954585) (lf 123705863954585)) (node (lf 2056379) (lf 9371657643955939688476) (lf 2056379) (lf 2056379)) (node (lf 8657838173) (lf 1071955127001006092) (lf 8657838173) (lf 8657838173))) (node (node (lf 106507) (lf 141304359002337) (lf 127554087092256) (lf 106507)) (node (lf 26940786647049) (lf 1144030866671910996) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526449) (lf 9371909846634584522782) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498665) (lf 11812134960) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893319) (lf 3375401) (lf 9445795942803289505896) (lf 10268893319)) (node (lf 130304007577741) (lf 105563719991326) (lf 130304007577741) (lf 130304007577741)) (node (lf 102157552558725185994768402) (lf 9150539919346505515054) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007368016167116) (lf 6493884492663606050824) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537361549) (lf 3178861) (lf 10537361549) (lf 10537361549)) (node (lf 1482931) (lf 123159664394326) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 9372026969911710318676) (lf 16846151899) (lf 16846151899)) (node (lf 2056437) (lf 8781370831999322030092) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1597575) (lf 17249050869) (lf 96766955749396) (lf 1597575)) (node (lf 11208532131) (lf 774711499381112872) (lf 11208532131) (lf 11208532131)) (node (lf 16980123829) (lf 8855274910680699322396) (lf 16980123829) (lf 16980123829)) (node (lf 6778806307) (lf 1062947927880466446) (lf 6778806307) (lf 6778806307))) (node (node (lf 9961593105863866925062) (lf 9482770506747171700960) (lf 8191246171619522560036) (lf 9961593105863866925062)) (node (lf 128104447402121) (lf 1080989267981631588) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9150422822457658785832) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 16577691740) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 88520954929301) (lf 3408183) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (node (lf 120960574963860) (lf 8855473085556978401338) (lf 120960574963860) (lf 120960574963860)) (node (lf 132507192090855) (lf 6493974564656153624584) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18144022421519) (lf 3539315) (lf 18144022421519) (lf 18144022421519)) (node (lf 134702322458773) (lf 138553901154406) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218715) (lf 8855473108646722584676) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389599349) (lf 140746884644876) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 11074117765) (lf 140204578824415) (lf 6051252716781923729434) (lf 11074117765)) (node (lf 99517145063587) (lf 1116999921515298860) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 8855446047466539712540) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 806234503587856410) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10403094675) (lf 3260685) (lf 8560289146082511536176) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 86871619387416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 647179) (lf 9150620980841263448104) (lf 647179) (lf 647179)) (node (lf 1925227) (lf 17181892736) (lf 1925227) (lf 1925227))) (node (node (lf 85232590957989897477251082) (lf 3260743) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35737416622125) (lf 136350985551916) (lf 35737416622125) (lf 35737416622125)) (node (lf 712789) (lf 9150548936441364922432) (lf 712789) (lf 712789)) (node (lf 62129856946225) (lf 130851011411976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 122608365609119) (lf 3383707) (lf 122608365609119) (lf 122608365609119)) (node (lf 2023615) (lf 8855148807692109463576) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 738665109102297096) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443547861) (lf 84671925010446) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 70927023743041) (lf 8707854079378573721626) (lf 11208351879)) (node (lf 3154452519) (lf 1080971125435793466) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 9150341752166807830558) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 1044933530578911264) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117108257235091) (lf 3244315) (lf 129757942218856) (lf 117108257235091)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 9298113870836938735660) (lf 14832738445) (lf 14832738445)) (node (lf 62129722662957) (lf 1153057309057876060) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129505521691) (lf 3211615) (lf 51129505521691) (lf 51129505521691)) (node (lf 106114751783081) (lf 138550948364346) (lf 106114751783081) (lf 106114751783081)) (node (lf 794649) (lf 9298122900026426048596) (lf 794649) (lf 794649)) (node (lf 17248952559) (lf 8559955859918876213260) (lf 17248952559) (lf 17248952559))) (node (node (lf 53328528793629) (lf 13087752250) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416622745) (lf 8265096191712208519192) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 806222408020246540) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956185273) (lf 120955809267726) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 548871) (lf 68727732019293) (lf 9445426601454356086804) (lf 548871)) (node (lf 123708011454621) (lf 1116999920173121560) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953542837) (lf 8412471988117571960860) (lf 12953542837) (lf 12953542837)) (node (lf 15101321437) (lf 738668407637180430) (lf 15101321437) (lf 15101321437))) (node (node (lf 1206980094170578948) (lf 141304358904033) (lf 8560280130087163756576) (lf 1206980094170578948)) (node (lf 31339370061833) (lf 1080981571400237142) (lf 31339370061833) (lf 31339370061833)) (node (lf 17248559265) (lf 9298239963929923944478) (lf 17248559265) (lf 17248559265)) (node (lf 8121032807) (lf 1112510066051481648) (lf 8121032807) (lf 8121032807))) (node (node (lf 10671546503) (lf 3211569) (lf 10671546503) (lf 10671546503)) (node (lf 15906218125) (lf 131951999451166) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 7822257255745224917044) (lf 14698602707) (lf 14698602707)) (node (lf 9298226494919463764140) (lf 8707493781512778776584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 9150593984532266614870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 8191093036038052151308) (lf 2056439) (lf 2056439)))) (node (node (node (lf 873787397950718084) (lf 139104664527069) (lf 127553281785876) (lf 873787397950718084)) (node (lf 15235080355) (lf 963877533915988008) (lf 15235080355) (lf 15235080355)) (node (lf 12148121757) (lf 8855301932278463594524) (lf 12148121757) (lf 12148121757)) (node (lf 15772475619) (lf 1112485874916261908) (lf 15772475619) (lf 15772475619))) (node (node (lf 10604372102) (lf 9482770504547611443392) (lf 9445723847825856102436) (lf 10604372102)) (node (lf 101716168319113) (lf 1080990367493259366) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200121538) (lf 8265096200508301541416) (lf 126458200121538) (lf 126458200121538)) (node (lf 132506789404841) (lf 16577708126) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 101715631349909) (lf 3359035) (lf 101715631349909) (lf 101715631349909)) (node (lf 131404458762415) (lf 138549740404776) (lf 131404458762415) (lf 131404458762415)) (node (lf 134155184283796) (lf 9298239979323086733370) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203907735727) (lf 90169080578056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52231030448159) (lf 3424633) (lf 52231030448159) (lf 52231030448159)) (node (lf 516135) (lf 139654083887216) (lf 516135) (lf 516135)) (node (lf 139103322218709) (lf 9298276031209849946212) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566565) (lf 9445723834631716569100) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1006706695) (lf 9445881521099733975230) (lf 6493992588950267789338) (lf 1006706695)) (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 8486529180390187106332) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 1112510064575086618) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161240211) (lf 3211535) (lf 129755660517446) (lf 14161240211)) (node (lf 15772115117) (lf 98966247473176) (lf 15772115117) (lf 15772115117)) (node (lf 12175328519692063621130) (lf 9372062974519473537064) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040960235) (lf 1062958375723958342) (lf 16040960235) (lf 16040960235))) (node (node (lf 102815008792731) (lf 3260747) (lf 102815008792731) (lf 102815008792731)) (node (lf 62126769446959) (lf 116559910174766) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967255) (lf 9371954901322555981888) (lf 8120967255) (lf 8120967255)) (node (lf 70926084186217) (lf 8560280116893024223240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122606218076303) (lf 3211649) (lf 122606218076303) (lf 122606218076303)) (node (lf 9076653869361316282518) (lf 8855211858086892765208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 9127223304) (lf 69825364418591) (lf 69825364418591)) (node (lf 991351) (lf 87970459942926) (lf 991351) (lf 991351)))) (node (node (node (lf 1122313) (lf 70926889590849) (lf 6493992592248802672672) (lf 1122313)) (node (lf 11745435815) (lf 1080971125838446656) (lf 11745435815) (lf 11745435815)) (node (lf 35737953509409) (lf 8855211861385427648542) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108608413863) (lf 11006271524) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136316053) (lf 3440927) (lf 140753327095916) (lf 117110136316053)) (node (lf 15906250925) (lf 102265050841116) (lf 15906250925) (lf 15906250925)) (node (lf 5302181903) (lf 8855446056262632734764) (lf 5302181903) (lf 5302181903)) (node (lf 13429734148749317144620) (lf 1071978769118249054) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 18143888187405) (lf 3318163) (lf 18143888187405) (lf 18143888187405)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 16175177961) (lf 6051225687487578062860) (lf 16175177961) (lf 16175177961))) (node (node (lf 53330676293661) (lf 14228676692) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711688377) (lf 8855401009271242670104) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479638) (lf 9395658764) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521933496) (lf 130851414065166) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548899) (lf 14020102025499227619420) (lf 7305631310497920057364) (lf 548899)) (node (lf 8265006124671624773784) (lf 954848888547205148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12550840493) (lf 9297915703657241051164) (lf 12550840493) (lf 12550840493)) (node (lf 15101321377) (lf 12013649934) (lf 15101321377) (lf 15101321377))) (node (node (lf 94568470126724) (lf 141304224751841) (lf 8191147092427720228900) (lf 94568470126724)) (node (lf 89464347826474012186542088) (lf 1144031966183538774) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602264933327044768) (lf 8412490009113151242280) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584161893) (lf 1112518862144634928) (lf 7584161893) (lf 7584161893))) (node (node (lf 1253401) (lf 3326257) (lf 1253401) (lf 1253401)) (node (lf 61026184060943) (lf 94569274638376) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 8855301948771138011194) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 6051198663690790535176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312397) (lf 3285391) (lf 10537312397) (lf 10537312397)) (node (lf 93091568007182266614972436) (lf 136354475212896) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057693) (lf 9372081014206750490710) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056419) (lf 96766418878476) (lf 2056419) (lf 2056419)))) (node (node (node (lf 2483101701) (lf 9445872513900345131228) (lf 8560280123490093989908) (lf 2483101701)) (node (lf 29140078370853) (lf 1080971124227833896) (lf 29140078370853) (lf 29140078370853)) (node (lf 864793395117523100) (lf 8412670146501176623132) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 59930430972003) (lf 16577101844) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1204243) (lf 3416479) (lf 122057602613296) (lf 1204243)) (node (lf 128105521225897) (lf 1117024662070427760) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035945575395639430) (lf 9150539916047970631720) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 16577790056) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828750302635278484) (lf 3350935) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819226767) (lf 102266124582956) (lf 12819226767) (lf 12819226767)) (node (lf 118211661586583) (lf 9372080998813587701818) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144046262788374758) (lf 96766150443016) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88521357615255) (lf 3219847) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515687) (lf 5829873772398985314328) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 9298276032309361573990) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852433461) (lf 9445777877827245113356) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543626759) (lf 70927023841401) (lf 108861986488346) (lf 1543626759)) (node (lf 125906229436549) (lf 963877534721294388) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575611) (lf 9150620974244193681436) (lf 12953575611) (lf 12953575611)) (node (lf 1062977070778040484) (lf 1062947928685772826) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 46732801155093) (lf 3326223) (lf 127558113624156) (lf 46732801155093)) (node (lf 128654538801314) (lf 117657945423896) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794243) (lf 9371756731943835041836) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 1112511168515915868) (lf 16040943843) (lf 16040943843))) (node (node (lf 837756402579759250) (lf 3227993) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 62126769446953) (lf 136351119769646) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885273) (lf 9372026958916594040896) (lf 8120885273) (lf 8120885273)) (node (lf 111225898279995991999184944) (lf 9445795890026731372552) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7010483411371519295630) (lf 13087473688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3825639449) (lf 9150422813661565763608) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664121374) (lf 891811141637423112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089207) (lf 8117306060842591354894) (lf 2089207) (lf 2089207)))) (node (node (node (lf 92919001325703) (lf 70926621089889) (lf 8707601881097975398432) (lf 92919001325703)) (node (lf 15503515811) (lf 963886881576763476) (lf 15503515811) (lf 15503515811)) (node (lf 11806492703664705503264) (lf 8265006123018195828766) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 9076870068535266394278) (lf 990890335318802468) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957885309074) (lf 3293473) (lf 9445732885811436437596) (lf 7822230220957885309074)) (node (lf 1417357) (lf 123155772080156) (lf 1417357) (lf 1417357)) (node (lf 16175079629) (lf 9371972904725949218860) (lf 16175079629) (lf 16175079629)) (node (lf 139104396091627) (lf 1153049059969204328) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10478164982626875818004) (lf 3391845) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1080961229026328744) (lf 117661971955796) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6241869851) (lf 8855464092651374805076) (lf 6241869851) (lf 6241869851)) (node (lf 17248952553) (lf 8191048000041778364428) (lf 17248952553) (lf 17248952553))) (node (node (lf 87046201075363972919820312) (lf 15302418532) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1531963) (lf 9150666008041444212760) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 891811141905858572) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 8523833403) (lf 8707854072781503954958) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335429) (lf 139105067180253) (lf 8781370836397368541204) (lf 1335429)) (node (lf 1335331) (lf 1116999920441557020) (lf 1335331) (lf 1335331)) (node (lf 16980074669) (lf 8486276978811053899804) (lf 16980074669) (lf 16980074669)) (node (lf 141302345474209) (lf 999897533097164814) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 918828892453707908) (lf 141303956250849) (lf 127554355527716) (lf 918828892453707908)) (node (lf 92919941079177) (lf 1117015865977405536) (lf 92919941079177) (lf 92919941079177)) (node (lf 811075) (lf 8412499016312405999656) (lf 811075) (lf 811075)) (node (lf 8121098345) (lf 16577511494) (lf 8121098345) (lf 8121098345))) (node (node (lf 18143619751945) (lf 3473717) (lf 18143619751945) (lf 18143619751945)) (node (lf 11142328850567662002214) (lf 105564391079976) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241820693) (lf 8855392020763685584954) (lf 6241820693) (lf 6241820693)) (node (lf 110621361578709332567834670) (lf 6051225685288554807304) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 8117288054694580748428) (lf 3482023) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 134702591025317) (lf 131956697071716) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861148) (lf 9298240000213807661152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859763) (lf 122055186694156) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9463472261) (lf 115457138711704186634616894) (lf 8781650059574266019860) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 878300894926897196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135009372759752860) (lf 8265105201110486532124) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 13134604257418583777378) (lf 1112518860265586708) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1812127763) (lf 3227913) (lf 140749300564016) (lf 1812127763)) (node (lf 8560118009301034123428) (lf 1135043458626453624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 860169) (lf 8486529186987256873000) (lf 860169) (lf 860169)) (node (lf 1080992019110461608) (lf 16577822828) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1269787) (lf 3522881) (lf 1269787) (lf 1269787)) (node (lf 131404458745999) (lf 123156845821996) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108003719927611542) (lf 9298113881832055013440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144045712696983726) (lf 120955406614536) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88521357582479) (lf 3441021) (lf 88521357582479) (lf 88521357582479)) (node (lf 1466535) (lf 8855139800492854706200) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 9372081028500401651824) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16712114357) (lf 5903624714399380570126) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 10134560903) (lf 70927023808625) (lf 129752707727386) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1080971125033140276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 9372026939125384740892) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 12013797408) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237074) (lf 3277077) (lf 127558247841886) (lf 83418980840616371656237074)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (node (lf 1810637) (lf 8265096202707324796972) (lf 1810637) (lf 1810637)) (node (lf 2056427) (lf 1062970470351863900) (lf 2056427) (lf 2056427))) (node (node (lf 981886983952621714) (lf 3277149) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11216124835161333678120) (lf 116560715481146) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 991317) (lf 8265105231896812109908) (lf 991317) (lf 991317)) (node (lf 132507192107185) (lf 5903624713299868942348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140627843072142) (lf 13087604776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8120705081) (lf 8855301930079440338968) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 1112516660436992008) (lf 123710025195679) (lf 123710025195679)) (node (lf 8658034793) (lf 8191147080333092323342) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 92368171745412) (lf 116061638510497148659695712) (lf 8781442900588476366880) (lf 92368171745412)) (node (lf 8486285992611741450374) (lf 1080980466318344259) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559295) (lf 8855392005370522796062) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 1071955128611618852) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3195173) (lf 8781713149551467921500) (lf 2080579607)) (node (lf 97318390243469) (lf 136349911810076) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962572) (lf 9297996778346138517550) (lf 16107962572) (lf 16107962572)) (node (lf 132507057823917) (lf 1153057310131617900) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506840682651) (lf 3408231) (lf 121506840682651) (lf 121506840682651)) (node (lf 434227) (lf 131955623329876) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 9150621005030519259220) (lf 14832853203) (lf 14832853203)) (node (lf 9445818464107210014896) (lf 6493974566855176880140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88521357631641) (lf 16644595832) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564859) (lf 7895918118056491204636) (lf 1564859) (lf 1564859)) (node (lf 53332690051105) (lf 1112511163147206668) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980598971) (lf 8707908115977032499214) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 548869) (lf 9372081034554964132026) (lf 8117261028144852451348) (lf 548869)) (node (lf 123708011454623) (lf 954846689523949592) (lf 123708011454623) (lf 123708011454623)) (node (lf 16845856923) (lf 6346436651858344083484) (lf 16845856923) (lf 16845856923)) (node (lf 6510321697) (lf 1153019920293822476) (lf 6510321697) (lf 6510321697))) (node (node (lf 122891) (lf 141304359002305) (lf 129753110380576) (lf 122891)) (node (lf 57727649128485) (lf 1026938375871692886) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953526433) (lf 8412724190796216795166) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642343) (lf 16577331248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14429659287) (lf 3457321) (lf 14429659287) (lf 14429659287)) (node (lf 11611185293) (lf 116558836432926) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 9298239972726016966702) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 76974940848136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 121506572230797) (lf 3195245) (lf 121506572230797) (lf 121506572230797)) (node (lf 1532083) (lf 131955757547606) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 9298276022413756923988) (lf 14967070875) (lf 14967070875)) (node (lf 2007267) (lf 6493992581253686394892) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335443) (lf 141304224653533) (lf 108861583835156) (lf 1335443)) (node (lf 1351843) (lf 878296496611885096) (lf 1351843) (lf 1351843)) (node (lf 12953428125) (lf 9150422815860589019164) (lf 12953428125) (lf 12953428125)) (node (lf 15504023779) (lf 1112518859862933518) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961593105864873598986) (lf 9482770506747171700928) (lf 8191345250811324891172) (lf 9961593105864873598986)) (node (lf 101716705222821) (lf 1117018065000661092) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912925767) (lf 8412580081105698816040) (lf 6912925767) (lf 6912925767)) (node (lf 136904835916005) (lf 14898937907) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84122774184073) (lf 3424567) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524477583) (lf 126455112319016) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 9150620990736868098106) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203907735787) (lf 87970057289736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52229017165847) (lf 3252619) (lf 52229017165847) (lf 52229017165847)) (node (lf 9002839869819446395028) (lf 139653412798566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890977949) (lf 9150621013826612281444) (lf 123709890977949) (lf 123709890977949)) (node (lf 8121131109) (lf 8560280119092047478796) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11074183301) (lf 140203773386943) (lf 87971265249306) (lf 11074183301)) (node (lf 125905424130211) (lf 1135014320024813612) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592287) (lf 9150593952646429409308) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 1112485875318915098) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14161191059) (lf 3293453) (lf 120959567364166) (lf 14161191059)) (node (lf 11745468579) (lf 92369177608216) (lf 11745468579) (lf 11745468579)) (node (lf 745539) (lf 9150666016837537234984) (lf 745539) (lf 745539)) (node (lf 7449976939) (lf 990900781685899334) (lf 7449976939) (lf 7449976939))) (node (node (lf 85232590957988797898440714) (lf 3375433) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885333) (lf 9371909865326282195008) (lf 8120885333) (lf 8120885333)) (node (lf 70926084202601) (lf 140746616209416) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 87421577519247) (lf 3408255) (lf 87421577519247) (lf 87421577519247)) (node (lf 1368215) (lf 7822176175558769311768) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 806234502379896840) (lf 53332690001951) (lf 53332690001951)) (node (lf 16443547829) (lf 8117261024846317568014) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 70927023611969) (lf 8781641055673546145818) (lf 13355835527)) (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 7822194193255813709854) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643271) (lf 1062947929088426016) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 86321931657349) (lf 3277083) (lf 130857453863016) (lf 86321931657349)) (node (lf 11879686309) (lf 92369446043676) (lf 11879686309) (lf 11879686309)) (node (lf 15906480269) (lf 9371900847131911159852) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930605) (lf 1044957171353976926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944730714125) (lf 3244383) (lf 15944730714125) (lf 15944730714125)) (node (lf 132503030849705) (lf 116561118134336) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967193) (lf 9371909876321398472788) (lf 8120967193) (lf 8120967193)) (node (lf 141303419363505) (lf 8781316788803793485836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 35736342749209) (lf 12885450816) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622837) (lf 8855392002071987912728) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 806232303625043980) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153058410315284712) (lf 122055320911886) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 155659) (lf 70926889492573) (lf 6051252713483388846100) (lf 155659)) (node (lf 123708011454617) (lf 1135014318682636312) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953542829) (lf 8486258964412544385052) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490653) (lf 806234502782550030) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206988890263601156) (lf 141304358904001) (lf 8707854082677108604960) (lf 1206988890263601156)) (node (lf 57727649128457) (lf 1117010368419266646) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115288670369) (lf 9372080983420424912926) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 1112511165563125808) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429708439) (lf 3244337) (lf 14429708439) (lf 14429708439)) (node (lf 1433647) (lf 136350046027806) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8412553066105004310580) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 9445363544462503018504) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 121506840682645) (lf 3162479) (lf 121506840682645) (lf 121506840682645)) (node (lf 11363446580124630417428) (lf 125359358771296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1810525) (lf 9371954913417183887446) (lf 1810525) (lf 1810525)) (node (lf 2023651) (lf 8707601870102859120652) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1089541) (lf 16980549869) (lf 129752305074196) (lf 1089541)) (node (lf 1859747) (lf 1008913530189774888) (lf 1859747) (lf 1859747)) (node (lf 16980025517) (lf 9150449837458353291292) (lf 16980025517) (lf 16980025517)) (node (lf 15504007331) (lf 9932529684) (lf 15504007331) (lf 15504007331))) (node (node (lf 11678113926) (lf 9482761497348356702400) (lf 9445732855025110859812) (lf 11678113926)) (node (lf 128105521160357) (lf 1117019164512288870) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661100425350) (lf 8412670153098246389800) (lf 117661100425350) (lf 117661100425350)) (node (lf 136904835915945) (lf 15570108467) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 101715094446217) (lf 3391803) (lf 101715094446217) (lf 101715094446217)) (node (lf 131403519221903) (lf 139649252048936) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 9372026955618059157562) (lf 1761367) (lf 1761367)) (node (lf 131407411994799) (lf 8117306057544056471560) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52228882915343) (lf 3449251) (lf 52228882915343) (lf 52228882915343)) (node (lf 93696104730989123072213014) (lf 138555109113976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 9372063007504822370404) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566549) (lf 8707863078881247084556) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1543577607) (lf 9445881518900173848766) (lf 90170288537626) (lf 1543577607)) (node (lf 125906229469349) (lf 1135014320159031342) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 8855464061865049227292) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 999897533902471194) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7748434236364146507923) (lf 3244303) (lf 130855172161606) (lf 7748434236364146507923)) (node (lf 15772016803) (lf 102264782405656) (lf 15772016803) (lf 15772016803)) (node (lf 1679555) (lf 8412499018511429255212) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 1071965574978715718) (lf 15906726115) (lf 15906726115))) (node (node (lf 120407194837147) (lf 3293515) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737416605737) (lf 123156980039726) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272537) (lf 9298185939426093072448) (lf 6510272537) (lf 6510272537)) (node (lf 62129722695729) (lf 8781641045777941495816) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 122608365592731) (lf 3277185) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515577) (lf 9150359763266782461976) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 12013600776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1040503) (lf 8191075022739054264334) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2751537159) (lf 70926889525345) (lf 90170691190816) (lf 2751537159)) (node (lf 11342766215) (lf 1116999922857476160) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 9150359766565317345310) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 12013830180) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136348821) (lf 3178785) (lf 140753461313646) (lf 117110136348821)) (node (lf 1417381) (lf 105563585773596) (lf 1417381) (lf 1417381)) (node (lf 7449862223) (lf 9150593961442522431532) (lf 7449862223) (lf 7449862223)) (node (lf 13429788193594314407980) (lf 1153057309192093790) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 51129505521685) (lf 3342687) (lf 51129505521685) (lf 51129505521685)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376104027) (lf 9298167936022699835476) (lf 6376104027) (lf 6376104027)) (node (lf 132507057856689) (lf 6493947545257412608012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 53330676293657) (lf 14362894422) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416524441) (lf 9150548914451132366872) (lf 12416524441) (lf 12416524441)) (node (lf 1008928926708973726) (lf 12013633548) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1153058410315186360) (lf 140747018862606) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020102025499227553884) (lf 8117288049742616723476) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 1008892084880957468) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12550840477) (lf 9371702679952213475356) (lf 12550840477) (lf 12550840477)) (node (lf 141302345490593) (lf 9530433550) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112160656171140) (lf 141304224751809) (lf 108862657576996) (lf 112160656171140)) (node (lf 89464347826477860678582280) (lf 1026943873429831776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1597507) (lf 9150359772062875484200) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 13288128563) (lf 8121032805) (lf 8121032805))) (node (node (lf 13745439023113) (lf 3375413) (lf 13745439023113) (lf 13745439023113)) (node (lf 61026049777679) (lf 95668786282536) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241820755) (lf 9150449853951027707962) (lf 6241820755) (lf 6241820755)) (node (lf 61030076833839) (lf 6493920521460625080328) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 121506572181645) (lf 3309935) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622757) (lf 138553498501216) (lf 12416622757) (lf 12416622757)) (node (lf 68725718556701) (lf 8855464099248444571744) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056403) (lf 8117360102938608271372) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1409392645) (lf 2089087) (lf 8707854076080038838292) (lf 1409392645)) (node (lf 55528357437477) (lf 1116999921246863400) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135012671697354924) (lf 8855392004271011168284) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 59930162520101) (lf 891811142442729492) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1543675923) (lf 3547567) (lf 127555160834096) (lf 1543675923)) (node (lf 128104984289417) (lf 1135039060579942512) (lf 128104984289417) (lf 128104984289417)) (node (lf 860231) (lf 9298113868637915480104) (lf 860231) (lf 860231)) (node (lf 136905372803241) (lf 15838576691) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 828746454143238280) (lf 3375425) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 8265096213702441074752) (lf 122609976533143) (lf 122609976533143)) (node (lf 1080995317913796782) (lf 8117360100739585015816) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88521357615247) (lf 3375485) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515671) (lf 6346382606463792283672) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 9372081023002843512934) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980582645) (lf 9445795892225754628108) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2617368583) (lf 70927023841393) (lf 120956614574106) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 9298194926834138529820) (lf 12953575599) (lf 12953575599)) (node (lf 1099005867797004452) (lf 806234503990509600) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 46732801187861) (lf 3178773) (lf 129757136912476) (lf 46732801187861)) (node (lf 128655344124076) (lf 123155503644696) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925315) (lf 7822257251347178405932) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 1044956071842349148) (lf 16846282987) (lf 16846282987))) (node (node (lf 981871590655615122) (lf 3178845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11215908654132681343016) (lf 116560312827956) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 794709) (lf 9298276011418640646208) (lf 794709) (lf 794709)) (node (lf 132507192107241) (lf 78074720927756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191075032088930599054) (lf 10469531676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120639541) (lf 9371783742546483036184) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 990890333439754248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2023655) (lf 8191093037137563779086) (lf 2023655) (lf 2023655)))) (node (node (node (lf 92919001325701) (lf 70926621089857) (lf 8781388857392947822624) (lf 92919001325701)) (node (lf 11745419399) (lf 1008922871206674499) (lf 11745419399) (lf 11745419399)) (node (lf 11806492703664302850080) (lf 8855301933377975222302) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 9076843046387410583718) (lf 1112510065246175268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7822230218758660702340) (lf 3326241) (lf 8707908158857985982556) (lf 7822230218758660702340)) (node (lf 1941677) (lf 125354795368476) (lf 1941677) (lf 1941677)) (node (lf 16107962572) (lf 9150620983040286703660) (lf 16107962572) (lf 16107962572)) (node (lf 139104127639781) (lf 1071986465699643500) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88521223397525) (lf 3457381) (lf 88521223397525) (lf 88521223397525)) (node (lf 1080969475564880044) (lf 123159530176596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376087579) (lf 9150611997831264501844) (lf 6376087579) (lf 6376087579)) (node (lf 141303419314353) (lf 8707556834106585333772) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10625756967207516225564) (lf 15436636262) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1414164371814629402) (lf 9372026936926361485336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 990890333708189708) (lf 1843297) (lf 1843297)) (node (lf 17114833147) (lf 8781641049076476379150) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597573) (lf 16980599021) (lf 9445453623052120358932) (lf 1597573)) (node (lf 2617548835) (lf 1135014318951071772) (lf 2617548835) (lf 2617548835)) (node (lf 16980074653) (lf 9150359765465805717532) (lf 16980074653) (lf 16980074653)) (node (lf 17248821409) (lf 999877190588547086) (lf 17248821409) (lf 17248821409))) (node (node (lf 1171471) (lf 141303956250817) (lf 129753378816036) (lf 1171471)) (node (lf 128104447402149) (lf 1135030264486920288) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 9297942731852075089960) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 14764703795) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214797333) (lf 3506485) (lf 2214797333) (lf 2214797333)) (node (lf 11879702695) (lf 116559507521576) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 9150539925943575281722) (lf 121510330785941) (lf 121510330785941)) (node (lf 110620845065368920025317422) (lf 84671522357256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (node (lf 12148056213) (lf 136354743648356) (lf 12148056213) (lf 12148056213)) (node (lf 12839492372788973043740) (lf 9372026976508780085344) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1728691) (lf 127552744914956) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000343173) (lf 141304358887647) (lf 9445777882225291624468) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1026927928967725100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671294636188) (lf 8855401011470265925660) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 107598678076773038304280612) (lf 1071955127537877012) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5570224147) (lf 3178765) (lf 8560280138883256778800) (lf 5570224147)) (node (lf 8560081976655523119240) (lf 1144050657881211000) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 180326886850568) (lf 8855464068462118993960) (lf 180326886850568) (lf 180326886850568)) (node (lf 1117020816129425576) (lf 15973376110) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 32437673631771) (lf 3547567) (lf 32437673631771) (lf 32437673631771)) (node (lf 8781505959783715618958) (lf 125355869110316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108007568553853078) (lf 9371900858127027437632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1974385) (lf 122054918258696) (lf 1974385) (lf 1974385))) (node (node (lf 122606352326807) (lf 3473789) (lf 122606352326807) (lf 122606352326807)) (node (lf 1466519) (lf 6198817661073102192664) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 9372081032898448162936) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549861) (lf 81373390077966) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208302727) (lf 70927023808609) (lf 130852219371546) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 1116999922052169780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 9298275991627431346204) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 10738393120) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371656237060) (lf 3326229) (lf 129757271130206) (lf 83418980840616371656237060)) (node (lf 26941055082509) (lf 136349643374616) (lf 26941055082509) (lf 26941055082509)) (node (lf 1941709) (lf 8412670155297269645356) (lf 1941709) (lf 1941709)) (node (lf 1941613) (lf 1062970466325332060) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3293533) (lf 1286173) (lf 1286173)) (node (lf 11216124835161333661736) (lf 123157785346106) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 696345) (lf 8412679184486756958292) (lf 696345) (lf 696345)) (node (lf 141303419363561) (lf 6493920523659648335884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8191210140077751713934) (lf 13087637548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639529) (lf 9150449835259330035736) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 1062947927477813256) (lf 140202833862871) (lf 140202833862871)) (node (lf 113643749955258445950943288) (lf 8560081961807954444302) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 756688309476966532) (lf 116061638510494949099438144) (lf 108862389141536) (lf 756688309476966532)) (node (lf 1384489) (lf 1080980471888609364) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 9150539910550412492830) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243941) (lf 1153019921904435236) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2080563219) (lf 3227941) (lf 9445795936206219739228) (lf 2080563219)) (node (lf 130304007577765) (lf 138548935098396) (lf 130304007577765) (lf 130304007577765)) (node (lf 1966304) (lf 8265096203806836424750) (lf 1966304) (lf 1966304)) (node (lf 139104396091565) (lf 1153052358504087662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86322065875085) (lf 3424615) (lf 86322065875085) (lf 86322065875085)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 9298194957620464107604) (lf 16846135515) (lf 16846135515)) (node (lf 1007733) (lf 87970325725196) (lf 1007733) (lf 1007733))) (node (node (lf 106113677910173) (lf 16913031292) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325083) (lf 8264852999531353325596) (lf 12819325083) (lf 12819325083)) (node (lf 8657838175) (lf 1044933529236733964) (lf 8657838175) (lf 8657838175)) (node (lf 17114816747) (lf 9445777878926756741134) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 8707556838504631844884) (lf 155655)) (node (lf 106113677893785) (lf 1035935126880305176) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325083) (lf 6862945485923151052828) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313249) (lf 693632411363393550) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 221195) (lf 141304358969585) (lf 130852622024736) (lf 221195)) (node (lf 31338833158153) (lf 1035945575126450262) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953460897) (lf 9298194927933650157598) (lf 12953460897) (lf 12953460897)) (node (lf 7584161895) (lf 891811144321777712) (lf 7584161895) (lf 7584161895))) (node (node (lf 10671546515) (lf 3359023) (lf 10671546515) (lf 10671546515)) (node (lf 15906218149) (lf 117658348077086) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 9298276001523035996206) (lf 14698586323) (lf 14698586323)) (node (lf 8855504637150434525356) (lf 8190984947447971807240) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832345243) (lf 3260781) (lf 14832345243) (lf 14832345243)) (node (lf 1466531) (lf 136353804124246) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 9372062998708729348180) (lf 14698569883) (lf 14698569883)) (node (lf 2007251) (lf 90169349013516) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597587) (lf 17249050861) (lf 120956211920916) (lf 1597587)) (node (lf 15235063971) (lf 878307491728326696) (lf 15235063971) (lf 15235063971)) (node (lf 16980123821) (lf 9297996768450533867548) (lf 16980123821) (lf 16980123821)) (node (lf 15772459235) (lf 1071955127135223822) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044522893318) (lf 9482770506747171569856) (lf 8707854084876131860516) (lf 81605370723245044522893318)) (node (lf 97318121808009) (lf 1135032463510175844) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768159698950) (lf 8855301938875533361192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659625) (lf 14899634270) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520954929289) (lf 3473719) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221927) (lf 131952670539816) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497172) (lf 9298194943326812946490) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203907735783) (lf 9445453616455050592264) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 34636831121423) (lf 3375481) (lf 34636831121423) (lf 34636831121423)) (node (lf 516153) (lf 136355548954736) (lf 516153) (lf 516153)) (node (lf 139103053766869) (lf 9150666049822886068324) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121131093) (lf 8707854071681992327180) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 738671712145571973) (lf 9445881521099734106334) (lf 8117288053041151606810) (lf 738671712145571973)) (node (lf 99517413531813) (lf 1144021519279570988) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 12013748250) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10403111059) (lf 3326221) (lf 122059079008326) (lf 10403111059)) (node (lf 12550791341) (lf 94568200896536) (lf 12550791341) (lf 12550791341)) (node (lf 876611) (lf 9298239969427482083368) (lf 876611) (lf 876611)) (node (lf 7315742819) (lf 1112510067527876678) (lf 7315742819) (lf 7315742819))) (node (node (lf 85232590957989897410068490) (lf 3162443) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737416622121) (lf 139649520484396) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 8855446067257749012544) (lf 5839167513) (lf 5839167513)) (node (lf 62129856913457) (lf 8117459179931387346952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122606218076311) (lf 3441023) (lf 122606218076311) (lf 122606218076311)) (node (lf 2023591) (lf 7822194189957278826520) (lf 2023591) (lf 2023591)) (node (lf 69825498701855) (lf 738665113665699848) (lf 69825498701855) (lf 69825498701855)) (node (lf 16443416757) (lf 8191048001141289992206) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 70926889590897) (lf 8781650062872800903194) (lf 13355901063)) (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 1112518861070893088) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516071190661) (lf 3326235) (lf 140753058660456) (lf 99516071190661)) (node (lf 1450157) (lf 94568469331996) (lf 1450157) (lf 1450157)) (node (lf 6375989319) (lf 9371909854331165917228) (lf 6375989319) (lf 6375989319)) (node (lf 68726792429613) (lf 1112516666208354398) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51129237069845) (lf 3277151) (lf 51129237069845) (lf 51129237069845)) (node (lf 132504104607919) (lf 123158187999296) (lf 132504104607919) (lf 132504104607919)) (node (lf 991257) (lf 8412724220483030745172) (lf 991257) (lf 991257)) (node (lf 16175194289) (lf 9445399575458545303564) (lf 16175194289) (lf 16175194289))) (node (node (lf 35736342732825) (lf 13087801408) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526441) (lf 9150539907251877609496) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612319) (lf 1112477078286237708) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445854497302812360888) (lf 127552879132686) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 286739) (lf 68727329366109) (lf 6493974571253223391252) (lf 286739)) (node (lf 864779649745649816) (lf 1144021517937393688) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953542813) (lf 8855193845887406506012) (lf 12953542813) (lf 12953542813)) (node (lf 123710025212065) (lf 738668412200583182) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1206988891270258698) (lf 141304358772929) (lf 96768029491236) (lf 1206988891270258698)) (node (lf 89464347826477860678582308) (lf 1135024766928781398) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695649) (lf 7822194198753371848744) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274537) (lf 1044933531652653104) (lf 7047274537) (lf 7047274537))) (node (node (lf 14429642887) (lf 3260721) (lf 14429642887) (lf 14429642887)) (node (lf 61026184060967) (lf 138549069316126) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698569875) (lf 7896161325630509187124) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 78074452492296) (lf 1957999) (lf 1957999))) (node (node (lf 10805813389) (lf 3211631) (lf 10805813389) (lf 10805813389)) (node (lf 11363716797751741530148) (lf 126458870415456) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057749) (lf 9150666042126304673878) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023635) (lf 8781388846397831544844) (lf 2023635) (lf 2023635)))) (node (node (node (lf 872488965) (lf 16980549853) (lf 130851816718356) (lf 872488965)) (node (lf 1351717) (lf 1026927928699289640) (lf 1351717) (lf 1351717)) (node (lf 16980025501) (lf 7896161312436369653788) (lf 16980025501) (lf 16980025501)) (node (lf 8634112179769926238370) (lf 12013699092) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11678236815) (lf 3162371) (lf 108863462883376) (lf 11678236815)) (node (lf 128104447385737) (lf 1135033563021803622) (lf 128104447385737) (lf 128104447385737)) (node (lf 126457193447558) (lf 8486457129393218813992) (lf 126457193447558) (lf 126457193447558)) (node (lf 136905372803301) (lf 15570722920) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 101715631349897) (lf 3440955) (lf 101715631349897) (lf 101715631349897)) (node (lf 11745419407) (lf 95669054717996) (lf 11745419407) (lf 11745419407)) (node (lf 6376054855) (lf 9298276008120105762874) (lf 6376054855) (lf 6376054855)) (node (lf 140203773485231) (lf 8191093033839028895752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86441664369572614550765582) (lf 3473785) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515699) (lf 139654620758136) (lf 1515699) (lf 1515699)) (node (lf 139103322218701) (lf 9150666050922397696102) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389566517) (lf 8781650055176219508748) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2617319431) (lf 9408965512754617893054) (lf 8707601877799440515098) (lf 2617319431)) (node (lf 125905424130181) (lf 1144021519413788718) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 9150611967044938924060) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611234) (lf 1112511164086730778) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1220629) (lf 3260687) (lf 140750776959046) (lf 1220629)) (node (lf 15772115119) (lf 105563317338136) (lf 15772115119) (lf 15772115119)) (node (lf 1794253) (lf 8264952087519248678956) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 1112519963132674118) (lf 16846266603) (lf 16846266603))) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 62125695672361) (lf 126455514972206) (lf 62125695672361) (lf 62125695672361)) (node (lf 991319) (lf 9150666030031676768320) (lf 991319) (lf 991319)) (node (lf 70926084186161) (lf 8707863076682223829000) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606218043535) (lf 3309953) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543157) (lf 9150395792063801491480) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 9127780360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 974951) (lf 8560009904213916385294) (lf 974951) (lf 974951)))) (node (node (node (lf 2751668233) (lf 70926889525313) (lf 7305649331493499338784) (lf 2751668233)) (node (lf 15503532199) (lf 1135014321366990912) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664705568816) (lf 9371720695450234617886) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407143297191) (lf 11006828580) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6641530511650192507012) (lf 3211553) (lf 9445723866517553774662) (lf 6641530511650192507012)) (node (lf 11611185293) (lf 116558702215196) (lf 11611185293) (lf 11611185293)) (node (lf 6375989263) (lf 8486529189186280128556) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 1062977067421630568) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 51129505521677) (lf 3514795) (lf 51129505521677) (lf 51129505521677)) (node (lf 864788446912544936) (lf 138551351017536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241869907) (lf 9371954912317672259668) (lf 6241869907) (lf 6241869907)) (node (lf 17248952557) (lf 84671790792716) (lf 17248952557) (lf 17248952557))) (node (node (lf 10625612834976808796184) (lf 15033172035) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16711622825) (lf 9150593950447406153752) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479582) (lf 9396215820) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8523849851) (lf 8117459183229922230286) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1106053) (lf 14020102025498824900700) (lf 8560009907512451268628) (lf 1106053)) (node (lf 1008911880453079192) (lf 1008913529384468508) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16980074677) (lf 7895981168451274506268) (lf 16980074677) (lf 16980074677)) (node (lf 17248821469) (lf 16577052686) (lf 17248821469) (lf 17248821469))) (node (node (lf 112161729912964) (lf 141304224686305) (lf 120957285662756) (lf 112161729912964)) (node (lf 89464347826477860678565896) (lf 1080987063388209219) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 581699) (lf 9371720700947792756776) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 13289021510) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (node (lf 61027123585039) (lf 98967321215016) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995624981) (lf 7896161328929044070458) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826438291503) (lf 81372987424776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (node (lf 12416622741) (lf 139653010145376) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861204) (lf 9298185957018279116896) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056371) (lf 108861046964236) (lf 2056371) (lf 2056371)))) (node (node (node (lf 2483134469) (lf 70927023726687) (lf 8781641052375011262484) (lf 2483134469)) (node (lf 55528894308389) (lf 1135014319756378152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135012671697354908) (lf 9150539909450900865052) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 59930430971941) (lf 1044933529773604884) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1812111379) (lf 3383707) (lf 129754184122416) (lf 1812111379)) (node (lf 128105521160329) (lf 1144046255204073539) (lf 128105521160329) (lf 128105521160329)) (node (lf 581641) (lf 9371900844932887904296) (lf 581641) (lf 581641)) (node (lf 1117024664621465828) (lf 15839158380) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 828750302635278472) (lf 3408193) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16040452239) (lf 116559775957036) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951430) (lf 8855392024062220468288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144046262788374702) (lf 8707655911099364409352) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 105014166282395) (lf 3391869) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023609) (lf 7084252369413516525592) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 9298276037806919712880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712114405) (lf 9445804899425009385484) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4764852231) (lf 70927023841377) (lf 122056126218266) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 1026927929504596020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 9150666010240467468316) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 1112485875721568288) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 83417800140907063963435012) (lf 3195157) (lf 130856648556636) (lf 83417800140907063963435012)) (node (lf 128655344107682) (lf 125354526933016) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925339) (lf 8412580083304722071596) (lf 1925339) (lf 1925339)) (node (lf 1958123) (lf 1112516666074136668) (lf 1958123) (lf 1958123))) (node (node (lf 981886983952629915) (lf 3195229) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11216124826914795126824) (lf 126455917625396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967253) (lf 9372062987713613070400) (lf 8120967253) (lf 8120967253)) (node (lf 141303419363565) (lf 8117206980551277395980) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8191210140627843104918) (lf 13087506460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543145) (lf 7822284261949826400280) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195735) (lf 999897532694511624) (lf 123710025195735) (lf 123710025195735)) (node (lf 2023639) (lf 8707601871202370748430) (lf 2023639) (lf 2023639)))) (node (node (node (lf 756688309476966532) (lf 70926620958785) (lf 96767761055776) (lf 756688309476966532)) (node (lf 15503581351) (lf 1008922877850550356) (lf 15503581351) (lf 15503581351)) (node (lf 12953575601) (lf 7896161313535881281566) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266164902) (lf 999897534573559844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 3391779) (lf 8781695135152958406748) (lf 7822230220957683957892)) (node (lf 15906218125) (lf 126454307012636) (lf 15906218125) (lf 15906218125)) (node (lf 1835212) (lf 9150666019036560490540) (lf 1835212) (lf 1835212)) (node (lf 139104127639725) (lf 1112519965682810988) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88521223397517) (lf 3539301) (lf 88521223397517) (lf 88521223397517)) (node (lf 1080969475564880040) (lf 125358553464916) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8255135771) (lf 9298185950421209350228) (lf 8255135771) (lf 8255135771)) (node (lf 16175145137) (lf 8781343810401557757964) (lf 16175145137) (lf 16175145137))) (node (node (lf 10625756967207516225560) (lf 16107724912) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1414197357364863026) (lf 9372080980121890029592) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6510338141) (lf 1112510063635562508) (lf 6510338141) (lf 6510338141)) (node (lf 16980599019) (lf 8560289127390813863950) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204359) (lf 16980599005) (lf 90169885884436) (lf 1204359)) (node (lf 6644080675) (lf 1144021518205829148) (lf 6644080675) (lf 6644080675)) (node (lf 12953493677) (lf 9297933718055750565916) (lf 12953493677) (lf 12953493677)) (node (lf 1153045214564941984) (lf 1112511163281424398) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9961448981879698046982) (lf 141303956119745) (lf 130852890460196) (lf 9961448981879698046982)) (node (lf 97318121824393) (lf 1144037463741677664) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 7084360464600666636328) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 14765416540) (lf 7584161833) (lf 7584161833))) (node (node (lf 1677893641) (lf 3522869) (lf 1677893641) (lf 1677893641)) (node (lf 12819243183) (lf 117659019165736) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206549) (lf 9298113878533520130106) (lf 134705007206549) (lf 134705007206549)) (node (lf 110621361578709332567638062) (lf 8707556831907562078216) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18144022454287) (lf 3391859) (lf 18144022454287) (lf 18144022454287)) (node (lf 16443154597) (lf 138553766936676) (lf 16443154597) (lf 16443154597)) (node (lf 12839492374438441811996) (lf 9372063005305799114848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9224480056518695862450) (lf 129751768203276) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 8781713109969049321492) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 1035935128222482476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170596) (lf 1112519959777230868) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 5570256915) (lf 3195149) (lf 8707854091473201627184) (lf 5570256915)) (node (lf 8560118005452542083208) (lf 1144052856904466556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 745551) (lf 9150611973642008690728) (lf 745551) (lf 745551)) (node (lf 1117024664621465768) (lf 16577839214) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 85231410240267290920763402) (lf 3162439) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946281) (lf 127552476479496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014166282383) (lf 3539325) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564839) (lf 6346391613663047041048) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 806221308240166920) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549845) (lf 8117234003248553295886) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13355786375) (lf 70927023808577) (lf 140747824168986) (lf 13355786375)) (node (lf 8412526040113757855876) (lf 1135014320561684532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 9372062967922403770396) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 16577200160) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 86321931657363) (lf 3162395) (lf 130856782774366) (lf 86321931657363)) (node (lf 59926672416805) (lf 138548666662936) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679501) (lf 8486457131592242069548) (lf 1679501) (lf 1679501)) (node (lf 62129722712109) (lf 1112518865097424988) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 18143888236565) (lf 3342685) (lf 18143888236565) (lf 18143888236565)) (node (lf 97318524526761) (lf 131953878499386) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120868889) (lf 8855401042256591503444) (lf 8120868889) (lf 8120868889)) (node (lf 16175194345) (lf 81373255860236) (lf 16175194345) (lf 16175194345))) (node (node (lf 1318945) (lf 13087653934) (lf 1318945) (lf 1318945)) (node (lf 12953526453) (lf 9371810764144247308312) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 1071955126732570632) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956283625) (lf 8707655914397899292686) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 92369178402950) (lf 141304359002361) (lf 120957017227296) (lf 92369178402950)) (node (lf 22542605918217) (lf 1117009268907638868) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 9298113863140357341214) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 11811577904) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893331) (lf 3309861) (lf 9445777922907221852254) (lf 10268893331)) (node (lf 11879686285) (lf 139648446742556) (lf 11879686285) (lf 11879686285)) (node (lf 5839167571) (lf 8412670156396781273134) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 5903588682303826657288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 9150666041026793046100) (lf 14832853147) (lf 14832853147)) (node (lf 111830139851395718072385586) (lf 8117288045344570212364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123705863954589) (lf 17047249022) (lf 123705863954589) (lf 123705863954589)) (node (lf 16845889723) (lf 8855148809891132719132) (lf 16845889723) (lf 16845889723)) (node (lf 6510338081) (lf 1112516660705427468) (lf 6510338081) (lf 6510338081)) (node (lf 17114816731) (lf 5903651739295679725588) (lf 17114816731) (lf 17114816731)))))))
set_option maxRecDepth 524288 in
private def p42182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492a956c3f305a94aae42285eea55300fc09782ab01014a9e3b184fca54b136c951c61909ed4a863b1929f907a1cda94ec4df24f3010c93c529b89421e7a94cc03b01294a5e0898070a52b08941685293844a095293fc76324fd4a3e0bb928f01294a462fc859aa51f133c0aa528d8c3a485a901c4c3097e480a945c61d09f54a2630984f6a50f0c342338358a50b17d427b528385de463a938c043044a49c2940c58502b549fe30884faa4fb016405648c79266231a93dc38b022603ba93cc2ef013523c64c988f0a4ef26cc4ab52758dae1cda939c6d709b149c61778254a4df0cdc936c6d7234d49ae06191a0a4d300bc92f52678dae0b62932c0590155498e2c28154a4c300bc046525f8982490292ec4cf24b71f5c3e985eaa4b30894015525787761e6c3395255855601f2929c32d015949462008156a49f058491280b7240123964c988e4a49b07042f7524b907a17ba40cc81910461e7a924c05f095d491e142916ea48b13443ae86670e65490e176822504b1490691b808ca47f0be41b7523d93122572240c481091e0f2a91dc4cd24730e241c3802aa46f447c3765235850608ea8b6c02f051a45b2919c667095d48c6456872b114d48be19b80ac922325ac488522d89ca026a915d113095d48a615b812d00f9489e270915ea44b020c01a816b0115488e03d807907da04ca910c1bb037e0f2a90fc0350122447c375498992d6262290ec4d70bd91c9639284d8a437042429c51bf8fa6117c8df484b8fa6212a90cc7ef0f9a21543898838a42f1d8c27d48c9919226c445c5215876a0ec40ee52138c1e16ea4a7c94f099522ee4d288ba8fdb1f443f64985936626128a5c7d1229547068e08390a4230fc48a552098d6a4822446c459111a124a1fcc37d027a0fe2907c37d07f148361da83b103a527064e189c0a417470423752098fa20fbc3f352078aea06b40a052058782124a901c0b7028148060a091ffa24622f28fec5050a7524ee49d893d137d24664d689189257270c49551fb82d2400a8fcc6b1239547de35591f584de19d28f9d0111ebe058480151f1a052400c0d68fbca3df058480451ed8c821e7a8f5c0d3205547a60ec8390a3cf1f4435987e6a3771f448dd51e58f7a1be441951e38fa20fbc3da86b50fcd478635a899ca3bf118c39a51dd8d6209728edc28f226f0eb489b8902a3b31f041d2491f8eb6194245ac8b5123d0e461bd8390a3af1f4c3fa8846916722cc49683f6a3a7474c14a4905933624128eac939135726b44d551d3920a266c4d741d9922e26a20eac1d5078207627b4c1671ed147460f891cf917e47364d988eea3971ef437c864f23931e4c41951c7a0c23e940b0908a92ff266c4bf51c58fa21edc8e183b30fcd26763e887bb07ca1f9a45bc8b7133a1dfa8e1c6250ce9470649b89179372245a8dfc8011095248645b8921075925e64e18978a37b09dc3948676a3771ed43f34999933626627ffc16f1ffd46e63cb83caa36f1f141d251b58fa6118c425884d0f2e0c9c1e551b382d2058480a51b1870a1f4c400879e874b0e0c1d251af8fe20fde1be83f6a35b1fd442451ab8da2469a8d4c18d0431469e11282d2979b2f342ab8bc6a34b041409a48db9326236a8d1c5050a4d46862bf8154993f0f6c1ea8c9ea33f1f5c08285050a7146763e887b722ed45e61d69137126919663e891788ca71f54139862d0ce504e632987850cb104c609c83b5026136766a58d9d10ea367a8cdc3b1077e0afa8cccd4f1b6e21646dc5197837246560618154a3271f0c327519187da0b028c7c043223906260c4918d80820252184c30909ca010c04b518b89c601040ca8094a3130fac3f644af893a12ba8c3c7d107de1fb28c2c74b1b4d45fe8bf83c1109914ae1f383ed042d148e29187870a55460e3c187950a410bee17d8096a303041409b517f8fa614e43ca8846858709bc33b42bd857a0ecc161517787de1faa5f3d17717ce2fb42a08beea2fb03ac293517b87e21fb28bcc3f10fd545de5f08be90a8a2f8a5f0c54b0aae2f828bac6130be145ce13b86250ce545c63db87e48bd304342f484650a721e54425516f806e0b748b6c08d22d70d5c8b4c8bf1366242a8b3c0ab015a01ec03c810d08c20fb4889516586461cd28b1c8c312b7264c4ad516184e609c439a515f8da213628aec2f70e0d456e3b884fa91ff25ac47f515987fa06dc0a951578eb21b2c383515580ae454e18980a2a2a3161426c48fd806e23f4046514f8ebe13e2046c083011945363b58706a2971ed43f440a3810a028a8a4c2e92239451e19080aca28b008400d9143856a01ea8a0c3ef057144fe03d8079227b0fb415d513b87d2124a49fc9b1127d44e63a186eaa26f270c4905135854e01ea899c0290042199c2575131823607c2897c057014544b6157807aa25713743ac84f8a22f11943fa9116a25322f4893c9b11191449609383caa24726c446f512191c226cc465511f931225ac462511d89be025a47ec23d1182269447e511b89a213da88cc58f0f5a204a88bc7d30bc2220c425511581be039401551138faa09bc1e5420787d2081c09951118fa61cc4887c2770cf144361378672a21719f4310863ca2130f3c1bd8239071d441e082853885430acc15083ca8967019c2595105879e11ba32fc6210cbd0906120824900552f3e1e783d9179d) (q (ReplayFast.packedGroup 6 0x1f6c6b553af8eda192438353ad861a46aa9d5c83d24894ea602f8078a74f02dc0b38140a74b0f2c9d1c107021600aa9d0c8e5119e02829cfc0b702814e76406874f0de14e6e00f8078a7331e6432b53978cce12aa08ac11500e14e562fb8598a7274484053539180be00aa9c7c0cd00554e36406874f0dd94e2e16982d504360fcc00a88e302894e264aa8598a70f4cbc03b53858096454a9c1c6670d75198e1138662a70305d48ca537f856a4df6094807ea6f71e5429d5379863e0f2a9bbc77f050e24a29bac92d126d4dce02c933aa6e31cec2f8865b0a5a129a9b7c321015d4db6111802aa6d715cc0a149c9926227229b4c171006a02429b3c4c90b354d9600d82d2a49716149255363824e26e29b0c65b094d4d1e0229346a6bf017c03d535ba24615cc9ad8140a6bb448c2b9814526b7004449153598ae64d5e05b8144a6ab00bc04553538dae4afe3338734a49f15d44cf522986420dda90fc04b0141486e1709260a40f048c09583ca8cc7190c331862ea403012c05151b380ca48ba8bfc93b102545f603280b08cd314bc253427b8cd209ea8b3c313225d44160d6899317c3001c05049cf8d8a0c4c38f49cd80ca48ca4e1c07f13730a7c15883ca936f019405549b3809622f489380a29363017c24e933e935b01648b349a5810e493a4d1c15f257d2686041921e933f00d4900499b807a48a24c9c087240d26360b291b292df1f1c8be49478fa645fa3eec56517c1197e3e7865e8cc31f3c33043f586fa0fd23e5c7cb0fb920ee3e6883a90731f3441c44a7892e129a0a3c087028d04fe043813e828b021c0a24143810e050a0a0c0870281029604280a4871b0dec1c6438f86f60e3a1c9c37b0725027e042809e814f021405340a1810a028249ec4412209022e041808a811f020c047409181060242110c93d044124c649e8930926726b44a348f9935a23e2480c9331201239e49988e691bb24cc46e48d39266234a493c9b3124d23ee4d988fa91d325bc4744975933625d24b9c9b9133d22c64dc88b092d726e44db4961937225ca496c9b91259241e4e1890692a725ac4e749519326273200ac9a5002925364d28952928326944a049239362248a457c9b1115d252e4d8898c929326c44b0477f93461dfa4a3c9a10efd140e4a885028997252c26549279292132a492c94d0995248e4a384ca875b249c1d648f9924a0eb247bc9230759088647c8220916323dc110401591620052457c8af002944be2758085225d48463e89210a433113c90c51f58faa47d28fbc7d523ed479e286921aa35b1f4c8d651c587de479a8dec7d523791a9635291c4a3871f548e14c9f87ba327a2f4c7d30bd145ee3e8917aa2e31f448b851898fa246228bbc7d122ed45ce3ea917285871f5416144ab893a12aa259c49d0965211e3e98846979f0f6c5e7484f8fa6213a424c7d31091144624f85108fd71f443f547e78fa21f9a3f2c7d10fc921363e9884c819b0e2406647e98fa21fa233ac7d50ce9443e3ea910e8cf31f5433c46718faa19c2884c7b1221144363ea910c8ce71f5433946778faa19da258c49d096112b624e84ac8c5f128431751078fae441a29bc7d70a6d14fe3eb853e8a731f5c29c453d8fae14f292bc79124ad478e44891e2a3570bc48d5519d8d6646729a8c065228d4d3e38f85d3269b26444b3c99312cd48060418165016e4804048534b80be44d601f9134a6930b948d35347879604ac1cc80eea68b0b9412c5343906e36e2992c57d26494d063ed8ba6a67f00fc92c533d80be4cee0949339807a01e2192c325079526564b58994a66f0b9412b5335906e1c7a999c31f265f016c997447d88fa0cac1bb533185d20262997c05d07954cb6362871e81030ad403fc07f002e0202995c6d706460b4a994c4db0c2e13ea12fc2ad0795095e12f801b04ad0ce6031833901594c9e0e283caa64b15ec3cf5323856e0f2a990c3f1115524a61d6893d125123864d988e0a55f1b6495751cd8b3607e44abd1cd12ad4c7e36086bf0c4a19e2987c58503964c3a98ec75f09f922fe4d988bea637137c27c5319901a2dba98bc49f09b14c5630584f6a62715e42db531187ce0862987c155261b007c055530b8ffe212a984c61d09f94c1e017828d011a45a41ae530585921362981c33307954c0630984fca5ff20fc19d8736a5fb1f5c030853ca5f712d47f852f989be13ea97bcb7116ce21745b652f58c0e166a979c3370dae0b4a29dc7d70a751b563cf86d509421362978c28d06b94bbe36d879ea5db089416b497d935a25f2975c6d705a9244e4998912a577005c95d52e98a0a1e7a973c7e30795267e4cf877ea5cb044c0f752e38042096295dc02104a94ade19b86d7256d30a62a98c2891bf048456741f391be4aec0f952e1861a067405744c38986023a96fc6310dd54b760f7856303e94b6e26f84f6a5b318240fa52d78202488a96ac161034217fc969c12103e14b4608e803101b14a1e45492870e6d235e4d988d6a59f230c966c8f103f14b2e08e80d8a5931d7c27a48d9934a2362963c4a10db21362962c6db25871b643cf52c18ee613d295fc11b240607bc95ec8df257726c447652b9866e49d2909c579242523d649988f4a3fb1f5c8fe46d58daa1b4c3cf52b785b2008405852b58372498a959c02709b14ac62c28156a55f08b416c524b8c2a) (ReplayFast.packedGroup 6 0x26fa628c68d18a1348e3468d22aabf24ac4da46878d0e1a6c34f8cc2aabb135caadc7d50fa61ccaaacc01b05ad555e03384aeaaab01140774e8f818203ba743ce8f096a3a1a3eed0b30fba3f62aa9c539021e12baaa8c6371cd9553e05b87dc97cf0d64a4d912e8fbb500489089928a9b2f9c3ee954f0a9a151c6b5554f9ac215646c547dd8abe1f742a98d5aaa9b388c8978ecaaa97552caa6869f0d2632faaa6d54b198a1a646d3554b8d361a8434a8cbcaa93432c25c8f40aa8f146ca9e554582f2543aaa1c2e10e861bb2aa0c19d0bd954fe5f08140aa7b05c4a84953ba2c616622dfc05f095916e62dc84cf0b7d54e626f8094aa6f0d644858909117e449c0468001013d518e1899462aa6b0584170808eaa6709d419e953188c2118c2f7552f89ae054416c410b8216040403c513d80f201ec135913caa5b14bc2fb8d5aaa5720dc2e9552983324cc2a93c019012948de91b8090a74f15cc9d3552585ee548e36882d6aa43146c9ca551f8256123410c551d906e3122a8dc1b5015554660da9264aa2f13948c65515825a544e1cb80eeaa232314468808d00020282a87c4d1099e1004a86c1592a17009416b5509806a05c4045545d8236057c05b80d911aa449c891945caa0f030ca82c40102b151be272946e8e1b095412c86af13391c1638284d10e19540e394950184ee19ca138c02b247209c41e547f78fee1fe426c54ff87e204daa7ec0170042097219dc33b29f706fc05754f980be48caa7bc8ab11521ed48bb54a7806e18dca5354f58dae4d22a79c7f5110620caa78c4db0c3213eaa77c7f3241d53b63d68595102553ae03280aca9d31fbc41c54e7a0fe203484248819102118c39591aca9cb2164a71c44708e153863c187870bba14e41e0884aa9bf1c9442454dd8f021e3c29351d5a3aa11c2a6dc6cb0e1153663fa884aa9af1daca6ac4dd09e94a462b69290a9a715e426c54d1806e0b8c04654cf8002022aa66c63711f9532e232884ea993201c38454c7830a02629fcc51127f10bee02182faa43b48742f5846510915316482891aa8e351c48ca54c389ae1c1aa60c17b0afe16daa5fc041032a026aa5ec02f297705bc04554b982d215cc2cc44cb899652de4ad8596a32f05d48cb46b98fa21ae2a5ac1c1015552ce9ca856d28d152c626b8702a95f12441bc54ad833e0282480c901131552ae4c286eaa95300bca53c6eb223e0232a52c573124d528e01a808ca9434ff43cf549f83c20d62a4ec357014a526e8938908a93318342dd54978cd60f2aa4ad127290d524e2c281daa923234c4a753f18dae4fc2a47c0c107954f4e27293d2a91b0ba4a4641cf839e02aaa46c321012e02b4268948b80420b4aa44c00700e151962c19464924b2624492548780ae13ac0505485a2464ab40a1548392560fdaa2bc12128ad52062e7852d095951fe18980a4935b017c25789ad0959515601d9454a2a713c48a9547d901a181c2cf547b87aa1f2aa3cc19d028151de2dd85b70f7e1fdc3cf5475816e50ea22fc80108be2122a39c19d243d51c622e8158a8df0c0c04b5179a2f211baa36c1a90bf650b2a35c8dd129d51a64ad84caa8cf4edca1088d312bd519636d84d8a8c7067c27880a528c31c74a2fc99511a151760259202a7a323849e852d7a5ae01e2a2dc19f243d5166a1480a4a8af012ca17545585d2025aa29c52f0b9d51460ce9194a89f043429e51398d8a44e2a26c059228d4c8e1519322a71315cca1d85fb22464e22a25c579244d51262768922864b02ac19280aca88f23744af54458a3a4fe2981c32f2605510e2a381f0864b1184192450d8a1a14ea9dbc5fb276d51060c080c302b150fe2bc85b4926315b427685ce8eff24c43bf543d8762075aa1dc1a10aea0502a1cc46706e14c9e0e49326a86f15cc0cf8141257a07c29d0c573033e4e840a05435825a4cbaa19c02104b54b2e28d92caa86315542ae81f081f3127407c542f835217fca16d421285707c4a14c8f1119d509e03483caa84313bca10542582622b02901c19f24060282a11c0b701b150860d480a0a83f015c275941d833e0584a0dc0a12252022a9a2c22526895066270882b0a3e16f2a0bc3e3026d505636b9150a8270b4c16b826b08b60cf2a08c5f90b2d236e46d88c2a81f2364471540d85ba0232a05c6bf0df21af2a04c22d0c5d4f963dd93e4a80f06b44cf540587ce0aeaa01c31d05a5500627781ad01494ffe121802aa7fb03bc3e380f0a7f70704932461b8c3616ea9fcc6cf0d9a1e7a9a1c7db26854fde05b816513254fd61168654a7e74c943cf86cf09b14fc619b82d8a7df249c4b153ed8f3214e2204c589081205629f5c4ef24014fa61758706a7cf4ef4464c8c900e14f961f287e8a7c7009412c40f98d961362079c0f9003203ca9f0c6d105d60b4a9efc5870f3d4f7619b91aaa62f1384381882b10364c9498b879ea7b706d49c053d982ca4e7a9ebc2f10e0d4f56272803b27a70bdc04b53d192c6173a9e7d129225d4f3645f8090a79726e403b53c9919622fc04745e38a16178c29c53c7a25202429e2c8ad11561fd442753c388be200442751ed8c8e47b24bfc74722d90eb64bf83aca78302ac03083caa77f141429c53bd89e24e129ddc8e509954ee62b98144a76f15b42cc5125825e44929cac56d27294ed6463808aa76722f404553b18c06))) (q (ReplayFast.packedGroup 6 0x22ec06b935900e20e2c1f9828308660c1484e52ad96ae42dc5e28fe911c64ab40b39661a05a0104a9c52ada1d62e848428b57216e2f147f488e3255a06b486e86030c262bca956cba1210a2d5c85b8bc51fd2596c471804b277a027c95690e8acb7232c47093a7205a564e26f8188a55b0c3417986d705a6006c26f809a97432d5c85b8bc51fd2238c0cf8163174243ac303846d2c2e07d4186831311de43a447082f30dae4ab48f04ba182c62f147f4819f0096239490f93a111a202dc48889a3a05a01045ab90b7178a3fa426f8763013643a4189965a91cb13c43b190e891c7012c0ae818f03264214816819f174200c408d80b711c623949d088bb119e268c0388347013d2f1626f8bc4a53b119c21a4bc5a53a0664aca8bc4a53b564c842929d0c325982ac9d29d09c649e494e84e316ae42dc0ef806b213a0a0c04a918d002e40b408d8131096e12ecac98ac4a53b4a745e2513182da44c2b30c4df2b2a2f1427184f6978b2f1484290d509be13dcb3085f500ca53ac4db84af095a0c340ce87290a5a177c87490dd09da15b42e7896912da244447a965b2cae0262b31c065136e12b40ce852d0b9d2f1686a8b57216e427414184df09ee06248168523023e146c25b84bb2196438c03289b7095e080c3558bc4acc312dc865565f91320862b2ed0d5205a4e9c82d565b96ae42dc39e82db060a59661ab82832139595e0ae81f10236064c8165655823a07c24d6d4eb136e1184186806516ae42dc39e8eb7095e26b413b802d007600f401f8f9f205a4274b2a807f04fa45bab2acb57216e0b7439e8eb71d764494842816b01222314488835706b20a1423690e30ee643aab21d6430145594e20382d0aca3134416b564f89aa00aa196c32d29d5593641b90eaa6cb0ba49b2564b80a6068c05056498226084ab23c0c32702161c8d09645a7fa14840784b5796ae3d043bb9624a5c7005c971564391a2265438f56398042194c2574b5796ae58e403f5641807e4d12b1fc03b229158f632d865d2492432ab1cc7770ef22d5cb1c563b8c4a19c2b1cd0eb21c645ec25a87db2196017c03d803f165204e434c8b9cac6f163487590e3025204bc81687ed0a4605c430187db0a3635ac1048c36ac6b25b446980a0ac67438cb18c4b5219558be168962d804a0562b13c4010186135c0ac5593a196564c87151e18ae6067c0a14ba18306064c82d902d033e02dcaf24b5786d20d943bb87790ece438c874962721960b0c32e8b3f09723d04153909d02722e6411c8b5723c21a545d0562ba4fa3fa2b14c03b2239589eb128f4100be12bc88686530c560b4ab12c4bb21c5588e0ad802505a15886189961fa2d6023ab0ec573133d586e46588bf2a11586627181852531585e0cf81f511de23b44709127014a027c25f80070281585606381b302a9584e179818f0125584601e82db05ba427411282af2c1f0e7412a560dac1a0b6c16e91a7213958360468037213a582e17691a6ac13062c245843cac0f0a6c1118254ac0b030409280f4ac0705a40a05601886a10cc403815d0b36458c04755ff860e1b44aef55fd8c9a19143cf534f815602b40ce830d269d57ee0ff89b6a987133ca6155f987c603ac09a55f784ca19863108660abeb100416a52b38b12101495955f389ea17749cb55f18ed657be26e84f8abdb19343229324a91b0bc4976536586424d9404b801701594d9619084d126ca5232af5c25904ae089c1cf879eabd313941858098abcf016496b926485f7137c17d55e58ae6058c0a055e380765786179911ca90315b44a491270bf650840d480492901577e112840105ad577627084d70de616f2aedc2e10119576623695b2abaf057404544818156085c03080630901575628295d3821a14e2ae8c6490e09573e03c84ad020a488aae6c59b276b4ed44af55cb8b0a14c40658510ab931374308876f09e954eea9d8090ab8f07044db55c5a3fe022aae1c483054a0de2ae0c16f2b7f54ec04755bd89be4a62a13c067284d56ee88288bcab7334d42ad85551a9134d669a85611a7156de027892099db009400d80f499b733b42af8cdaab6b089412e55b38c1207e21c9d4c5072556c624e84d8ab5f046c0fc55ad80ca12b2ad5c1050a7556a61e083b1026d569e4b089a8a5674acc0ac5433802e50caad2c04501ea568e012825aab4350cc03b559f823a2b42acec7890f024884932559b95822ba40698aeeab3301444575597835a487aacac04305de025aac9c6ab095d56462d587bf1065563e2f0958d88ca2132ac5cfd11fd218dc7f340e989c6066404d40e381d2038c015454d8a721532ac4c1910871561e08081dcaacf03acab35585896e432207fc10301fe00aaac1d32f0055560639484aeaaff0cc419a83caaafb20a42dc4cbd850a32f2abdcb37158e157c5a1533f89a64cfaabcc6371f3955de7f490dd20b64416891912709de44123eec30d0fb955d685981ad1fb155ce56d8b7b0abe2e9a3abc75729b555c63209324aadf12d47cb556d896a3f82ab5c109005555a61c3822d2649559e3e383a4904320843e185b8aacb012c04f556388c211749334bef8fde53a44098bed92d627125f4cbef2ac62fa42b08becaac7159c2b18d8a97df15242a7855117dd092612482baaac3015c27580a6896719b425947dda0a21f7405b9022a8f71ea4a3d49bf916a) (q (ReplayFast.packedGroup 6 0x1dcc87580b109b62d5c85b801700420184031821308da4a8c8424213934622e47cf8b57216e1cf475b8ebb01f6427417692f1035f0f2c98183fb05a103ee14182dd06b902ee18680ac816322e47cf90d516ae42dc058902d2a1222f489380bb1fd24ef49c290e8817758943af8b57216e22e47cf9509118623c40b890e90176416c0d7801f0ee643ac07d81b502f207962008152835f22e47cf9509118623c43b990eb015606740da90850c0e44c205dc8b91f3e542445e9123118e05c49d3857326b206741f980bb015503ee842860708da56ba05dc9a316ae42dc45c8f9f01061cf401080652196125c274894f0d860b6416b82ed061a0b6cb2c40b1a1aa2d5c85b882301620a0c176909c81632d5c85b88b91f3e268c16d873d06ae0d74221830d24c2230c4ad88c1117622f489188c511fe033c01780831d723ad4176909d232230648fc905b02d215cc10982d924ce1b0c8749621061e3fa405d80710092001ca3c80b0817715cc89183d9017623e449088eb122a03ec11d800f0026050449181e509da06ba07dc3910f661ebc2ce40bb817603ec0a051f982fe541a60cc0cf005e3ae475a80250436006c47e823b07160f3c3d88391122a306c0388113183203bc2b9817f20b54646176909d05b6033c0178eb91d6a135c2b5821305b2009410d801b11fa08ec1c583cf0f620e4448a8c1900e2306e02695b69833044c07780f502ba062c289908503da56fa109c46705b600bc1f984010826106482d8169028605140ce800700e2044c0f280f3210a144c10985f52b7d208e45c8f9f21aa2d5c85b806b0e7a208c26984d70ad64a5c60c90cb00a2464460d916f002e008484e839d04aa53f4358954921c5464645c8f9f252e268c5ab90b7005e1cf418691a705a6583484e80250436006c46288c105ba23fc45d835d047601c48fc927a983322e47cf92970ad6135c26989a316ae42dc017873d23220c3460c91a705a60b54afa960d1fd2427401083f320b622f4460804b05ba12b40b491232aee22ec1ae85e523c2175c038846723f25924842519191723e7c94b8b57216e00bc035873d183645bc00f801700420194034909d05ae3fa41ce95df07e60954a7e905b0d6246440b495550116062c45e90852246478294bcb57216e09f4141909d073a01149494c1b91723e7c5ab90b7005e1cf48b7909d008a0894aef82d70056416c1f980b302d257140a24c1980ca22e47cf802f0162067460c81690116521445e4c19abea416a411c8b91f3e43544d18b57216e01ac39e8823213a0a0c16e916f06ba47e4a83905b02d2301415e867b0d621aac35a8c191836307413386210f4a18ec4b88979096e19828fcc02f281a230445d88bd22460a0c067815d02fe062c82d90850ae647e41f98143028a0794a4451f988d600bca0688c11176231447f846708860c3416e82831d723ad416882d504361b5c11e823b21d21ec41c58391061e580448a81ed124222660268070904722e47cf90d513462d5c85b802f00d61cf41ce8045044a097412a827d0d62438c44c815d02fe062c045905b210a22f4891954923f20fcc16b82d10dae1b64186877b0c9e0d6c411929ca3f312742b9814523c202cc7f48065005522660228225073a095413e825d11723e7c86a802f2a0e416c0b48573011622f44609123117622641f981450166001c94b80ee913310cc21d889923f1268e45c8f9f005e242c45f89a32b2e4354046950901160b6c816815d02d2416cb1395deab2f268c4849127121622fc5ab90b711723e7c017808d01160b6c0ae96572b2e40b40b58165210a416caef84010dae055c87481b5277a3fa2acbd657134622e47cf802f16ae242c45f8225011a022c0ae82db00d60e74022825d04aa1ac487195492cb620a4b0495970875596e24e877b09b649cab04c8292c11595e4d188b91f3e00bc5ab890b117e0894046808b02ba0b6c484912700d63adc75d84d70af215fc8d382d721ba416c1fd816102ca4ab4842902d1fd20e74022832f04ba095490386b105820f9c07985a70879565e20090852a1f058482d52f1872a0ab412a4bc58c1617ba4d1c90b117e2d5c85b88b91f3e00bca06909c91c7060ca8780989173238c82d84df11724274182c043060a595a45cc4df2b2e4214471905b178a3fa40258b57216e1cf41418033134643a43b1875f21d6438c23688b92cb64bc448688bb024201c2b2dc2db2caf060c04d48b980662d5c85b82832b2e4214471905b178a3fa4025801d008240b408d80711172449ca10941521b9268e0198b57216e0a0cacb9085178a3fa4025873d277a0c4c46888cd119e244445d88f106b601c423681ed0236079487596571345565e471905b16ae42dc5e28fe90e7a05dc26f95390132010c16d909d05064e14874938ba77a0c4c5d053858ebe5892956c4ef2b2d2e86a4d835691c7238c86a8a158332138c472c2f30131238e5e28fe916ae42dc4719661270a2f147f492ad11ca2e848428b57216e238c2b9804b010a00c405b81672cb64ef405080a321d206b418690dd05e61b5c30a8a152715596e5d09085255a122c5ab90b7178a3fa4471804b2cb659940ce81ad0226437430a8212a70b2e8484292ad09162f147f488e516ae42dc471804b0bea137c3b1918d043243a48168113270a59960b380b70062232c46688d711c2) (ReplayFast.packedGroup 6 0x1fcc41d515587c21f1412683a4a2431eec8904c7398e60502890c3e50fd53ad63b394f098e712fc0504c67861a0dda5e2c8270e112d5e30c85b693e320c438449ad893a127cad5465993e200aa261c1b5261a4a3a058ceb71d7602c47a0912109863fa402c926524fa1964085c46100f201ec08592d7025a09ac1e5465998ce3e7c0588f4109863fa493e830d16ae42dc89090850cb243ac236873d005a00f401f902d213a05ac16e835922d20242261c09d16ae42dc89090850cb243ac23684c321ba06a43008c671f3e26b482d816103ea55dc47649ad935a130c890908521ba06a46338f9f0cb243ac300929d16ae42dc236873d08022f1495180a505ba233c84e88f12bbe07d426b816b23f240b25e2c30d06260b5436b90e8935b130c890908521ba06a46338f9f0cb243ac3008b57216e11b439e82db2a6e0c3418990e90ebe438c16d8b57216e4484842865921d611b439e840105da499c84e80250436006c01b828506ba242c48788bf11f623c4048823b03ee05740b5838b022603bc81644c396ae42dc89090850cb243ac23680b11e821cf44d684c321d21dec2788313014a4a8c46582db117e2f14b148f9e978b448484280b11e822d5c5e290b68987455482d8b57216e4484842865921d611b436b8c671f3e058426182db05ba42748d3830d0c12585a633c0b12bc63d02261d15520b626b4890908502c2130c63390cb00ae4f240504c67a24242148aa905b02c226b45ab90b70cb243ac23680b11e82127402f8eb5095a175c2f2860918ce2ff42128c7289872d5c85b9121210a1964875846d0986230c47892d89d6b49cc2798eb4a2ab26b45ab90b72242421432c90eb08da02c47a0873d22aa43a43bd84f106264a8c05282db11a2233cb14891111e23e7c1ad961104fa40b403f816b25c9455632c90eb01623d043af90e31d6a13cca0a94790fb627ea75ac75f21c619648759121210a02c47a084f709b64354a3c86070fb62e4a5e2d611178926b64d690cb09d64484842819f20b606745ab90b70cb243ac23680b11e821cf4a0690e90ef60c4c8aa88cb11a222fc48895e304260d647cf8eb521a950364d69453219526b68909085033e416c0ce809d16ae19640588f41093a017c25784ad0a6a26b4a068585282a1c9c27985eea81b2d5c85b9121210a1964875846d01623d04874877b06261aac5a4807f00f60fa45c7c03d026526b602f84af0b0a1ca4a99877b08b61aac0ad801900f519663b190e901623d045ab90b70cb20c34189962a8cb31d8c87480b11e821dcc871963d16ae26b486e8611281a2d345c7950322e646f43c28b8d29121964a42540d935a43743089121210a13dc26d860521a926b689090850bfe02c47a08773281a3fa44d69632a81b4a743b190e901623d043b990e32c7a4484842873d0352029446888cf132a259c38e84c90b9e14b4a0685bf219550363b190e901623d043b990e32c7a1cf494e9121210a06a405288d1132a1c74264940ca937133c27b5121a9361d8c3af80b11e82448486e8613254a13dc86a84df1f3e58dc03f90eb21c6461c3ed86031725526e0588f41224243749fd8fe90c262d5c85b90e90626526c95284f721aa133c30190eb0ee658cc02f84af2a0e54cc2b185610aaa2b245a98b4b0f721962a99c2770679541e42081c30bdd526e0588f41224243749fd8fe916ae42dc87483130c262d3495284f721aa133ca99949b025240b4291851b16e9526e56a80790aba00f42918b74a91301fc02f84af00f209bc01f813905762e341f794858d2a2e4a94ec0b11e8213bc273929ca243170495290d50bee448427684e721d25214865512181623d0495290d50ada17dc2e08b57216e1cf4890805f135a12b42578fe90a5a196ca4290e906264d3441b90eb0ee618745a6950304ee1e6419e83c10a714d36390934d0b99521675d80b11e82017c25691e7095e12745ab875f0ec619bc39190e321d61f6ca3c8b9309e61364285933f0a72441c1da82bb00fd51e68bd918700fd448695290d50ada17dc2e08b57216e432c29791211fd2015ca06915321d2514e3af84b521c5503629788cf12ce173425a90e30ebe1dccb2690e8a70b58d42e752e991a625b2890c0b11e82016405595190376416c29e8b8303fe56f457881691f3d264e0d6899322425582951c0a529360d6294ecfe9135a432a94bc56d28a549ee0b7808ea4a3146c8165191807e0e5415582549d730d5c1eb83589d6b02c47a08b57216e5424b08902c9833066493c4bc5a44a40b24d1c037281922e62bf95048f67443425740bb905e1e7a058d62516ae42dc3b990eb0f6602c4236908503221864233875f21d202ec7f493bd119a22ec46588bf009622e47cf802f011a0d34038811304311ece3af90e916ae42dc05d8fe9277a232c45f84f10626012c3b990eb0162268c45c8f9f005e1cf407d835b06b242743d996432bae2f123d9c8b91f3e0b6c01786c30116577c3d9905a978b136c75b8ebb106a20dc86e860b0af217ac96385bb0b6e20bc40f92e8904715e45e247b391723e7c16d8165252e40b2109c57f030e494205dcb57216e22e47cf873d04261ecc84e8283017645ba3d9c2ed04261dcc875875f21d202c426d89a316ae42dc035873d015a02ac18692a509ee4214305958f08da43741ad8121106e4a5c0988ae08427)))) (q (q (ReplayFast.packedGroup 6 0x75a8c0d1e701ee03c41f19180a93320a4a4c462f844e18baa4cc57929315d8636286ecaebf0894176839504b95a462b696908e7720d439d5749825a5d22baec42b04b55d6e1c1838704b55d6600195e4a713000c9c4575787060e1c3c4879b0c9e096abaac03d024a03040785753877e075aba8c2ab05360f2aba7c17f02b15d362979728ae9704041e5574987325552ba0c2252e815d1e22e8436ae8b00ac0609302ae8704940608110ae830bb4b075497832e16da937c2ed24dd266e4cd9497095d5cae01f82ab2e555cfe0128254ab6b0bb4ada573d907a4ae2b9dc1cb261b4c340ad5739a3ce00aab9bc3f326d54e7e0af939eae6715ccb99573583f2255c2cf573382c61662b98c101018e4682b96c46d0c0207d214ec2252e59097e14e825eae5f031c0ad572d88020bb4168572b87320952b94c1a10aea173a471c2f311c55c9e4c2890aae03021cb8056e58b0a5b92b92c40108715c8e325879eae4311740eb571fa8ee1362b8ed1e713615106236835ca08f252c4c150058afe51027ffc059007e48e24c6c98d1ffe05ac0b890469fff26347ff9004a7c700649f1571b87060e1c12e4b9997322e6c3428b9cae33458c04841cf80c2073ab8bc57302d2166ab8ac39d0316121c21e5713899e135c384432580c60c92b88c329015d5c3e3ea87d72e1b019425855dd89c21c14aee870aae1714142905709a20e1e7489253e98da24fa280bd08b02e2405ab83c7d509615c1618089f0a7e713849f9570382de4edab80c57512455bfe12b94fd06ca02b2ae8c76d2ba15b9e15296e6adfb15d40d08142adf70e241c28158a08741c40b49042adf3072c05556f78afe47e2a28c17f28a15bd6061817f008a0e7407b56f38b124f7ab59c6d12d655bc60128152addf1b4438556ed899e5bae26b870aab6b01141ce95b4a6db06dc9b69346add3070405756e7872a095ab72c0c302b55b8e3c187930ca94f0691093c0adc31f5c08683caadbf209ca6c46b98faa1ae2b6ec6d105ae52349fa56db89c220c40c89212827f059409f533589da4cd2b6cc7bd0ca95b5e0808132adab0e7412b56a982125aa249dc8591275591e0ba9646a407057c90153a182c64e82a1bc163286d4d76043935ca6b7021c9ad5637a3ae58da94ec1692539501e2ba9406a94f0b8ca53538982c64e224e7c743139d48d6019923483b30f540ec560d89be4a2a8f0c16323c1541e30a9506ab0b219cb06551589765612a2ec03128b94ca601e951486ff1de4994422186fe0882458c37f1161140e24c8502ad1b0bc4b46569585ea5a52b02c03d2c0958061ea9600ac0f00fcb035549888e5522947c44d251d57de34195f6abbf0bb4aef552989c654a2b69c4df013153fe08294fea9df1134a77524b8372492a9acc16726b152fe27194be9833138c60c548d8da25232a04c6d92811559e1f195668da704148fe46638da6198a8f3c7d723cd47163db91c48e3f263c38f56d1975e2dc44358bb093e313844f856cf890e0de2b66c10103b55b2e309915aad931274a2556c788da0d62b62c45506795b0e1ef8492ad831e1c3f456bf8e861c72b5ec6d10e115aeeb1c802aad730abc03f56b78ada173ab5ac19d02b5457e24e84dd22bd5ace200950b02a55ac64a485d2ad5f030c8ac848702ea47e420082e709ae592416b843305aa06cc010801b072e09c2b56c5f92a555a8602296a0ad5706740f2438182d20e02b54c1050a665912b53c7c50c9d5a9619195f487030e041be93b8a3bf477c39955c5807e5712abbc0810eee0ad4abb84fc8d4f1894353910cad47481ca8941e581860792307c5790c1e16dab07c0452c1d5a861ce936d240e5552935c18124d55a7e3bb84f8a46b0dfc1bd9234ad3b224c90853638afe061c2de515982f245624e1c9c300f24d8c03d49c380ba016c89289c2ad37104420e820ead2f06e4b4b569985ce0fec18f82d0ad2f16140bc8154ad2b1b441fd82d4ad27001c47788d701b15a462ff852f09ce173ab47c4dd0ee213e2b46c03f055e0894b45c64904b15a263f487850f6e5a1e33c86baad0b0fc43f455cf8076017cae7568380520b4a8adc4dd22b55a06070802a8b47168c26c567f80965082b3ec56d0b354ebe26e82fd0da24ebab3dc4d92537127c94d547582be51d2b3cc11b2847057ca1156778f721f923b0c6d70ec24592b3ac283162559ce3b384f8ace3125c2b684e71245465e2c29196acdf1b44169533189be4cc29c2c1a909de17ec2b69384acdb13bc050566b82d6515ab34c60b09e9599e3bb84fcaccb141429b5661840601e2a24c56d2891596e362873f0dd5596616e8090acaf161c883542d835250b24c9c3131325593622687f307ee272441c41d9ac020764a3d56498186054a9b6c49d00d24db2b21c64f09c214a2b1ec105026558de42691bf08b210e2397c72f09b153d619194f492771fbc49d94e4ac6b1fc440943918f620e42b15c6e71021589e1ee87caac2304340ee5001925646ba7aed00102d23d72b06c7a30d3a1f2ab04c7af072124ee49d8810ac071ad48c356018f520e3aaebc89507d6452aae2c2a704b156de3da87e4ab5f2704a74559792320e42abbc20d06f15586231884caa932164a44c7ef10754f2e0de81c3279552160b19616a8a7204ca06c96b13514b962789642a5b3118ca6c529d8ae6580c8ff808ea51f) (q (ReplayFast.packedGroup 6 0x409251dca3b046e28f2667c637310532466678c91046e33a2c4fc1050a796276c4d8f5f00723e1ac4dc037006a407ac4cc78d0ca94f8619093e0adb3128426684d50e125b643835897807e60b2c4ac8e112c6174a59fc65d167d3e4641b8f90992733bc649868d19e1418e0b79062a08705bc821589382c24192c48c77923955f5e19097d69def3bd477b83cab01306d4c04500782c205ac8034e679cca399c1e5588f83362b9ac46d1b708691c664ca8718b11704040eb413f816e04fa676c6550f8a1f0c6765889882e1074077588790625ec2c42c5df0a71620e17186c50e7e268240fc8292f6102ee40f80bab103056c0aa840f08320de2b98c1872e6161fe3e887d50f021e34bfb587d85ce0b4a8dcc78b237161ee1f48132b0f3062c1ce8432b0ef0fb490a820eb0eb147406280f0a6db06349b65873a9260562c38c42b01e961be3bc8491300206f41bc831f053161b63ed8d74b0d706e4309821485330a9414c83caaca70c7cb294be1833e2f84af258698ae6448c0a2586788c20852c32c40f02b5618eaa296dd0e0d61861e283b30265617e0658158b0bb09c413a83caac5f1004b17585b8802056aac4c19d04254b0e2bf8191080256240ac881f105e009406592c305ad5b7636896dcb0b305a48825857a422575c10c5855818605d40ac585385d61c22c28c03d2eaa03dc1c483caa7d31dc426e93e89b1b14bc2fe88371b19613e26b85bcb09b0da41b282d2ad1313f4c1984db0c2e453cb44931eb09708a416c5839aab660e2b6ec4010e1220b4b6e53138c164c4a831c16120c56126061817501dd412684681692091528611681012941611e2c291f8b08b530c2c391ecb08720c4270870ab0831e3c29057058eda1b44b824371861a09f41b8552b89e215d40d6952aabbb20c4aee583f8352521aa1ac03d00f650d403f583d87e204cac1dd3e50fd21edc12d583987960c9c1bb84590e6d117622e81dab04f2d0c2ab8b3a864f0c9cc13583782fe4652c1ac61109f960ce3ea87d10d7d60c62448378b05f0f241db8132b05b0e0c1c38254b0071224c01582b833a521a1b7c31f08ee0dba8b2c6d722c960a6b4e97c0b04f0cac1e548b9830e22e2c12c6171151608e9f28256b0330b9cc0c562d880257d416884d72c59608626d84f8b03f452c3f487b90b7960760b7816b204159a626d9668af270e0cbc9581b8bea13d2c07c32324cd49d641e9193864649d2113c045073a5b54b078025044e464c07b47758eea603ac0cd1f909ae57d2c0bc1210c120584c0ac1f13027473c045581191264f92c07c48906e1603642981d8b01720d497b885f10ca2e4ac04c179041d601e3c0878d0fa2195c35b5805870a0e1c16c5177a78a53dc8bb8783109d600e154877506f16006248877906e95b9e17c96e6a47f121c91f4dab840613f26cbc3212dd135366cb8dab10ee3532bffc667272e555c39991df0a721e5442557fd8872476421957fb901a5852995c2e726555fe62ee8732afef195c35e56a180425fdaa47c18b2d420a9414c948eafef006c03c57f592b616729ddc0830aea4eec9fb57f38f2a20cabf8c64328115fbe41b92e4afdb1ef441957eb882e0b5aa04c66528115fa61549740ac830a9cb204ddb9bb637641e557e78d8a1d0437457e58c32136c2dd56afa3f2134cb5757e3872e0f2abb7c39d2edd5f86012801b01ed5f7e4068ba8afbb517c99a57db87060e1421957d9899e13e2bebc2e706dd5dbebb7960eafab0b9416b41bd8c2606f21ccc399284d5d863189242ac2b1d04bb0536d8afe58549b656d585f25b529b6c18d008a15fc9c080c326d95f0e24397c2afa71f443e988aaafa3024489480a6af9f1e3432757cd85c61b14a5457cb837205e420092b0af935f2410c57bf86465efabe4c101042906f60de84fb042e133c08285ecaf7b1de4984571585f25c52bddc7750cce5ef4aab97bb05415ef63ba97bcaf8f5bcc0ad57c582ba067410a51a9825246a2be1c2f906f15f06bdc87bd0d815efe1738374af7b199c91986bf2aae01a43f183cb2f770cac41f8738af731b0435f86250cad5ede900830d05ca0dc23b0c6670ec1027e186819d013d485e26d8617242d5ed60b792f4ae5b05840d0972ca5eb203497a57b38f9a1f3c38c57b18afe061c2dd57af807a042abd6d70f00ca127401e92390217016493e810b24c94b0626d861725813b1eb878ec6a5df0b6495792eea87f136c305943eaf57059404557a9abee552438d574d89da5ca2a21c5ff2e9915062a09442af4f05840f857a582de59f62fd967caf470164896557d832e55f2bb1c0c12ec55e860c685b8af3f05c44069236af3b139cb80579b88da07e2bccc60108da07dab63c74f2d8d5e5e3de8656a2d745acaed5795836a5e2abc9c3df07955e161c2838724cd44b601f912c89875e14261579189da5c02bc7c11f02ce0362bc6c0c50a415e2eaef840102f2135c0ab46f1a47a1bc2bc4c19d136d5e1e296819d2d6d5e1600b951aaf0702ac00f80ef07be083abc0c7d70fa617c2bbfc3372dd15df6991912500fd5dee16c82d3081a106410c5779910a46b2bbbc52f14e55dd621e82c7086d495601f812f24a95dce13582baaee31b14a2448b3916623dabb7c0252aa95db636284e912455dae36284e9124d5da613e9740aecf06842ba85d2aecb19bc25857638186) (ReplayFast.packedGroup 6 0x31962918b810aaa2e5a348c05f249213443488c6507820ec422a846108b631a41048c6b2ab201ea634c05f095a4cf426e84db042e187430985390f0e1e541d2991e98cb1a44cb9924904ee31940ff81fb09fa01fc1b2872906793196348997309b64cf4291805f095a492426e8c6900fe31ac30e820b0c2613cc66c813928f231bc63289478e62251a66cc277056a199c19e4c6f98de336467b8cf110c61a4c8734c6f8ab6159c5e34c6d877a1e7429c4c6b89fa14ac355977298d3492413b87d500be12b499e84cf024e082410391252e1213f42f78383070a220421a4691b2e6492413b87d5267a1344aa28691033a5ff41b19125070a0e1c16b436380be01fc107836307ce0cf491982ba98cb33942ad8cf88d2365cc26d933d0a46492402f84ad09ba1344c418c6524661ca43988139261213f4a3c86132ffa58446378c6918da31ac42d869121cd5ff61d8847908b65ff2632d24904ee0cf41dc83fb18ca0b5ac41d24904ee1f5402f84ad2aee121cbed99752c725a64892807f3106083acbac767065613f489286132c22083a632d24904ee1f5402f801b2d4244f403d91250d5a1184636855b18c965ce92482770faa017c25693fb24ca3e940dd85390f321e74892807f26460cdc339597180020024cb78091118a262447f86eb047a132480f899f209965be7cb80571ea965b6c4e8091118a22f44c4912722461bac26080a71f7a3f8c9d38fc29a9b04e47ce996301623e646a68fa2b2d70b84b0f59698c6e587c847596785c60b848474d4d901a3532cb0c1391f3a658ccb0996581623e4c16f8f86b2c702c431b8f86b2c333bc3458cf097432e84051577386ca5dcab23c03d2c8d59562ff9654a8db05b4a36546780ae519ac54d50902e262a29f6d5ad00ca12bc27c89b7015a04349f69502b2bf15b4aa35783815602bc00b8275240e5e0c9e0472d8e5a09dc315595dae0605bca33895f0002231ca5d44058b12101230dc8250c354a660bb9298b2b71614ad85959a24e454aa4bc60b292d655e36886d90ca165560c788e4a31b064c8c659538eca464aca8c1cb0bdd5f7e3a797deb29f0c2c4138756b29b0b8493d88c5118626244ad938d09925ed2ac0d58109f1652e4db84f73293177cad659478eb213ea316c2730c5a19d2ca2c19f290d4d9e04788c5118626244ad93670ddd5d161129744b287227435787e6b2831a74a3d593f84e600aac9ec86b03b158f610683e92c7953161c794c5052564ee35487e50fda1e141d98672b2731abc8b858418f0261026cfc79d0f1214826a5cd4b327235244318d9eb273218443c8d569a9721d4439885b1a9564de022839d04b9040e0808103015564d64298b6eb267602c5cb5931878a0ecc09a5017901a49027d2c0ad08c202aa7b1cf63202e3e027b1cf631f4a05ac8194f6382da05bc7b1592f8fe60fdac96c5d909b164ae92890d4b25305a4045579b8c0e5e6ab36c04b2cd9649686e90cb0a5e649425b8f41025201fc56982b70aba159c5b98b87324f1ee43f45925a19614f4087933b324712dc7a04b15964e2c6c1a58b14b2430b94168591f906610d2c8ec065095d646e1c28389036a05d40a95919b1f63adac8bc7890f3a0e0c1c499158a4203dac89c2fd0552192412b4dc985120a146e45791831e57a20bdc17b2f2164461428b22b21f306c49a590b870a0e0c17f990a9deb0c341898ef4b21b0a141ab590b890e10cac84c6d130095e161869784b20f0e1c1c293f09deb0e1c1c292671de964161c38389320701d4039802ab2035e4472158ff82422b52c7ec2db2a4563ee17a9523870e0e14a9158f985e65492c7bc2f3012d63d60908ac4b1e70bbca92c3bb07720e1c1c282d105ae1b5c19e52819bbe0a0c73d4ee9870e0e14a924e53870a0e2472992811dd163c60c19492a8ab138ca2a539180764e42c07c387070a603ac77d8e91d01524e1dc83bd070a0e240a994932df563b68028e46a92b525445e58eb870a0e240ce819f0352391c9408ea6b1d30e1c1c282eb2a45639e1728e60b12f0c349334e61854e625a720c15d02e2059473097911c8137ce25b8df2a7230e1c1c4849d2721639624e8387071200f49c8573b8b0a5ceac71c3cf238224f2c70c1872f21637e1d783bd026d63760908acab1b704dc07757918afe5beab9cc0f107c603da9f9c64727e550ee0b0943a9f23019424e95ad2c725ce27c5cf911f155d3e47681f0a877448cbc880112875101606184052e9d636640c98d4ad77127406196bab1af512445e58d5915a22a43f188410795634e4039240adeb144cb7a58d1a77e16f2315c62b0ce5633e0b68f98ac5f0b9cb17439b8736192c12b563ba2c6167aab8c6472ae10b0e161963b0ca60962c66c16120a9632e4a88986b0070be4c01588789c2621ac4ac1a128ea15d4c4a58c9a3ce4682c63cfa3106e3e6ac62c94312ce1732c61c0c32e9d63062b9816325e962febfd90e0b17b06749b758bb83964dbabf3c80d2fcd62e617395f4b16f0f7414758b58c222f8ab17c57f030e58bac59c51b15a162c641b8bf4b15f12dc79258ad8946545425a8f3e9203240437558a5b14a51d29e8c57527a24f62c55c17126d262a68b19520b14f13a441b85fd0a5e1752c52d7293147239c4b658a1a6b62552c41c10d1371324e31b8c92ac3b3e7481590d32c3a416251ed02b096a))) (q (ReplayFast.packedGroup 6 0xc74198877a99571cac231884898d3133c2f58bd3110e45ea448cbcf09b614ac0948523024e081c26e84df0a7a02c463491bd027228f464f851b17a645ec4488cab21b6426466cc63718dd32ae28d85f719b2359c654d5791f0d327e8628c79896a434a634c52b0252136c26f8c7917e231e43af87770ee614ac09484df313a13740588bcf19f2081c26d84cf061a319464f926518d205740aa8ca91fc6409c82a940721a132a628d91fa98d3024446288bd11862654893895b1952146c63490292062408c81784f1106e273a654d0c5225e3f8a64fc4dd179e61fc3b9852b193e081c2958127025e1d7c5e784dd30fe1184654820103f61dcc26d81290d7a46dc68597749953443c13b879b0795327e09784cf27ca48443f48789193e32ac67b4c9f825e327a63cc7730ebe55845e784dd30fe14ac09382070a7a136c0948523025e133c5e986a90d5e4f9490887e919521e2463c8cab260633da686c7772f7a45ea5e9cbd30a9215846b04d0b8f7a472432b4cf98032007c03d4cab82f210040ab8201086d32a66548d691ace35bc6558d111ab6129411b85cb214532a62a48d5d195235946878d630b8e08dc42b90ac98f331e42a48c7699ef1184ac34cd98bee62ac6b386e71ad932b6010801b00f5327e093930298df32b43478d7098d705c46674bf785c6324a5e7c52b025e04a410384dd09b6137c26784cd061a09f4039826b06ca01d4c8297730ee61d7c5e7833d08aa118423182150bde057439e80b1313a2fdc6358fa11f363d547cb8fa31ebe13a436285f70ada021424b880d0a36132a635c73d18ca0244461895b2c3e42cca90902298d33f94a908fbc97ef42c47cc961f17af0b7417090a697a7356c2a78d6a979f04bc093812909ba136c266951924ca3e94ace93c103f608048dc83a510661e3c066802b058a10f2295c20700fe09ac1b283630a561ad43af833d27f649940dd86918a7a2fa2295c36300fe081c26d86910e5614ac99d803d003e016402d8bcf17a6062c0784bd3b082367cba84bcf899e5dcc5e783e10bd647f407a452b80fe1a443b19603040e46f41b1836504fa1cf426e84db09be0c345e98bd7076a0aac1f3852b0a7a14ec10c819d27f606e43c3879502ba20cc6348bf701625874cb7996932e131a616d996118cb659c0584bf79a9a1cf4058961d32d265b25f8cf990a363d7a5ebc7d700fe5dcc01f807900b64cbc5eac79d0a752f4e03f86910ec6580c5f44bcf86c65dcc1da83e70a5608640bc81dc8d23081c1b1807f06ca09ac19e93fb24ca01640dd853d00f200fcbb983ef17d10d8e22a8461042d081e02f9249095a09dccb9836309fa1ca410383650d560cf43488455179d081e924836309fa1ca410382db32e609dc02f84ad09a201ec03f801b0d2255dc19e894788b60b5a348c72904ee1f54267950324ae1e648929531220d0d8e1039973249209dc3ea805f095a4cf426e84db0c3a184c3488079007e0d8c924805f095a1874309894709be136c26e933d0faa09dc10384f30d2201e401f807f32e6148c5e78cd9027251e45eb8bd317aa1a6c2ad86951ae52f562918bd517ed2f5e09c852317ae2fc45fb8863193d2fde5f9855d1afd2fc62918dad1b72361c371992a97af2f5c42f88750ab6360a5ebccf910b6156c69b4bd58a461a4c6ba855d17e12f4e84d8fb305c6440a121cbf7048646625e7c05f00f200fc10382db07820ec4230845b18d11a4616d82092c7a5c24883845b0f0e1e54419843886bf0904b68424397ee3432120c24123322fdc685424190b6218c42a8d54840f492402f84ad09ba136c2668207225a00fc954807900f648ec093922b08aa1184231835f0c3a082430991e7220e090401587870f2a090c419843c86bf133c27e85ef2a0609263cc9106840f65cc92482770d22081c03f835f049213f46358729087f118419e42498d22137c26e820732e6492413b805f095a4cf426d84cf0c3a184c279824906c711e4105820506c50926636807f06be0b1c02f80790032148c13b81df18ca10c42158c6f076210fc231833504921a9c33d86ad17ae2f3c5ea8cf717a534364378dbc97a711c449a892b17a664bc1fb87f11b792f4e2918bd297ab2fdc5ea8471127224d44d5892b28f61f2cc9787a51a192fde43a885f17ed2f5e68985230ab6159c5eb4d138a46327e69c855d17b931be03f852304ee0cf466c870f0e6204e4a3c82bb079a31bc64f8d4f1aae34546aa88552c99327e67c8c9f1a17216c4298d50993f593464f869b1a2533e62ad8d3c98df148c6378cf917aa21d45fbc86b1b752f565ea844108e224d449583f70fe22fdc2af8d8897ab159c5ea4cf9888e217c238964d126a2704a748b6298df51e42918cf91a1631bcb268bd39a3a15745e94d0b9b721a4c6d64cf9993e33de6378bae993f43e481e8fb3315643fa637c86323313196107815930ee1184b7042078d2265cc92482770faa017c256933d09ba136c093812f040e319430e86132c7a5c24883845b0f0e1e541d28833086d319613b84fd0e520d8419e845530cd081e26d8277099e077c0fd8209040e13f4635872906c20cf421f846308b610ac2f791070f32540c33d86a918ca148c6378d3516fa327c42f8471127224d44d5892b28f664bc6854c6f99ee31bc2aa8b9299ef148cadc4c6f993e1e9c42f91d50f95) (q (ReplayFast.packedGroup 6 0x137cb3953cf818651c2720c16b1c814e6e226992ea62b136c98a538f89ca653a1cdc2ad07354d3e11297d4a69b016cba14d158dae3452999c7b92e154bb617e95d08a1b0f74ac2410982121432965c4ed269d48aea13922aa4b313b49a6523baeb657aa8f8c4d728ed47563fe84d8a393563cab080aea3731814adf51b5a492137c01d84f90d564d7a8d0d481270a22f4a675199861a4d4a881d129297943fe26785eca1f313bc04291271246002ca1050ad86720cec9e0499b80be266a853c6c509da5afa851c4972ed940f60b484f1033e4d6c45e94bb0002000c9d05017839a101cb724fb382da4b2a6d6c05f2259363e32093f2924b1b1449291389b171e643284d7185be08f26b2c80d1ac935a65d39187164d35963018b949ac70bbcb144d618d8a550a6aec7470626491a6adc313279d355e3a894409aab0b8c3a086c5202d35363af94f09a8b13c4a3f4d3d88da0484ad94d3b821a056a69bc067018e12b408691a09a6b12acaab93be9a2b0b9cb524d138ee64c22687c0192735342e6858d0f1a7a21bc6c44d0f90aa218c69d4d0b9b0234dc42c8d8299070bb49764c799aae153c6a24c7786a62c4a5f9d26500b259825f5c1291a69081e685861d18ee343c279820709ba136c26f8c8317d612d487390e30e820c8c8724beb8c3a51e43098beb0a46345463c8d130a5e40a25f5cbeb0a9e2fca68ac61d28f2184c6bf8d15096a153c8698f9d02e2344a641c61d28f2184c64180cf0a46344463c8d4d1aa312d47ce4c798a3631e26a6cd15096a05c48694d119a22438c8758751216d345661a8d7f0412159c5f24c83a8f2320c6888d130a5e436c87090290fb62fca688cd11216a1d2c85d4d13a8f22fac25a902a9a231d3c3a690e697d74cec02d853d02522fcc2b38bea990751e487190eb216e40b43ed875117e531de68586130c3a17d410384dd09b6137c63b8f9f21aa4374caf9925205931de6878d0b09e6184c30e820709b6133c68a90d121b214bc63b9027190642c43a78d1298ef343c26d8d0b0c263454868852f09be3e642798207099e033c2918c771a2233dc040944d056a55dc10482031fc633e416d8d3982aa501c82a4d11899e136c1038d0b09e6345426f8f991a1e184c868852f019e148c63b861d21b20c34170874f170a033cc4f853d0a6e01fc1da878704fa0abc1d28d1101aa2d6263bc61d21b2184c63b90b10e9e2dea63bd0d10102513415a82090406627c7f18cf902aa31dc0d690549a2b343c68584f30c2618742fa820709be134468a851b1a7205c46a690e1101a167c4af88c726d20b6c1709577216535360b8851b09ce14bcc55939505b60b8417189552aee423c4a497a32bbe31a4b5b4d399f463e6c406856d09ce14bc2cb8955127e2524b5b85cd033a20d4c6392651f4265bc9b087329a2b343c68584f30c26187410384df099e320c68a8fa31f363d7c7c9874f0a5e344a641d37f0102513415a90291c5e38cc8188127025e0824101989f19f214bc8da832702aa40bc8f888371905345668a90231d023a14094933b00fe017402d82b7079611542308d358316083a68acd0b0c2618741868d1521c240a43a7812900fe09f4157916f213134566878d0b09e6184c30e8207061a14bc68a90310e9e34d403f989f170934d613e82af22de407a68acd0b09e6184c30e820702524cec03f805b056e344c3a787431d823b0cabf90ec9a274cec02d853d003e00f40948beb0ace062c5f993e501dd343e68584f30c26187410384dd09b6137c1868f97218a432c86790c71a1e344cc55902502524dfc03f90af04fa0abc3a7916f2129344e16d82e12aee42ba687d0cf218a51e486487db0e962fcc29190250a3635fa5f9c12926762fcc02d85510a7a363a685c31d09f933663ed8d7e97ef00dc0464bd385ce0de25e7c74d1ae5224639f865d0d8a13a438e452b884a103c16b431d91220d94295807304fa2f3c18e803f09b604a429181270e7a081c26e84df099e0c345fb845508c2118c10a85ef02ba14f466c80251a162f4c8ce912104ba0b6c68790b3204642c4c558f929a23587c7cc4d0fac3e3436ab78f9c9a171cf40588bf132d633de811851b21613366266925898d355d48284bf78a5604a444884cd320a09ac892878f024e01cc18e803f09a2133411295df271d22461038bcf063a00fc26d852b0252148c097812709ba13442678cad00f6016402e8c6911221d8ca3c8cd908c24aac29e8bf717a5336601f9757265e1e043c6864f248531bebae825898d30c7401f807b195a2f3c26e97570a5604bc1b095c504aa1f14327878d26652fde2aa85430ab6362a5e7c31d09a20abc89687772f461d7c656805d11230cf422d82ed05ad0c76295812f040e13742678bcf11220c743b9875f18d21fa45fb910f2fed2fde3cc879317ed31a63c3878317ef56ac65585ea863b137409c8207237a22449fd8bcf19f214ac097812702521cf426d84df061a02c418e8bf118d20d846868a3d0a36425c5fb90d298d331a428d909721a6491c8584c69a056407c9239022863b136c29191bd09ba04e40588cd909be31bcc4e81130e7a133c634853b0f2a1e7451e831d0ef21d8c632969719ed336684b8cd921a531be7ce8f872af231ba67bd36902e2230446c80d9016e41447e1904d20b241741429620863b32ac2f784612dc2) (ReplayFast.packedGroup 6 0x3eacbea8b611dda2fb4a4495dc97db108420f8b61189e30fc5f64c4f807648b261fc3e30846102c210841f1f565bb4c61815708ae5e4c3c0948d07492fb6bb6838307c6108c2058421083e3eacbea8b611dda5bb46fd8c4f15c630fc57e8aeb15ea2b9c57f8af30fe2112c3d588572c562fb441d4c4f8846107c7d597d52eda0e0c1f196ed081610845b08eed189e37ee22b96e10bd6075a627c423083e3eacbea976d189e37ec81c97929bf71f5c2e28dfb1da605a4727576d87060f8c211840b0842107c7d597d516c23bb4b76870511424f94099882b073a630c3ac84dd0ee21dac15d870b0c5632ec84d8f6732d952261f180eb02654eee27793baa5c70abc971912c9ddb5bb4106820108f244942458157189e2c3a5b0cfab2faa108c20f96ed0842102ca0b820d040211e42458157189e5e4c587c7d10fae17147278eed161e2d828e3c49320731154b4a4fab8846107ccb5870508160d9c8484325878e0c927c0d8cd20fd3d9e8e3905902c605a47c04b8b80c652225b1cb8b2ed92d765ae816902ce3d9a5aecfab02ca40e2587cb0f16ba04f4579886915f92d765b1886916b92c3e5848869161d2d8657d8b61027a2c32cb6cae515ea08d4573596b8846107c38283e3077e312ccb05969870650d40995489877e0f1ca44596189ba13dabd5c6030bee3ec2b75c4cd09aa1c2aa44c2710159313e2e596eb0bdd236e0b8950911b60372625c20d1142124a1fcc44b07f1171e2e3845129111a5e34b97ab189d1a5e34b8c0b0cfe303234bc68d0d2e312acafc5cb09f5653e0358136b28f424485f594395fa2bfc4298afab2831e9c3d68c5cb25f325c34b8cf2b2571a74b134c4d90d2215c62f469f98161a7c62659258d261a64607590b804a0b62c82cb430d2a2cf25cfcb9f0d2a2eb2baec67b0cea32ea61fcaf315c6171c57f4b8b82ba30fcbae45cb899e17ba2e2c5cb0b8a2c442e18b068b8b17142e38b8ab1a70804c63c45703ad620e22a82752f255ff610097fcb0ef21746304c47988a311c4298c48aecb01a4bb25873841a04ca111c22304b1619e65682d0b09f1344c27585b826e2e0e4dc94348b972e5c5c185cb1611607e1729294998b1fa4aeb889f0b71330632486c08d0f3314343868b0d423302628d81f18a230343428c0e98a31a74628581f9822315c3448c52a7f31c24b8993f8affb115c6d245118a2220143cf57d58fa61164bc94daf88aa1f5413b9792998b1a1c6d7868f19893696bce81d29987083409b4cbf87c604ca65dccbb0d021a6434a8cc2997732ec345868f197d32ee65d86a11b492e665cc86810d261a546d757ab98a61a0c608579db0e6054a6d0c27304f25a0261fc5950b262dd261dc8371b41300e6018c3f1876172c6244c3f8b8e171461f4c0397fa2fec2e18c02af1f018c055576daeba2bcc2c78aeeaebb2bf45bf859117295d3e5bd8b850a8a2e9ab40c0e72d0109a61368268aabf557c9cd56938062146cbc75647aa0212c2b21c1292c8d56060cf91052e9d550689188ed2ca9405e02f84ad0a6a405c4cd54838c062034b8b547b901a4a42975c1a9285e5a4cb2a52cfb1a650fa57bc19d2cd92bc6032958129d5247e0429127124602842b595408efb1f948b887b50e051a6ea5e816f259d141601d8096895306a46a2425186464baa071cafb01c62bd43d286950f95038e57d82510d362ba4a3d891f0efa19ec4eb87c30a9e159c2b086a10d162bc45608af315ca2bdc282919f0da6091435386250bae12a439184d901c6590a48fcafb0d362ba4a3d891f0d422b9248fcafb0d362ba4a3d82510efa19ec3e185670d162b0457b83ed04de1a9c312891f05751a6e57d869b29065d0e57d877d8ab62bba134c26900551a6e3e28afb049a2b9434d87cb0f461e9c57e8aef2eba153c2b08af115e614142d585248d371a8457d425195f62be434d8ae50a1a650434e8afd15d21f2c3be87a715de0944a41d5672e8509461288ae515f22b9c1a7842315da105c575844108de520c49a469b95f65db4574869b28f55db68aa869b0f961e9c577975d81d65d0e2b38ac0a54f184495357098ffa211ab72c39d2c0d5ace135833cad4b210423085eea5fb26dc97e80aaa99f0facc0f50918da20b5279ac03300e13cb679a9091299e3cb279acf35217a0a0c7a54f35850a0a2479a567b8c6e434a8a4c04122915876b0e9082acc31e643c9858aac7b1e0c3c9865698e3322c638871319195886a7b8376ac3f1fcc41c561da10a57ae31b906caba3545479f5543a3ce00ac254810f0a79483e34c91a1846e426a415c1932a2d206e17b94be8de7206c379882b2cf534de30981c1039e02bc27d920f2a8614ea22ec4ef02de46820c0d26b200a060469b845cab8b56a4c4553d1835a4f42ae1c19d30b556e628d8be2ab6706a4b2a559d8f7e468aac3c4df2511561626e9946aaeb0474a11556f804a056aaacc49b043e22ba284c5090a0e0562aa2d1bf24cd550e3ca8581195617ba907c5ed0be2160c65548178fe22044aaf920e902b20543be88168e631cc48b9447587060f841e54473889646ba1d3c475074e11ca8f4c7a923d251eaa98c283299f0a3484d4241906a090230dc4e10c35520601a97aa86df0b9c1b753838ebe4e0aa3fc4972f3951de17a96b2a8e30be4ae149cf89e2273aa20c3eb3285501e0c7990aa7e7))))) (q (q (q (ReplayFast.packedGroup 6 0x144444788a110a240e4205842307c60c646958d2f1a660d3c34e83dd18fa269c4d78907120a0c6c67d8daf1a4e099414a806b19850c6e1a7871304c6113c18d4319902a2fbc288888f114211ec428820d2072108c651892b1382241c6388dbd1b7631f41a789af120a321c684826308920c641fa809d027604f40e98c8c990f40e4211888f1b7a22846dd869d0a220d3c55f848901260f8c6d78db504ca62dc11791b701ce03841158e8b04e131c6211844d0fe60fe4a77928f107204ec2e098d318e2322c6d78711190d328e40a8bef0a222284428820d2072108c1f189a718fa36dc1a78133083e11ec244840b18ff039c070822b1d163e2263ec7a7183d20565f78511111e228423d848910a20834a4490390816108c1f188151b02347c6c48d85069e1a741ee8b2f120604cc09b822b00d63a2c14a82612f252cbe3f9892b13820fe4a77928f165e31fa40acbef111e2284428820d291240e420588151a3a346c69087a30a1a1fbca29481597de144444788a110a20834a4490390fe2318c6bf8d870dca20544da892b13820fe4a77928f165e31f2631c8510f4658d44dd89ab183f1a84b134bef84da223c4508851041a522481c840b0846307c6598cb71962328465a844d0f462fbc3888713195e36bc64c426d8a2211ec2448093083e108420583e3049a455407380e1045609b46fd82752f2639d474582dd1bed307e211840b2072318c60f855b1945318e2ad8cc8983f223c42887ad0fe258d44da892b13820fe42ad8ccb18c62e66a77928f165f04ec2e098d28c1b503440a4511841a0f8c597813284570e7444788a108f60834a4480930f8a107c210842307c6613c306813713e208ac3c686568457108c210984f073a038407380930f8a0f8c1c1822b264a14443284b2f81c2039c44788a1041a522481c841f0816108c1f18b2f13ba2d0c59b82710a8a1f5c59c49ad935a14925c5c82b0cad2d867c08f9893371164425427188aa620c1384525894213349fc865685371b2c39b426f987e3df4c678f5e844726347ac8f711ec2057c7bf40eb9ede3e640b38f5e8127024cafc841f0126559c07587c705360f8c1c18223026611e4892878f0a49088e01f822281273d6c073841f0842024c806899b084609bc7be820d16c509be4cd8f5b01ce107c21080931be2403421183e30706077c5b18b61091211ec44f88a124765e4c09b8f9d286a09bc5cc4b6187c6108c2058421083e2d844cd8f5b073a039c80680931be2077c1c180e11716307c23b985a983f3e1c7b78f9f1f463e4c0b182df101a307a5c5d64931865ff499384d317153d6e1f1904302653d667ac8f691eb53d660b681631eb1410e2108423041a2d8c8064f6d82ce3db2806c99b0536107c210840b1f32024c91680989bf700ec04942738faa36bcbc9827305a130fe61f902702d641fa61fc16f02e240425f6d0632091236e01a88da93370f8c4cd820d026e108c210841f17da4ffc4cd820d0bea40e45b08467022630fc6fd900d25c6410c57e8af515f61b9c34a90e2a08705bc0b8900f05c24062806d89b208605bc0b8900d05c64062821cafd15ea022c37388c3259a42126fdc4230842107c5f693ff1336083481c829b16c2102c1f1838301ce03841ce8dfb2ffa5924ba1816f20860b8c82453ff968a2b9c2ca8b36987f083414d842108160e0c2448477289a32fc0708b832ffa187c3eb87d30be6133cbec8c3f0eee3aca6fdd44d00b24ffc23d88a11bf644f689e80aca7ff513424983c3021548ee6258dfa97db0f8c20f903913362fb4106829b02660e7491d93df85c6425a91dc29b16c243525f6cb430ab62cda4cdd039083e266c210842316c62fb2916c01b2ca12fb681c829b16c2108c86a8bed0dce2e542b08bac97db2e345f68b9c9ddb039c77650398f761f441f1838322421fa4245847b026604dcbc982a328693eae226871117dd3e2613a97929ddb038413a4bed8aae2dda13acbed045209d4168426d857209b45f64ed3afaa2c3cbc94bd797ae3e9c16f8f88998b630c20293de97db08a4b2782d693372cec5a18557166d20161d080e101ce102c21183830faa5e4c139899b2c9e201494d8da09337134c015429b88420f8c1c1829b041a52245f68eed074233144cd88a108f637ee36091130d6d266e1f1829b041a52246fd8eed08420e8466280e11336134c5f6841f0846613c2058ed3056a640c24983c32ad13bb61f1987305353b4e35e8daf05a9266e211829b041a522421084db0b7914461d080e101ce102c21183e3070608ac4cd989f0a212cbe7698b2f08922cca5f6c41f05360834a4484230842613c205950b053610842118bed0c16136c883850b31a13b4e5978b41168a2d0c5a387130f4621545f74bed85360f8c5f683c3041a185c26d84931d6630fe3e887d509f20db465d4bed853608345f684591bf60f8c4478493070626e41f1996897db0a6c10683e3187e2fb2074c03b01d130fe1d0813297db108c210829b041a52246fd984f083e102c1f18383187e2fb41d280e70456393e22a82d4845712841c19793265e08ac0154bed8f2612843cc803f17da48ea6fdc29b189f0834a0b4c3fa64a144214dc421084616e4ab384210846102c14d85bb09a2320a14dc4d71905088e14d8222961f5e045874bed807e01cc9ff4b61883e108420584230706) (q (ReplayFast.packedGroup 6 0x107c210840b08460f8c09a80e701c2592413a8ed28127024c115826d091604a41f191b704a6455423c82010842102c211838300f633e402e932f02a65f54587426d87c609cc136847b091208ac81c80930f8a107c205842307c60e0c14d82950042017402c932f2faa1e3445186550eba0cf4168429b8942135432a86570ed20c6a14ac09307c646dc07080e7005618a43e2865501260f8c8db80e101ce00ac115826d2072107c2058423052a228c13a97d4852b1ac4656426d87c609b4139c39d026509b61368cad07c6102c139841f04c20b42139c3e3012646dc07080e72ace09b481c87c5083e102c2118383052a11dc13986bf30665e4c4d6932f327d09ce205842107c6024c8db80e1083e1f1481c822b04da559c0738295289a5ff423b91b7070609cc1e38b8284e71f1420f84210816108cbea97930fae1f54bc0827318061a1c77342958926116422a829532ae393a14ac3bf07861afc312865705364d7c98f426d81260f8c126829509fa08ae04987c5083e102c1f1820d045609b4126915501ce038414a8319189e01cc27c84d11c9e133401584930c524514328431989ba108c20f820d07c6024c115826d049a5af414ac36d0d62124c1df82ba84db0f8c106822b04da098420f840b30ce313a138cba3094a2e22136c3e3041a04cc1ce826d04560834a44903901261f1420f84210816108c1f1827304e2124c22a82950c4a195c04983e304560834211840b0842107c3e29039291209b41ce827304e2471a139c7d50f1a60cc3438b8b06321942138c0e107060f8c1068423083e024c3e29489073a11dc13980e72f2614941388da1052909ce3eb8272868b214c596431b899a1c2432b429584da0834a4490390126107c210840b08460f8c35f868702661f141ce829506324abc3284319ae26630c7b3984f13e10a56415813884e7616c099426188aa0d9c249422b841a522481c841f0816214424488a1111e08ac13682730632165418d82610faa0a546478ce519c2335466f850d089a1c44ad789a6852b165420f840b08461b941a28e571d2611240b697131c8a630c7154261863608ac13683190b2a09cc447847b0912214410694892072107c205979304c2313c03582950dca0d1422483f91942347428683dd0d3a474a1fcc44f0f46361c1fc94ef1af624b46d789c52432340a227c7f11022205c4dd844d1356361c2868cb68893058c0b481671ef641e4415900e868b0d3c1a28cb7194232646d7964d0e2232ba14acc8f19ca338466a850d07ba1a743f787a3089a269c4d789a9138224144b58839052a1d0c408431b841a0f8c09b83e308f60e0c889822b04da0c642ca820d29122de4210841f0126455407080e7049a11ec1c1822b04da0c64139888f11422144106948920721f14205842306365e4c4d68268863737ec2ca87d706362e041fc8d170a9e34721fcc44d0e2253bc4e494e88637058c0b48de6863309cc447847b10a20834a44840b08460f8c1c183191a3e362418d8cb5222635f4388964c8637108c106948910a209b418c840b1a3e223c6c48b2f120640e46c2841f19c609cc23d83e3069e0f7434e813700d60a5413082652f261f546be43198846102c18c90390ab634ba18cc88f08f6083481c8423063236f418d97930fae15146c9431b87c604cc20f840b1dd90c66139826d111e228423d88510632269cb26903908461c4c388831b18fa341c6d78db28637108c1f18ba3070636bc8898c9c863324ac4e08c7084e709b4115888f1142214410694892072102c211831904e6269c49589c1063616546dd8c711a550c6e6c18d1b0fe653bc94783f902761704c698c7a863336dc2ca8d7e84e709b4115888f114211ec428820d2912102c21183e3070609cc18c831b0b2a32c413597930fae153c6af431b9142156c6c04319863616546638d051b7634ac88983191b610c6e6588d011b06346c8898d7906331c5cb26427388460834a4488a104e6214460f42738f4e1e8c6c0426d884240e410694892e8508ae45088512072108420584230a2209b411582731846309c6128c070dca1834286427388f6107c2058273063624bc4d5822b04da2284428820d291240e42108c510632315c61a8c0f0f4e589a18dc22b04da2284428820d291240e421084230636315c61a8c59181e1e9c3f8963507ee26ec61089ab1b5e3144b13431b88f6107c2058273063308ac136888f10a20834a4490390842108c18c8c11181a302460a8c130f4e3eaa18cc22b111e21441069489207210842118319328230dc6318c3886330c64c9589a7135227044b5963518aa3184388844d2c3d0c666298c5d1f56317a115c26d0a2211ec2448851083e102c5f7881506321eb418d87f12c6a26ec4da89ab125627041fc822b08920d3c63f844e8893223c4508851207211246448b991b7111266d788a110a240e4343962684570c6c18c8851102a1eb4b1a89b5125626ec4d58bef111e228481c822b183e1d4a1fbc44907ed1d4e9cd8db884570c645f785110912107c205834f0dca113c1159946889f083465f431b902a0c645f78511111e228423d8851041a40e420583e306361f54bc98279100a04ca18dc7ad089e34c4696831b0dca1832227c7ad0fde53b44dd89bd1356266418d8d251a521a24388834f0dca1d4a18dc50d1a46589a18cc81517de) (ReplayFast.packedGroup 6 0x22fc4c29261271a13dc95282071ba90c6613a83b90f2e21241368e8104561cf47018e050d8a0c6418683f9089211346fc9335131e26149c692a51be911360e085cb09ed112636286130c3237e46fa9335208e5fea1fcc26d07721e5c13a88491c0a380c7408789075e124c6f2846d07f24c543f48df918da20dc63c43f99c0a11b43cb87891bea20cc98c431984da08ac93e8dbf29d637ca14dc71716d109b674095e307760ebc94182b905e639b4b3a8dcc84a75544757422b9d0209b413a82530456113492483bb07720cf425a99091d9509b639e827507f2094c115844d2492165414d83bb07720cf418c84f104da00ec5a7868f089109b636e867b0f361e243278e9708f6197413643198dba19ec1dd83b9067a0e1c1c287110e260b6436183188e2700ecbab47118dba19ec3cd87890ca239ec142863719350c6633d8e03294e0c6473d459584a61134924822b096a3862226c253045609d439e8e131b9a0a3402585251d790db6930911f22710a6e1898ebc84a7384c13a83bb0f3619e492b876b0ee61a8c32d83f907720cf439e83af070e0ef41c282532722017c23d84ad04da3be4700829b1cce0b64268928918d909b613a873d1d7a0c4c27886c50e3a263c45f844d1bd9094e6e683b904ea495c3b9876b07f20eec19e873d04a63af2115c2750e7a0eec1dc83af077a08ac1b687731de238846ed831309e24ef40258ba1119609b445f926131e637f2129c04b0626149438983590506094a1b6c22b07f209d439e8789075e0db47138e211b821dac71186c531f2378c017808d118a262437586310fd21af21b6c3b90f2e09d4424822b07f20eec19e873d075e0e1c1de838506da0c4ca92990905b2377c77b8efd0d861fc21b6c711045609d439e836d1bbe37646f0876b1bba16546df84df32aa637a2cac6c50b2a1eb21b6c3f907760ee413a833d0e7a1e9c3b5871306b20d5c1418ebd04a74ef446588d1117e26144ca926104a639f473c846d2ff6273c72a8e7310ca18645a6425386da1b144e788051c0a4b7c129480590b258521b6c36d1c011e9e13a99090ef51c461dc827504560eec19e873d075e0ef43d38ef11c42376c189804b0e2214923d3c3b90f2e09d442483f907760cf439e8387070a1dac709952505b21b0c3d383131dea377c77e87f18fe21fcc1798e028fe7377c017808d118a2444176928106b91fc61a382f31c0600bc920885916591e9e1c2838707760ee413a833d05b21b0ca92876b0e7a1e9c6ef8de11bba0bcc1768dbf0f5b371401b924117ee2314488899506b221644e747a78ed609d439e87130e220d5a3a9c2751d791c4e02583b90f2e21241dd83af077a242c4848985224e4ef4ab280a31dee3bf40ce84c109de4e3477588231dc11c460378ac884570fe41158eaf0ed61dcc3cd87892fee1b963c483af0fd1183688d98048a230994a62422b87f200fc11543f984ea144439e83f90b2b0bb4a924525862613c45d043f987760ebc15c924904fa3a0475e8e1307f23a5a288c6ab24ad143637e885314dd11ee01f975a88ef18844bd89610c7d113e02b995887f3015c275831317410a56aaf881284eb09d47749919301e0a521b6c38324e10a5614a875f04ea1d8c1b684df075e0eec160879b0f120fe4aca86511cd2372431b8b2287f30ebc3c487e709be0eec16095950f361e24136865116521a54591436d8ebe3aba14ac29504ea1d7c1b698fb0f361e24327809d067e0eec1d783f931e60aea224c9df1742012491c43f98f360eec9c886750f120ebc3f583dd99763aba1b6d9071c250a56c078e8084eb1d7c1c383850ece0a5413a8e8724921ca493342758ece1d7c1b683af077609d415d436d852a0e1c1c1836d007e03821b6c75f0eb21d8c1d787890fce1e6c328836d213632ec391872930090db639e875f320e1d643b1829506da0ebc3b383b907ba124c1c3838507f21134462891108923bcc73198972d8d11261c38385312e491a1fcc7890f3619447028dfd32c63794142846d19490f761b683dd04fa0c641fc84491bfa0a146f44449889a23144c492a5089111365fb8e6c88933abc1429551273a39ca1fccef3050a39f21eec36d07ba0fe422488c5294638ba224c387070a2444c4b835687f34a946fe8e05075e1e243f38797077620cc6fa880d16562d1415d824b173d0f761c18389007a04a40c580ee86db38047778e231df23bd49238e790536399418c827d06ae242c48488bf224e528caa6933d1c710c6601f975685373bd42369537033a067c0d48e52852b1d8c3b399070ebe1cf414a9919075e0eec16083b9077a0c6414d8ddb1b7e5e149238dc504eb0bb413a429b870e0e141b68e210536378a1b6c387070a0f746fe921b118a22f44c4912706da1baa1eec04b070e0e14146989717420d5c26094ab12150c6eb9383568633384c6e68387070a012c18c8dfd2436231445e8989224e0c6c1b6c4c1312e480218dd123224e1bb440383191de64e3476a84db31c239449568ee50c1615e42dd8191032e398c9018e36863318c41c1863706320bb412b4319870e0e146f4829bb12e45b214ac7671d0109d6c83952484e71a2c552426daa620eec1dc83af077a376c1428dc484a7010cbad422b870e0e0c070c2ed04a9024e04983e301c204da073cb93172a214c5cb40e1891611e410080930456))) (q (ReplayFast.packedGroup 6 0x5c4a408c81d0f3d20165728af906a62bb22d7c0452e89168e2d785a284030804b6b47f387d61f9a3f8c3eb113e649a3ddc4592615164e0f5859322fe53923d6c46127491e9e230974a8f3b1ebc1c7479b8f725a121d2c7bb07ca0e92087c10f2ad5024e07f8092872725d448d42938f6208dc1c982928f235c248eb87088ea70ad49af4713833257a2151c2a300ba016cbbe42a380f201ec15191248dcb090472d83851c8205bc0b08e2f31da3a7a120ce810482501c6f6424183a653c40e9824126023a9a120ce81090e3a7c0e983850712170412084fb0dca133c723817902b11b960b4856d04a6373401785f70dca1c4640395cc8dcb3a042438385070610d421b82db031662ac71742419d3e63bc75b81d30f2e1e241dc83af0c3a1fa4760884b1066090233cc5ab0a41194605b94368c1b1b14278894e84a73a04c738e8104a663a475b42538c1a1c3c0e9879b0f121b7432b865104a63abc92b873f2492368c32e8e968ca31e6c3c486571d02183438781d3075e0ef415a97b90ca213f403f86e50c3a2e3a328c1d30f360eec15a935f2d0d1836740980f1d791656406936688f7184c27d4449918223641eec0b72d250e1e0b0819f15c50906406824086c3048456e4271906e6252121ca97124d090612082431ab108ae10280aa83a7074c74082710456646416f8e6c84e308ac16d9523045609c414dc2e1016109c6138829b04560b6c1c3838307ba1ac41b0825c87bb08ac16d8387070609541b0c0431bd90a6e0e9822b05b60eec1d782c1089109c6117827104560b6c01f982d055e0a6c77782e106c237f2138c22b05b6548c138867b03a608ac16d879b0f120eec1d783dd1d220b8c7348449058200fc327971a87bb09c433d81d304560b6c1dd83af070e0e1417082dd07ba39e2138c67b03a608ac16d83bb075e0e1c1c2827105360d846f483ddaa4a0b5c22484d51ffe0b021b0c22b03a60b6c1dd83af2c520b042248e6c853763f4115427184560b6ca9180b103a608ac16f8e8083a708ac3bb877106c2074c13887890f3608bc32883af0ef21f9c3b3925705b60e1c1c2829a84e337f41718eee83a71de43b887970f120f74419822b05b61dc43bc83dd04e21ddc1d787890fce0ee43cb876710920e1c1de838507066384168836506ce0c8422484331c1a074c73e8e551c8616c40cf980b162111263cd87890706193c12b43dd84560b6c1c38385070610d41b382d086c31de43b8822b05b61e5c3c48387070a0e0c168952906ce647a14dc2d106ca32ea138c48704e108ae115991884eb00bc92042718f2e1e241c28383086a10cc0c8883284db217c0ec422b84561ddc1d783bb077a0ee4115829b289a09c41368ddb06c253ac23d426d845609c41d787890ef21f9c1b4827524ae1b743cd826d04560b94138c22b0536513413886dd0f361e2432783af0f1208ac3bc87e7053609d492b944d07760e0cb7f82bf08920f747798c931cf911266788c9519a233d434191a087bb08ac14d944d07760ebc1c196ff057e0ee43cb82750ef221241ee8cf319a6325cc9791a087bb08ac14d944d07760ebc1c196ff057e1e243bc87e704ea495c3a986c50e7a20dc429885d1b9a32ec1c28383213637f47728033192248dcb9d86130c163d9a14dc753045609d43cd87970f120ee41d7829b0eee1dc43bc925710921f9c1ee8e610ca202c4760825319de33cc678871710be33341b38cd687bb0b9c11543199366498214dc29b0ea60c641158387070a37346f68e1324c213c402588bd224e028c186992086330eec1158777075e0afc13a92570f121de43f387710f3619441ee429b84561ddc138c22b04ea1e6c3c483bb075e495c75787710ef20bec32787e7057e32ea136c651197508aec7d80b1045609d4138877324ae647413682710536396c13887730c3a3a04115831d07760ee41d783bd05820c6476484b71bb50c661de879d0a761e241d787eb096a374c1468b1f1642152c594429b9bda0c6422482750ee6495c115991d09ee136c14d444d9b9a113423dc4b71d91112618c82750ee61124115444d89723a5a224d27b118a495c1c38385323a446c16c830d1d7a3abc4ca88911d2d0c667408773045609d439e86111142226c30b84f327da112446288bd118626244ad829b1d7a1b1489c863106323b94a53990505da39da18cc08328925c0c2ad89f885373b5425a8ec484e33a0411582750e7a0c64138829b1d81112693d844885370ebc1dc84930f2e21243cd83bb1cb611b4ca68b71166a112446289112d8e0c3493e94eb0cf20a6c3f94449aa6a2fdc047815d2fb60bb4c808e7287f317ecb5b427184e23b0218ed27d063a13da138c22b06320ee43cb827510923a043c4879d07f217d427986130c3220cc63695ad04e211247708ed11baa3b1441b852f24fa54646738a930b164c12224cc6d2b5a020c1dd83b9075e1e441c1880d089235844c189871316256c4639369089a165c2cd90a30a2605746e998511c6911362b9856d1bae546472644499bbe3bac02c933b315638f2138c3bb0f3619e4636921b118a262422497fb101a09c47664449896e3b121fcc60d04560c6413a83b90f2e21243c483f909ee133c26d924d10663b84775880d0bf22e521fcc30d04560ee43cb827510923a0439e86c507f2263c99a84f7099e493475343f98d8a) (q (ReplayFast.packedGroup 6 0x570c82f4d2799f63e8c5ab908909aa13340ae81612566417a692d1ed0e05348e342868914691a7634e8a309a431164424880105b1347e67d8fa29a3b12748674d1b883a0b5a68bcc0704a933eeaf18cfa9a13133400e8097084a0252604c4d5099a0c046044c7dabfa0962601cc7d1805341e9f280f499f7127467d4d018942127c7608ec3017533ee67a90ce96af12748678b5719eb12dc7a24b5796ba18645ab8523031633ea5abc49f093a2d7430985370c322d5c8678fa321b24384ac9852f2062146c5394cf38f7a193a5abcb5716ba082400e802300f12d7626684f696af134c00e802716ba5f9430c8b5719ea04a4077842323512d764eb8089004e33ec5ae8d012d2e33d4818849f093a14dc0b890f321de33ccbbb4d05899a13e2680cc71201533ee00e849f004e04a4b224cf589a6127c29185270f7e5f92679c51321b22d5e26984cd16ad1bfe00780092246449c37f4cf180be016c29d4cef876a4812673c6d108020bd4ab782d699cb05e40da947698e7100417a950c984f19247ce49ad82f206e495849a98d9626b244ac0f32f1a03ba3fcc4dd0ede4a2a37fc19f18e51bd6c5490d881f3309c8fd902680871be412780430ff21c0437a88930d0e548c07c46f58086093c32486f50dfe1c0437c952301f21df434340f981f246aa13bcc9b23861cca07cc6450c92540413b80f92385010e3fc8831008a010c00e802d0c921bd437f8807112a26a46728dfd1bfe2a4c3fb95fc99cb17d430984d91ec615acae649a9906200fc3248ed51352574244ac7f910620114021802d0c92201c44a90d29353005c37a86ff135256c244ac5f51f3a436c815856d02e257323fcc6f909f903e637a86ff0df256c4aae86f50dfe03e4ad887f92bf91fce44a87f2935326a42564ce38b0657f263bcc77168133861df867523bd03e600b84ad0a1603e24d4c7d70ff226a266fc3bf107e19ca66bd90b02b133563a182e10a4a0c4c000916a99170fb46454cd3984e3db47ca4cd18482396a666c4670e7a0d4c58a4bcd844a0bb48c84559979a15642b28ce0999729344358a4a99935cac0129748998f0aac01f807f195a0f8c12a4cc38b0a6542660c5070a4117ce1f484550f4e0f2c08285f2997f115c22a80ae874f47041d34393871e0e4c8854cbb821a621265bd001134d32d61f696d699670fb407f9903026932c63db9440994b15e42dd4ca199423292258d427096132be8ea94de994b0f4cb044ca3a3e631c47be815f1edd32868008914993b1f5413b83ca99371ccc13b87369933654c32946d58a3a147c36a4c958ede1c1a649d0d52cf6425a648d3bd062613c4a304c8fb2c63e724c9c0b71325323692790269827134c6094c8b84d61e9a382c3070e09321e17a870893932724c274c7fa4664e5c00b918098fb2c44afe4c79972a2e4c4358b6698e305c4638816520a90c7618e84fc9247449c36289230016454a638c16502d64a948224c63a0a612d482c4c1398261c0a13cc677237a09e40564c6185da49b262cc6d105ea27c262ac6d105ea1dac4f84c53a64a5c7a628c7d70faa12aa627c4b720a5312617a86d1244e304cc214c39abb644a48a94c2782ca05c482a4c2589ba4532611c3b50762076a610c10108ca444a60fc6f50dfe136260ad87101e1304e2bd8d8e8eaf209c17a87569823064c93c4c0f88a611549334c0997de1c22603c41505ad300e5f783072dd50f561ea91e897ef1efc2904bef903a20b494d4ba38eb21c2238bc56d101a504232fc229065e59ba2f2c5e52ba5099e13387170cbd0a3e22b81da84c7098c1a3828e974315b427684ca97331064b774b8f8d9613743ac877c9717061499846f1901a1bc4a3d4b79aff24e5a448c6c511212da617091391306262c89388c722a60004aed4b4fb02233024c2c2df050626120bec17d2a2d2cbe36884e509b109b6170826d21092c7eba080c12ea12c4636d840319052a5e25a906e818b03140228197073a147407b426d85b6548c368826d05ba137483691a70c9252343268645061a420c1f98e5f2bbe100c82295fd25362a4c84084d9264a143c285907f152e3f2c9ee9173161e3c9425c970d20f92c3e02c933e952f05a4a0081ad119623849b54a938b021362408c4dd0ed6191c40887089353142cafe426d84da0b74836493b8ae6180cae6426d85b60b7454986d101120cfc8d382252b6a5234aff898d033624ec12b825d04d600fc54b8411161e22048f1826d05820f344d44ae995d2317c4328c4495d3217c43b8c4893532bd45768afb15d22bfc884885f122e26a40714b0f95f20d44576426d8cf622048f18ae915fe2bb41368afa952f09ac382843d07ce09843b482c09277022416d82e1152656d4aff819b208a523420186d1234e116c4c69523067e0e5420b840b2dd61c1454b8af515fa2bb43d5834d15ca09ac16087690eaa1ad44248afb15fe0f6c49d4a97a91a0fcc112803f20fe404454b91ff29012a5e9ac93b91c5202ccac14a938da2610a4e4c4d7283251124dec747051a4e2a4ddc4ef062620dc39049b59f4a075a4d9c4dd22ad26be034866f095d26b63ac87369333199c69a45f98ada4e7440685f9296e261a4c2c7432715258633395f30e65241e26f914e920703fc09948a385c64982448c73f294d223e00b84ac9073265499a4823855e5d0240ad1f905ea) (ReplayFast.packedGroup 6 0x13540148675885a5faa31dc6750a1a18ec13e87d5281519e68cb90508c7763ec5f7450d8a1a18ec33ac7d122960ebc5f7463b8a1a1a7433a84a1093a1a2431d888122221ada31dcb570dba092c33a86790d121c346ac86b30a1a1bf4250869d093a1d54887863b155a074c5f7849d0fae3a6c2528a8c8c77127c42f8aa9148e2ac43d286210c7625dc45a91090ace2984507855b12de2a0a359c4d5099a1c1c3ce8ab28d1319e4286870d16ae1be46bd850d0e0219d432384d5094200a424f91b105ad19e63868675144e19e43448a6d093e12742b38a032b56292a33cc70d144e14345ab86fd14d619e43598d588cf31c342868a270dfa29ac34e8b5708c6536433c8a6d0d670fbc8a54679893e21cc53485dd14ce151453287bf0cf1143634e870d0cea2d5c50087270d66360c3aa8a3914da1434537956110d229a42ee8a4b8a9e299a51ccb570e1a19d450086b31a621c9c51c879d147f2af442c8aba9473280433a8b570e1a1acc6c186b103a61f4c3404a018d3a1c3433a8b57144e28dc6c4868d10de21c45198a2d0eaa32acab087830bba5a145158551140114365368d5914e21434535479d90d6217c55f86fd15711df623291ac8d67135426686b50d661c0a386c67513b61c3417a872789aa133438486b12dd51c3626a80290822109c16b468989aa133435a86b30e0d19d65ab87270e1a19d43ce846707d60f9c3be8689146d1e765ab8d831a3a28cc513886f146d1df651983e714d51c361258eaf1d662fbc3ce82f52dd61df48e2870c8efb2d5c39389fd2dd6128424f8d8907c228d4536885310d229c45348435237e46c42ee87c30ef928d643589fa8fcf21ac4388a9a8f3b1c9c1f389da8e4f092c7578eb317de1c9a3beca650a8a299a393c4d5099a1c9c643475b804602b2393c9db0eb2092c7578eb3093e300c226824b21ca1c9c85a8b572ee60af493e96031fce0c4c5268a4f10a6292a393c44d0eb6092c87290b50e4e13540148d208eb732acbb9880129191c9e0118727062602b47f3472796ae1fb4524469d89aa00a417a82d28d2b114c16c468990ce28d233ac24b04e73abc7598bee8497113433d824b04e619d434486fd0df21c9c34a869c8e4f1284014801d093a2ab45528a430ce247d43948a3504b2292c11a8341211d1a7637c81d315421f545f746898cea1a2434e86990d422a9234ec4d50052127433d84a1049609cc33a86890d3a19c439486fb05a51a763508aac8d1319d4139824b0cf62d5c4fa84a1093a19c4250849d23ea1c9c51a8a3710a628e233ac67b09421274344867507661fb2346ca3710b228e2344c24b13e919f62ee853684e719ec26a84cd0efa11345ab89f70ea23a0433d875b04e62fbc6c142738cf611345ab89f70ea21d1485c867d0eb6092c250849d04e60ecc1f386750d3a2ab233ec4d5094212746704273889a3a045ab84d3003a009c249961317de2e8c7c98d7d083e10342128d2d041a18640ac80ef01f1092e139879d0d1219f45ab867b04e61d6c3ce86890d1a196c22684d50fce1d443428e811b1e29b4552873507ce09ac5d1824b05751f9e5ab82730f3a1a243ed8ab28eb71354aad87e68d1b348c3468ab28d1319ec3ad8d1d07d629ac3448a268f3b09cc33d84d5099a1df4139879d0cfb19fc33e8ab28f3b119c2268b570f3a28fa68ec3ef0eb528fe33d849f1566360c55287511ab21c047408e851a391e763ed8b568d1f0f3c3ce468189aa13345f782f50e1509ce3478a3f0d0209ca51fd6031af21a3e37d8a3f0cf61c343478d869b27034c80f4d8796ae1f6c51a4ccb93fa27ec43589e6947f1d648e286fb03a6196c22684d50052127c24e8a3f1b1e332c6c382dd05ae100c6c995fd212a197484f4d93893a3a6c32e8ebe999700749e94a49999629226c7c49d217219748574d89981228da67dccfb13b5361e24e8f970cba3e82386c4a10052007438687b70ca935e6340868f145d1f9e24e84a10ce23a6c7598ebf0cba1d14555476da38a0952346c68d14651d6e26a84cd23761f9c3db8702889b1db45ab84d5089a3acc6bc8ebf0eb6556a6bcc49d1d361f5432e87450ee22aaa226c76d089928fe521868b147d11363b8844c9813289c4358a34889b0cfc24e8c0904a611323b6cb570eda35e4c7d8c089af3135426683010e121f443e98d791ab22ae4559885f14d535e62088d789b0b0674a0d4d839a622ad4559886b14d535f66be8a9b153a219c54c4d7d9afa2ad44398aba9afb21b44348ab29af7356455c885f156535e626a802905d60b5a6accd5910c621d455e4d5f9abe218c4378abe9abf2ae442c8ab49ab329c442d8a6c9a6701bc5064d319a6229bc4338a6c9a6321d44378aba9a5f21d454d4d2d9a5a219c4378a1b041629b2696ca1d1576082c43a8a6e9a575c642cd4d1dadb21fd4afe4cf58352506a5abcd1d19ea12745ab90ce974713542668bef1745347ea1c81f896af347c5ab8d29004600748a184cd09f257c48968c6513b934a625a90e69a4f127c24e89fb0aca152c4e995ab13d9340618986c525c933ee34689fa96af33ec5ab8d291fd92d5e24e90cf1d8200747618b57021633d267dccfb1f463b0c5ab90891d8213340b7816102d6349c86c905f20624a6c680851f26c534a624e90cf00ae13ac67d8fa316ae4224269802705da428401b941f2836)))) (q (q (ReplayFast.packedGroup 6 0x21c4437823513ae1a346af870d953218ec2d68a8b0a8629f2346c4a516ae21c411a89d72c0628b434685ad0c7628a42a18a2a8727129411a89d701a62d5c38684a10b620e4cbcb8a9510ee2a921c9c4a1093e1f441c98a9510f20d9c551470d894a08d44eb8b570e1a2a9c4388859152a2aa42d6863b14f2150c542470d81a60e4c4fd8b5701a6129425086570f861c1e435855b15011c06231872b2d651ace22991868d5b156c532467d882a320a11ac235094b08ac4f344538052007435786b518dd08d64eb8707046a10ac20c84a505da114a252ca3516ad114e5ab80d30d6619f4438886f100e128424e839308a6357c54c8aa314b618ec545823714661ab48fa84a48d67427440690968d5b1ab4252c4a5155519f624e90cb101a431231dc49f093a19f2229c0d307262d5c42c8871100e127c24e80b1101a431484b84530c76324c35486b3046e1a345168a31094a19f451546b3893e127452a8a6114b2129433e8a528c771274862849f152a2aa4517863b0d522a84252867d150918ee00e802321a645ec14480771e75114e26a836907de1ad415d9773309508d65ab886f01a61354014870d0e0208d41f784530d6a5dcc169445387262904551863b0dce114c52d423581a60e4c3598a3314822a8c373823521391ace069839316ae02c440690970e4e18ec37386b3145d1c9e84b80d3072628949f286b28e1b1354014801d1a2e1354014801d0e024714603825c8e032d5c4358807045613540148d830e0228fa383c4d513fa275c21880291a351c0616984d5005232ac40082d68d3b008c05580ad0e56563a34ac543151d1a06506801d004e2a0460a8d9287271284340425b81a6128400e802304b647143db8a370c9e1abc55a83532d0a34cc03e82f91e65096e014801d154e4f9452f825b07de649c54083930aba28321c9c7b1079e08bc5ab849f093a45ec35a82a90d5a56ac55a8aaf151e0e4c252874f215d1a063db86568c7713540148c0688a702c484e823914810dae3da87f510650d9e0e980ba852f1efc29342739c5e02ea115c22b1a09092e83b905102be408a115cd0906ce092c5ab84d3004e09cc1b5826107be08ac21286808457092c1b5826107be0fa41f383b7052e034c115836704e6074c5ab8029003a1c049788a4308a629144298a47195658f435e44538942007424f8027085202ec50880ef04dd0dae125836704e62d5c26980270c76109434e43678496135401483eb04c20d9c1b582d286cf092c1f5826109aa00a434a8492849734241b3824b09a6109421397e5004e10340ac84cd003a13dc3f8820d182a114a1b3c0d306ce08aa125c0d30456092c1b3c367090e2774380c4d5005200742268c830816477412a46fb889a277231dc4d52d050d9e266801d012d092e2698027083e1094206842702b211e41158b5709a6007424f80270ebe584cbf2824b0e0218ec42480eb0f066452125c4d32fca2d5c00e80270c26083442680ef01d6287450d8853143d08ae269801d004e34241b3822b0496107c206842702b25f945ae820d01de114a31dca1d143621a450b424b8496034c1b384870ef612148c48d0916ae1354014801d0046277422682d319060cc4395840b08221c04949820d00f20b02295c16921a50d9e26a80290a56092c26a80290c760d9cc3e463b81a6092c8c48d0916ae135437d89dd089a320caef840b082218ea37dcd0909a6009c34ec41f0d03103421381590c77007401389fb13fa275c4298ca313fe03bc1f4888c8a1b17848df445381d6275a226cc6532c909ce1b584d500520d9c169424b96ae034c4fb824b089a438c3a0827321c911365ab80d313ee092c3a5874521d209ce26696728497034c68889f6846728dc553920f14bd03ae07c80ea84571354014852a81a744ac119827304964394069822b1fce0c4c4ef422b8eb6034e383824b04663abc7598bef089a135426682c70e12034cb758cb1049608cc7578eb304e6143413e8b57003a102c2019293195654c43808f3f0456042a226c0d308aa092c1198eaf1d6609cc286827d089a2d5c26a84cd003a008c19e83b317de0bd438386810e12102c2018cb1252632aca9887011e7e312c03e423381a6113424f823303a61d5431d84530d3a115419e82f50e0e0f1c38696ea88a718ec37d823303a6034c2268b570942127c383840d08a65bac32391b10e0208ac24983b70e1b100c8f6470789aa00a417a82d68e031c043838a9f10a62a72383c85d10d22afa380cabb157a215c54d422b804608aa37dc23303a61f445f7823301a632c437d423389aa1334643850d04fa1c1c38080d3084609cc286870d1482296c1198e6d1ce22fba386c34f13b91c1e21380d28e0300a400e968a81a7034c4f3429789421274394910e85230a5c1d482908d6728ec119823514ad09ce226824b04e5034e125844d01a609ceaf890b481a714341a989f704e6034c35986af0df70bd4b7546b396ae28d44fe40d396ae11b4286834704e6119c12590830d66034c5248d8308c61cac42686130df31f9c55d88771539034e4ce917b13c22674b3b824b003a009c07a902b13d6034c4e946b384962d5c2868353069a09cc00e80271abe1acc51f899d0df22164530967722f603d454191eb141d1be65228a5f0df60c1c8d08aa684e7092c31d82728d67217c3ce8a468d13) (q (ReplayFast.packedGroup 6 0x128424e867b0a7e27d43b186708d1334143b7809a8b87341434a84a1093a026c3b9876f0ec619c44fa90b50a7f034c4ed8d050d0633ec12d89f2899b17042e184cd13d9127e106913a86cb110440b4247813621441b289e681a7341412384a1093a47dc24f809b16ba185c30885370136226c29f868913f6026c428854f0ab62a1c539868b01a6148c52980cf07a91a2600e8023093a01e45038a0b0d16574229fc5670aa22a32266c49f093a043429f43db88b65232123c6b5048e026c133c8a10052007401180270c79091e34a84cd003a026c3b4824704ce025c37d4267848e026c3b488510d6a008c4f38267015a0b1c4fe867b0d120d964fd89e307b61f2c2208cb684cf279c123809b0eba1da442886b10d6a19ec250849d23ee1a54014801d0046009c4fe89f513f627cc34483db0f96269c4bc892b06ca277c13389ff111618f6693865886cb09ac1b2833d08b627fc9cd89e2887f09ac21f42478d6a19ec31e824713ce27f44f0822f327a27ea31ec22f0d621ad433d84a1093a47dc04d885113fa27d44fd89f313ce27743d183db0dce18843e595a70c791a5604d84cd0d1b1de427c468989421e843d587a30cae2a92149c3d105250c7626b921c82170c740854681863a579a33ec1610dfd193e3688c728c770fb46104633893e2a4a131c3d704c50c765f9831c8c53139ca21438f8af20e3a2e3c8570b8d17961f891a484030fa410045b389b64c4a2c8d33d2f5914a63da87f28a23142c2f244ff88b25de21b2c3650e011356be998d489a70bd4b6e44a582f64b0a24ac0352f3d114e26891f0872760cc98f438f89b6525a1b4c62919d90a5e0bd936c85234dccbd74273892e5daa11ac75f2be508ce0d690448457127c3dc8528827b177c0eb40d3893e25ba04dc09b01a608cc0ae8291046a04f41158437080209ca069c0d301361f441c740d381361ed4148813d0466057411580d309aa133441992b30ff610cc17980ea852304f404d823302ba007401380f70f3603ba11ac4d3099a127c2de87b90a4d04f69f2809b96ae026c1158cca8137026c344823302ba08ac5ab801d004e127409e80f701de1efc36982350b560a4443b887509fe2a643e987f503a64a6a148ca670a9629a211ac23302ba007401380f70f7e127c290413d845604f452882350a461ab211acb5701a608ac1198297052229c442e8a690b56299406a8234852f057426981d31d6e5bec7178e4714d6057c3a78cd085231f4c148413d96ae127c42f8875052e04f4119815d099a00741b4823302ba134c013950484e70574266801d06d104f611984d3099a05742db84a1093e009c417823504e61f4c88b91b1017605540e98e47144204f453142739506035453042358942127c139409b846605741158b570942007424f802714da08d404d85ab14fe1a2452e80f701aa09ce71982728137127c5fb80d316ae08cc1158a6d046a057426984cd003a009c2298ab31ab253cc88b87c102aa03dc1c980eb0836026a229c23309aa00a422987fb072610b416b439382ba007401380f70725114e53f80d304660574014801d004e20cc8f287c1154a297407b80d50726106c12e8a430472407a1c9c15d09a6133400e802702b20da604a80ea846b057426984cd003a009c27f8a9b0fa61fd431d81d325361efc3e085b701ee29fc52e859101aa409a119cb570942127c4eb8235094a08cc1b485b109fe1f4c1c98a9b06ce18ea1c9cb5713ae08d4252823306d216c42d988770ab629da1b4c6f90b5a1c1c4fd425b89421edc357864e846712945ab8495046618ccb018d5e846712945ab89d7092a08cc1b4839304b621bc11780d3094200a400e849d18de1edc352864f2d0a19ec2298a0914b628cc555806f07b21ebc28846338466275c35984a516ae275c24a823306d20e4c12d887110de1c3411a4393805200743b6825c86d3275c11984d50cf908ce11a89d704660da40cb83a486d308cc25289d716ae27ec435842f13f908ce252823513ae08ac0698b570942127c1c98631046618cc6c186f9016216b43e486811576297451f86e72362290c34e849d0322065c0c38199313a0da46048237212a41b48268f87283e3f421b4c4d500520da2340c63316ae129443589fc86d30da438082d88c6708cc252823513ae2d5c2d886330c7634bc54c463b90f221dc559463396ae129411989d7046a16c427f87d30942127c1b344ff89fe2a7c42f8a9a89ff21dc4328abc846708cc24ac7d1046a0e3e250849f01760ebc8a542918942127c05d4233872618c4252823513ae034c5ab829114be0f3c3d88495146e08cc11b8699213a13fc3548aaf0c4218fc4bb88b5071d13fe24e8a37046e425431884a10046357c55a86bb10f21b8c8888a9d148a02b42d686810c32182c7e8811320da426402b942c892b129411a89d716ae12542d68a812c06357c31d8694892b2d5c26984cd153a16d443c87b924122ad2148c393094a08d44eb80d316ae1a3427f8b5701a602c41c986e7094a08d44eb869913c21eac24a849d046e42543478191032e061c0cc891b20da407c826989d1f0e25d4482846d010e02dc048863f052222f4311959889ff1eac438886f093a357c52d8a990c760dec11b85ad1516427473790950d1e29f427f88090322245448d88b720da2414319846d096e0a42346c4a516ae) (ReplayFast.packedGroup 6 0x2d220eec81303b92ab69f2914b055a095a555c20f2d3a0852554d1bf14ed2a9e01f807b198e4cba552c46d2c2d2a8e4ed955495432d0c5a28853168d200e401850f0f3d2a7e1ef8256953b13bc9e84a9b99b62f2254cca831fca42040cf9056950708cc7e581a11f85219e541886710de21d45d6486796da219c5b74a958b02338a549c99d230e095a547d2f7301664cc43b8bae951b64e434a4873974e2eac4298ba88a6721cc4308bae822314cc088496f96d625bc5d44a8b80325cfa3e4c7ed0f912a165768afb10be2bfa53bca77150a21d44318bae950f157c59b4a85974e217c5d54a8397522e9c4358b6a8d3f649434f4a81976e30a46164695ada21a54c9a8b6c868b2cac1a28b2888cb11942e34a7f988e3134c3b8c5c94fb1f5cb834a79b0165b4253bcb6b16da216c5b84a0b808a282a539c46508c21cda455c83d0c2a22aa538cd4b1b3a366442f8d4694df1194a6c4a6d83165a8a535d5bb011d1c462b5871094d3012c11549b5936a02aa533d053218e493c8124a599186256c47888bd129205bc0d484ef14b25c0a532c8ef11da2384893953e94c7001ca0d4a61807a28ca52fc605023a194252ec1a92545296e2a096b694b315041fc43018602120c1ba4a5785764e1a52ac32b107e11fcb104a53808a0e740c581231d1d29463c098989267146428a89328b7b599429b857b0b79293e13482ba949b01fc687805d26520aea525c57302d254ea23ec85f18b509ee2c49844824f0ad48a2808108fa60cc093812f224a0c9c13d42d38d9648bc17a82d294930e241c183bd075e636a4f8c30b13e108ce0d482328f771eec39b4a47821e14f2522c1b50d61290e0e192aa948311b430381f4947f00dca0f4a3b806a05ac9e394209473139c29785f72d6d28de0b791b8946b5b8cb30858b0f0e1952519c0c30055220e44194d89463503c9d34a2f8a1e0332516c01f02a528ae2918bf115dd0efe1df91c323bd14162728504945305a478e4a27842a322c10c4a25842a0864645837487ff02ec3cf83cb07fe10ea510c2a7247d089e17c8226943f0e740c59554943b192c9624a1ba32e416250bc16f02d640d2508c19d033e49ac82d4a0f82de05ac81b4a0d842631c2505c0c3044a00aa382c8310e092826112881287f70e7402282250dae0bb46418bcd2c16581c1fd957f0f5a4cbc58f80ff021e0442503c2a72f85276e00c95a28d9b1b3c4ed462f8d9a18ba500c6d11401280e8ef85c70e650b4e01082d294030bd4afa49ff833a5f1a4fed01f209a465c84c49fba6524cba4fbd9292f96416a4fad24f205527ce0ce938093db1b5c94f488b80ae449c49f80a31116521a4f5c51b15dd279e0038fb293c73cac31b8f4093c310745cc49df82ee4ad24eec56b09b1276e2c184d893b30a9cba049d788025cea4e9c57f0eb5272636882f5308526fe2bf87b0934f138c4bac6d70f3903a617980e892df21645d5496b8dee272248dc2e70802588a48bc8e3209924167e8944d211d240e7f4944d216d0f5e2b69491307d098e1eb913704c52406aae925a916b00e4aba48a189ca1b448ae42d3866e0b4a3b4c8270ed21c2244ec0872949226e17c9830911b0cac60783768eeb0b9c3ba488b833a0c349b848878f42162a442d3cf2089220699287b0803b00746244879803a307a434c01d18a5213600e8cae902f007465945a3803a168a409c01d27451eb600e87ac90130074c2e4093803a024a087c01d021d200600e89028fef00745974269803a09a207fc01d01fd1fce00e96808fe30074aa147e7803a64b22d7c01d0b5d1f2e00e8ffe8e5f007439747b7803a512a3d8c01d24e51eae00e94148f4b007491c47a1803a1fda3cec01d29a51e0e00e94648edb00748a8475b803a489a392c01d0e49136600e84d88eab007488a402b803a00aa39cc16920890b561fd833305a91c9e2f385c68e1b0bb494a427ba65e09ea383c58530ca498a380c76524e9131e00984c7120208f237fc58123d91bee929802126551be608f90108dcf116444294d88dc7203443d46d3805e3df2359c19d03964e9c82246b182ea5922357c65b106e1d2429692588d5b1d9464c87388d5306b4277816928351a962b989a48d3b1a746a485491a851a762b0854f1a7d1a5642c885f175916b62d685ab0879037636287431921036e06e800301b51a2e02b84eb2742000ca0f46898a5a16fa338c9ab0f95196600e846330b918f634391732a95171e00e930b23aa212a2c9c1610b25170e00e84db0c161364963925b08a5164e9e499448a7f10040bc96f105b11336a9890c3051a0a2484944a185b2104c169449d879e5822133c2d3234e4fd212dc74d260d091e13e8cd4845705bc67a40298a5e00a2076c813137e5822069d9232195026e86284b71e7500a602b9384804f009c87a90bf0e8e43ea013c027217a1cfc86040278e861d3487b4023a41a5b5a00ec09b16ba007444b8d04803b026c3448d0501a600a400e8023004e21444ed89fd048e226c443889d04b619644ff89e713e60f5c3d5822b138a25ac48b87ef0b2603b44eb422b8b8e1284aa440ed902644642c689eb0456033c076960913c1091e06989db0b86127468289fd099a277c13389e7069a277416389fb0f46091a133c2671a091336014801d0046009c1a389e71142227431e44a1899a276224ec6891a0a))) (q (ReplayFast.packedGroup 6 0x1b14bf744ff8c325f943be84ff042939167228e5320fd1d5603c96390ea9394e72290d31ca639147104e539c8a3e64728c18f2b79393e25a90c49c9b12d47f74e478e8a4d02722d2a51efa03a470c4e4389763c92720d2c71b5d38e6b6487f089c31dbc2704e379f3a38d625d8f048c9f17f432748fb8a4a0d5c00488fb121538ae5498e298e8a4d0a6e4c4f10bfa3722713c18d0a3b16cc28e85c29c47434c710c4bb1e7538667928e0d8976420a379c4db0af259a437992129c0b1df42f54e038ede53c26ffc4b921a537f68cd9176957b148c67b8b748fe72af4ba04415844a1fcc9494255882a2aec12a4dfbac722982512c491295e5f4c5124df99c92070a1ffc19f283503161ce80c5032e0ffa6e4c5751b9137d67b7830d2c5d37ce2918d6698bb26e41bb48fb91f631726f4c03f044a0cbc5e687ac8d731e043c686570d71070e19f8253007a070a113c197044d379e86680571fd527ee49989c68387121c5f5818b0252070c4fd93ca9bcb067cbd34de3833e000a4fdc01f13f51d963b2889a93870c7c4e146a7b26e1a9cb074de197da47e450b47d98fb215a22e4d1270b91377e0378ac08cc3479c45c447788ee19826eec0491e691cb639684d89bb7048408f901a99f7199c67d4dd9867e54c415e8b268d63199caa99396880f06d43588175080e5e0a6ebc65b24b137564e495ed0eb51c863e687cf0e41374e0e589b69b93021436293ef2a55371617c948f2c1d25ae0ca896b297d1d7641e875d0e65370619494fa91431b4426c46598fa6196237fc4e50d9a228437f87f69b7f2c44ada80c52e45183e0c8860e9b7b53d47954dbb852e3c726dbc0b7035a0504c51952a9b6b067ca15945a9b6702ec21c4db182c2417a6d7d3452d4e4a4a252c4870949369e1e297529a77479c69d8538820f084c45c831f020d129617384a4820f041c0ed4cd38b1a334c7ae473ba24e252405185cd061a1cea6d0c4870371299645f88e12eb252ea36dca6503e110260bc848705ce10046d084330f8220cc36d84089b471b44c294c6f824231ba6d0c1792e493676bf099369b275ccca2394228eff46bc407880b0efd363e0ce91309b1715b487c4d89a9ea3f426c3c91b1b07135c29f4d7da6a23ce26bdd09511224322673d5df09ae47e2500d35d11791da67f398031fd908b617a86d10ed108a6c7d82f50da2280420082d7004a08a4116833d2d8a0f0c1d8846119ce5f1c267882d311a1c2a551c18b154535e62338be69ae3014c65e4d5f807e5d4403b4d59aec22da2551c1291545354e142949c8813542c2044d4f8c6e2dda6a5c2e100a602326a4d3fd198203c26a3c8972cbd193e327940080a7231402988bc8cf3408c0b486789a871b4417a94129a7f45ec9f2918722e2568269bc7db0c6e369a699c637273934c6abf8c609a5f05c44069369092a230c26497f49a5b0bb40c8857f2f16100458f95df094a1b64102845295470e745514d278c06125426495469a47101441945818b0214ea690c7b721a534768d583db87b654ca68bd7d331b1342624284790795000e0b4929d0006298a0dcc1b91a0b05e410a4cfb8dae1cca5fbc49717ed33d60ce8cec911713ac445461b806e5962270c82509c2186a676d495011d338e29798a499c34af48984cdb91c64142666c2e33155003e171800f2539332e0c5821880a724444ca912700a5331eb878e9a997b0b84a514cb785be0b847c34a038cce1b5c5014cb384660282658d195279e5d540ed4cafb15240b264cc00122a5325636b8337257d30562898c1497ef2fdc8b34c91861a31822e4c5c9124531263a68c4898e713bc5344c6f823e4062632c21b0fe129a60178a6881db1ebc07645c9939e17246a24c5d850a18dc6b84c5b823a2b6a62bd5ad2f0e45f2629d44f25f91cc639888a4946328c41ee4c29a3ce30a407b4c4d85921362625c7871b15312631b8cbc988f1b14c6b4c2d87ba511ca904c2b8ada28da614d19f01dd30860ce853e983f308cb6b4c13a5d25ada007c00f11f9303e86d8637213121a6170828529990eb628f851d10d1014e17087430d8a0c4c2788b6919aa454c4e791671a8a3ae438e82652bee014c22883ac9813511c2ce4c07ac721fc2601c0352ae92fde469860c97e715542ce4bef8252287a5e4d075215205bc7c74bb798a23b3a58acbb7162a3d925dbcc711f52059c7bb48ed8b4a1d6a423c57503425ac447647ffae12211c3ff84d897572eacab08b50975f14443ad4ba38b46304a5aec2f50da22d74c314b99a78655848484b6d89e206b4a9592e9014d2d760bc827a96af4ab4327d2e92a5509ee13d864e969321ec2a285cc965f5abc8264a9b965e219a2acc55915352cbe8eb8a7694e3352c5388b2f10ee21946dc4b2f94e2352c6a9885d1a9d2c7e0bc985e82af05e40ab4b15a06e05a4804447d98ae11f46154aaf962a2c7c6668aae963f2dac1a38b5089c3138426b857d0af657f43814abf8da20bc43844abda3562aee1ed96b29573062c094976e8f77135c3dd463d8cf618f22e1c5790b851ace0e086b2956b0584ac04803870a200a549d1711525044603381108777137464a432587760c92317c6450c5d204632088109247021449146f383a61bca1d3c3cf074d0076c7d801c93771d244dd460d810a1832192c3c506492aceae38d369563082403f4aaf8692) (q (ReplayFast.packedGroup 6 0x3a9e01a8e6fa0ee421472e8e591a9539ae8358b6920e536368598d8d215d371e7378e6b211e352c84e4dc3941a1292602c6192ccd283626d969e894b12947538a0d213640ac79f811f1cea42d2506cea7094a16344b58a0d09763c4c6ae8f14941b12ec2c6896b094a3a9c5068dc31e4a0af430c8191310e31c4799828505ba0bd46024dc39e523c8418986192db6621c7978c712a9e3c6a506c4bb006a13c46e188911e6e0c4c3a3828505ba52741ab819d121628349e64dc39e523cc46e38dc31a953a9e7538ed11d9a420a768cea7094a12ec7668f249d9f20dc5704ea7894a3a9c95290829d4f3a9c2c6896b254a4214b0e8f250e7e5f32766c61922b53a9e84d92a509763c82252c4a51d4e4a94841858d12d613c483b83130e8e0a141368525293a42143db875b0afe2a62765cead1a96438a762ce8b2135129676284a521061c3c25a907d1172006473c4ec9896a41f2762cea7174616344b592a5210640446518ccf21093a9e952906c894b186426d94c129ba1292749ca1506e539d6019804b05064f9a5dec121177a5172722c5ff19c52ef62aa8db49037306440d48c98bfe560240dc81b1fce39dc7f3803b0e1e39e4ab6481baa5203a440d909b216a232479f481b857a39d47228e93096a0a1425d81df1e72206cb6487f702623c5c79e857f023a06a40ea8bbc9ceb391474985251ce93a4e25d8f329d2312d48574e8b896a425273ec1a9095250a4b2a4e7789763c3a73ac4bb1e8139a684d8e4589763caa603c5bf180e4922720c777055200fc9a5914522865ae427e805d0c220e4cc1d87e12d0938ae2c288a086e70dcc7cc4453820a14e401e8787307a5ee21b9c99306e6114a47dc7911c550dce1b995f11c8121f62ff874710f91a8e7838f090e1e1e445498e291e190dce7aa837309b61a8c98a8e4109f24b0439e88fb00961df67c98f9f1f361df47d148fb9e163c0c7838f0d0d8a0c4cbee84a88d471a8c1b984db03be1c3c47d8e410eee4b0427a8f050bea04847cf8f9b1f461d045ab88371ede2fd40c0813091f723ec720c3731c6d1a8e1b98e54885f44848ce9292826f03fc09b43739eaa3904b468e4106e6492401f85bf055e5c74b3486a324850dce72082af007e0dcc1898f9f0d8a1d0c2178f9b09522344467899512ce4cd47cb84db0c523e8c7b7881f8c2e207a217c70f2582182c2bc84db044a1e0c26c831d021e47f4a1f85b3085e10c4949437386e63e4a720c03f0e1e39e46864d018352391243ec46d0fb620dc43e463d844a4a4cb53825886e71c3c1538df51a021dc417e837906e60dfc8c4863d184e4fa2680c70f1a0237d69a582a7007e1ddc8a196b900ba39da680c33f04a60a9c01f964105ca189e6d7878d0c4e4d3c9a4845b154d200603f8cad179a200222ac33f04a60a9c01f82e5044a36bc949837906e61e341ef809308aa4e1a52ec2e51c81114e4c9845314ba57c471b4a5d9bea3d5426d8a5d009639a427c92c10e7a4c546808f93130a3e7a680cf8d1f0a3e2c6804e6989b61c3c73e4a5d89e23c2c7818f0105be1d0c18985251e124b0498a8f0d1e0e11b452e4e45833e3dca6facba31eaa136c71b877709ea17d49608e451e0a3e6cb3f88d11f3e3e8c4ca86c516ae1d046fa933497eb1ffc5fa4e4591f638da700d09b09763c0247dc7772cd1114e4c98e751eaa23ec62a84528e3b1b443ad9571262d114e47d8f931c8a0c4c27885bf24924b04628865b0cca39a438e8fb50e92114c7d684a928be26ea229ce0109b6182c3ce853108a61b0ca3181871ee91c7636282df0e861c744cb89132d8e3e8a734c31309e23e3436287430e3a3a444cb88d32b123512722cf9311f63e1c7cf8f970e860b7c362831300ae2f9c972846708da20d47d188291cd123ee7228f548a4b0a143a382df11f600042924e458e1e35447458e45007a343471cc5bf249258e471c4e4589e23e5c2df852d2d921d6c7cd857f0bfe3912745cd510e1e3e5c924805f2c72196c7458f9d14c23e4c3a38e8f9f3e3a3c7b74e919f1a3dac747c6c528c53a2e7ce8f931f0e627447d8f9e9d0f136c73ec4f909ee185c3bd48fb850a0c4c3a382df11f539d67aa84db1cea5a7c6a8870f04923e5a73dc60b1949092601e85bf2492017c9af9339262a09248864e798b7e4924b1c93150fe139d626d969f1ce939de1c983f12d1139d64c98d5109e2136c7cb85bf09ee14b498a85f523ce22e4722cf5f1f3662947b74ba38ee23162464c04b277a048401982831191264e4b5907f1c8a25ac4c98ba31fc64a0c84b8e752f2242c479d898521a939d6ac384df253246d468990d1218a015c858905521b20c4c2fe8b6c974739147308992949312dc86249939f3225ae72292a51efa264c8da8e7500820654524896b1cee3f2a4b5cc5109c61dac4b594d7174656c273bce75297e0bbc73091b51ce641da73acfcb258246d47308e7520ee3064271870f0ffe39cc3b581311e4a42248089081023e1d24c584e758c16535c83b8c191ce741b47928985210939863bb931a93273df473089931f9539a63b998249ccf16cc732cca50f7e468c70249939cc64c548c595bd2c320574822907d20ee40444c990809cc33df43878e611cc762bc83e4e618eee452401d82b5228601fc72bc05d00b660f41c94e559e0a394e25b8f969c0b38142f6477d8626) (ReplayFast.packedGroup 6 0x2356795802f29ae371a2b1cf871e0a2614a6b8f9e8aab0c4c30984f7040e2d342aa856316962b2409485228cf31d141d384a52602344caf890bb1f261cf485b908f216211343628495101a00dc33c92368e8b0e9c252874511aa254671b8e69124b0b7418984f11aba0c6479f48d591aa249499e8ec513463574227c8bd089e4322492c6133136249416e852312a23574758902b1d96146c597c2f5166d25466ae90d2924b626ccb08dc691ab235430999610a462fc41898f8702723e7cabc8cff040e4a223a2c3a7094a1d143bf447b8ede11ea3bfcee11e651d163098f9332c2423c85886130e1e3b4499e93010ef602c424581b919a642d466790228e2f2d2438b44c78a5a375a002c747050a13c404282df0c6e249400284c68997355485d43a7894a1dfc265874512a257c41d34ab19e7a2a5e25b90c693cb12dc81248fd96ba3c721d3c77715622e840678b2f006e31c454b804b0d520e9c75d96af20b50e9e01b833f09e2021436282e31146355418c88c5117a121c18688ff28920ddc00989e504fa23f411d8639074d2a5e2fb84f11e820b8cb33861d152e3d12638c03709e2437479e82e30632355418690e105ce6002597d0991e5639c45974ba19562148cc4d8c6b174262a481696671aaa18748184ba19e7a40a40b8851b023e2bbc56882092ccd2ac63bb937f2aee344c15a808119f2626c27e97d905b62ac410185f502aa03e404888c5118626244ad89a10ada62ac2cd902d101a40c24d0d8bf21b925463a284cb21a2425caf884f121aa0b8c4a88f3b11460c6445e830d224e487c956819d1b0e41524a8c77726fe0ad40408cf9204e13f4bec8ab1040634e23a2c4cb0dc71ddc98044cb899626845d0968f18e200dc37190e321b63acc171874521924cf479f804b0d525abc82c47458ada021485189831b511b8e6b685f71b6e36e437180b121d63d043a287db051235a2371c5f70d8a0b8c31b873f2cb652a44c38f4512a21f6c41b86e29b7304e4278870f0c3a12443bc8db91bfa0b6c1bb830d06323d044f1873f1b2936de2fb933d2f7a12d486590cf0c6e1cfc3ed8837101a5f9cc65887a9adb437436282e30c6e1cfca548f3d267a12d48634c71a13639c484c84b5212a4cf47958b2f809600bc3548b2e9343132cb658c71134200dcb6591971ada438c82c82e302d2024446289891b535fec6d0d7bd21cd35b6b659301006e465c39e80b10d8a0b8c31b965b2952262c463809102d237e451449a1a13612d484a933d1cd1132e4d0968f0995134e26993e89ad705c4a904c6ba1323016c54901e89972e84c4d852302725ef42658c6b1ada35ac63586030a461d143ed8d3724a240b46bf84bb28f2301269bc80d1a6e18dcadb8da89adb1cf405886c505c6203491b840901d5132e27880852142426484e901f0c0620342b686c502e2146c2658db7142605e48264d6ba056438c66690da974331c4bde84dd0ee21c3c86990d117424362638d09721aa224486949a1af7a26849804c6b98d643aa4d0c9a10c265b2cc4d85230e7a31c46b580b10d8a203417192371b4203aa6b5c0b118d7439c635903098e3426c85080b1203e180c3ed880d0a3635b4adb8d6a98bb081c62e49a1ad965ef486c909721aa1d04362967b05c6409c4d0815d18e2121cc354db98c3a12446fe94ae980b05c428d8c050ada62ac1718f53081236dc78f4c059e9e3d4417187411a5d2e863ed8745106e4fa417591710f2236e255bc2e31a5d2a5e41b8a7b2ff5237646e896b8976434a46ecf4b096a3d1a3bfc77f2d1e0dcc46e8e351f3e25ac278870f0d8a5ef47ce87772cce5f642fa8f9b1f461d0441b880d14f61bb416d818b23f258dc7b78ab71b9129ee2b68983130e25244ad85cd0a861c5a4b5c6132cce38da46ed37f11ab4cf4686477fad1e12941b9877f1f3a1ddcb3397bd26023e7c2fa852317e202143628f9b1f461d044068a7b17410f4624b83d08eff38d433d8bf10a465ef4a3c867b02723e7c654986d1f450f464068ba081b3012c038855d0ac6167a05ac11f0116236c45e88c1224e22ec46c920100e2036418a831707a202d48ed460d8da20bacb37940326f1112e362851b09e20f742b988d511b22374306935d26b6256424d849908961dfc2ce44a5894a2a5c5068c050b1a25ac836803718aa39ba602cdc3180935e625b90ae980b16344b58c051af218640c68ee70b1a25ac26d84f11dd2261405884f49dd3334485b88a3117a449c90f819d24d614746344ee7805e371a6bcc61929ae33c46bc8ee5806e39ae7998dcb1b9e352c7a04cf18c32063426d803d025246a4689807930ea526ca678cf117d135e630c908f1e564274189933d2352659c3a18d7921292a5e252858d12d64a947729083097639ac54b8ed50e1e12d4124907c952f39ac3878f21152e00f471c4e6bac3a39ac01b8e6e9dcb2e8c2c6896b20da420c44890849dc312ec85a49bd9dc20b744c289bd21c53b8685a8891216d3b567998f3f05ba0c4c27882850e8e52743db875b1e7a15fc0d68f1c9da73b4c79f46f38c3215e492d86f29d174cf47454ed3896a3ce2768ce912169351e26d96692426351c3bd499d933a59dc0794dc38c32535a5fac741106e2fd2252c4a50b1a25ac6e18ed12022186427e876b3136408c7168e311a9602c2768c58d12d612946e192a518aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399430746439b7e190cada445383be0274ac384528e7713bc39d45c989e2172213dc2f504f526160358dd8845357fc11444c7b1d2131a4b2c0371aa91836c74860c882b011420a492389de32ca203d91b080d247e01f8d3e82f705ec696491b89ce4a5a088d17b13390326064811091bb161c58f475789ba1d5a192c3b30649235626e94da9023204461245e589e2248a2b0caad2b6d11ee23d877f2d9615848cb85e51e7e438c82c802f3252230c4ad94831b4117962b084bb05ca465c3098dd1145223545498f450c061f6c0c58c448ac35b2c309858d09e2148c46e8f3f2056438c025851b023e1b14a848b7513d22b442b088bd123e17945be48dd89760b942c685230c26374478b88d50a362a4c9d88f4488f71dfc387847b12362374869491b88f6388438788dd8c2615e41bf84db0f06136418e85310322170a23dd2a511b9114e2b181b7007e114c189861308f60abc68992a909ee32b4c1d820716a615845a648fd8c2600fc02f935f0b7e492492a84f72602526c29a84dd0ef6541c92b911288f711ec47e81d329e23a7a23dc03f12360cfc387847b12ca1fccb19496596d233544a8c63104fa2a8a23dc58d0c26148c4a0963308f6254481290cf0a36180c5ba4951896a459cb0d902a92831b743c684b51d6240ac01a8eca91fb00fc48d833f0e1e23f43798c9e9237184c9af827d09ee4c0466a84dd016123f619f803f0e1e23f4b1986cd89ba089436887b723560bc436686331d462aec63e48fd8f1a12d498a90d28f1b3a6474a8d712049114e0db84530f1a163438786131c82344cb5c90bb0252180c55e478d8e1e390495290b088a733440db8613007e1c3c2298ed100be1e3223dc4dd08f51bce094818d0de6351a442d0d5016259a23cfd2a5269642c22b1c1b706e6158c442879f11f9227e3b98d168f3f3954628861329ae37b47828f9f01ba196c25784ab004214c458882ed2f965fc444f879f0c9664da47ece37110b0c4c1b9858d007e184c44282af1a265ae465692a909ee60ec094820717e2148c67e85611a0522163878d0d110a495c92445638ac638dc3718f9291ab0b94c37489f9ebe37ac6f7858d1ede03ac225456399a206dc2b188859b5a017c01f870f0c264d2c3c6c5bf24924d7c92a92892602526c29a911309ba541c3bd4563836e1c3c6868e411f25114e15396cb007e0b946d7878d08a509163d0883281ff0a9412280ff026912960b48a01325111fec5490da88a7270c510437782ea0852119c61d0ef228920dbc1b72be2029c002906d006e39bc25280050aaa029c83f84f120da420401b8233210a0b8c1bb8f2500960c64354830d0ac50dde17198ab202108ce0db87770aaa001415a987f00fe08cc2df84530ea508ce00284a50aaa06dc3bb84fd0c3e0ad403f8cf92fb20cfc66880a720da00dc83f84f10e1e4204442803d286a450c23f804906ee0de4186846108b60b6c0ad9045046605a4be84885b0c20e4c44f8bd2908362e426b891a8eeb09f43ba46799d92420a2b1d8192089155600284a5036e029c2aa876b09ba397c72d86d10f0618cc26c91ed05ea530a2aad06d006e39bc836907f0aaa421419f8cd10eee00dc27882e31cbe3c9445183191aaa22f41869089224e184490f819d09ea657c26788410bda398c29a82a10ee9155619f8cd10eee0ad4bec84fd30fe1844842803705c61b148448741101a125491b901102ba05a44429434899760f4be08d0a898f13749f486d10f0618cc8f643a7806e261426541b7800a38642528005014e41b40db968f2106357483b41b7ac3a41fc84180370e1e4214171965b1316231c25a9369012241f4808816900be00f4b5d9044814f3df4002c4a5074e155400280a7098e19e418984f1036e158c01b82dd13460c6445e8e6b1e7a37446e698590ed623f22b1cf2b213239c4736804b005e1aa46e38563209906de18984f11a2606dc16e89a3118a22f44c48995224e454c024933b11aa62a42e495f120592356af889a0836f42647388e6d214262a4327901f209a00f4b2181b705451c5632d89ba8cf3425c01b83131d3a3a846a590d50ed643443878d1321b21d2441b8baa898f00147c384c706e613c47828f9b277a39d44c2856d0bee233c2a88f9f12ce535c2e6861d0cf1131e1b98d132f560c4c7cd8fa30ada1d2441b84c7106e0dcc2b68ded1be20c4c2788f9732de14bc5b685cd1ede25a44ca89cf0ac63e7a263c5bf098e4922053c4a5074e15540028cd11f2642c4053908f006e3ccc74290b3009615b42fb95470d52408c82887150ac642da38ac0371aaa42ec8fc861d0ee6133c27a40a7800a3e4c85880a7211d158e3b58b5c814f344c85d8603216615b441b80a7215e4cf4af89023199a42da053d0b31d0a13c4042849700ae14bc2e6896312ca25b413989271282234c85b84a70ed61c545ae8c69014d00162b189510ac600143a288d51aba268c45e912722ce2d2686d90c931524cf481548d58e8a426c84c8e8b18091d168698d5d212d00161b983131f0e3e747cd87470ada17dc0028f9f1a1a16fc924852d0cb61fe492c8679906e3e8a2b1c77f1f261c3c85a90b1216617dc2b184b5215e16fc99e852d20462a7411490508ac742cc8478ed1216e4cf417198ab204515561d384a50c261d1433c85550ac60c4c27888d5006e0b7418c94d71cd5) (q (ReplayFast.packedGroup 6 0x22407f8005052e05ec38798a90fe63c5a17ec17b03be027449380a683bb077c04e80a7011200140bd83bb0e1e3cf420495f1110903fe0bd829703be02740538089000a03fc0ee93af2f7a00bc02583bb0ee20bf454983db0d521922327d3b52729192619f824123560c7c673974114a6392414c43dba1b6391c87041dd82f6077c04e80a70112001417e83bb0e1e13743b88563275e5ef454987911e7e3d147148f3c81ff05ec0ef809d014e022400283bb013a158c07f40a7814e05ec17886d10612077425d8c27184a3e720eec0a702f60c240538f05013a05ec3c6817b07b601ac05382fb275e38da07fc77109ba52348d5822527d20c7c55f804308025f0c0ee80ff2d350f6e0bd83bb09ba1dc405382fb05fa4ebc2b197bd0d45029e0bd81df013a5e44053429783be02744c98089000a05ec1ed82970c9256d2270c74917cd0a5e0ef809d132625444ce83db1c4602740bd81df011200149d6818d0d2212dc25d8eaf1d664324270829721ce193c82c4691831a02740bd81df011200149d68dcd1ba23cfc27084b51e8a3ce43278dba87b725440ef809d13260224002817b0776267447d93ad07b61dac32486911e7642c4813804b005e4fac08f88d1119a265445d94d700e2187413e90d90e2a1aea348c1df013a0224002817b0c5f19243b5870488b735e479943db8e1e02740bd81df1326022400283bb12a2267447d8e230c32137436882f12a4652348d5845b07b60cf431783c5078e0eccc9889c90c9a1fac99295b10d2123ee26e870f05fa1dc49d78ecd2f7a434c47d90d8933b25440bd83bb21a23cf430c84bb29ae436a4a8c17b03be02744c98927811200142b1878d8e1e0c1e18386d12a4652348d582252826116c19e83c7154d158e3b88a06881300fc6d68c0682f705ec121c4df32a906460c7933082f706441dd81df013a00140bd8f9f1e824374058804b005e53c486a98a90d5240b4673905a82f7077c04e800503220eec27884090cf6249c121817b09fe012c017877d0d52254405ac22f0f1a02d20bdc243124e10240ef809d000a06441dd84f10ac600bc3be8941258205ec4a8c31305c20c620bdc1df013a001474290bb02f617f45ab905092833a747508d4b21611df67548ea51a9642ca2b1cdcd1e76374432185628487249c20486c503be02740c883bb09e202144c98f9b1e0a3e4c2b685f700964ef43a1877d119618743b98242924f10240ef809d000a0aa43bb97c28813077c04e80050322102471b84ff0e1a1dfa3c6cce720a11a5e25d8f9c89ff1a5c799440989fe16340ef809d000a06441dd870f0f1a121c17c894115262544493804b005e62a4354840903165c541ce98790ff71fec41987bf0f7a3672204c4092005249e2fb856d0d8a13c40428f3f1e8a1cfc40688370fb621ec4e589f9124d254679e84bb21b5250617c84870c3a1de4c0097c3063e45da3c6c1911c6d158e73580351e2d13fe0c892a51c450f46c5695151e71064672883bb03be0274002819107a23e7c86e98a9205a04a499e96b92c650f4627f819103be0274002803f0776021438786c50ac60abc6898dad2d7244b465692a902520174c1d83930e7a25044a8856d0bee0f445fb878c87a31b142c690af19ee0f4485d4951a166438481482e109292506362858d1f363e5c5f88fa32f560f422b1c1df013a001401f83bb0e1e301c27f81df013a00144a08d0c89ff077c04e80050e1e091c27f845581621152123c2a7269600fc12344ff832213fc36281df013a0014153934b0b1a0eec278808514420be41868ab9147a148c28d8171110a158ca908c6312aa05e45099448910b221486344ff83be027400282a7269600fc3878f97096a3e74123cd13228645143bb92a900ba60ec1c941919342267404e81df1326001401f83bb048e25441578d132d72627c6ac870f216242ec30c81911b1a526c27f495183be02740028993133a091c4a0ced116d233544a88940848f00fc3cf824726bd26764ce89a1a1aa02c4a78499d83be027400282a72696264c27886c5133a288417c830d2aee2ae451e856318c626842bf8c9e93430be4abb8a21040e0a9c01f8a5c933b077c04e800526960eec38790d1218e37d4442c4b521b5158e0d693bb27ee002c9c945558a360f74a23859e8777561c1dd44a58ed611ee32486d127ad114e36296be8777184c1dd94d703be02742b1847b0626155422984f1094a1a5c9de802f0632232c17088bf13ed1a5e19f8f411cd6335401a827d2e823c5a252c1df013a158c23d8453094a4ef401788cb117e576c44243bb83be02742b1847b0aaa114c4ce89a107764ef401784bb119622fcc9497cb20b10eee26e833f013a1c3c79f8dd11b9a12d4368948d044a46ac17887831e7256c4319995b28260f6cafe96ed1452278434b83bb2b6d26864ce89a1097634824d0c99d08a61edc79d499d83be02742b1847b08a61c347a08dcf1b9612941708053011e5f2c514470d805e12ec307ceb11d95129619f8f3b1b9a39ac01a8e271e2d11ee120861303be02742aa856308a611eca6b809d03be15542298563048211ec33d8613045e13c430796671e6642dc01786c5016a465c8289929094a22f41f9912724020c3438640b5805e012c73f8e830b1a13c48118cf702e202d2307c2410c26599c85884db2582389c2bc870f0322) (ReplayFast.packedGroup 6 0x489481041dd80d6077402a4239a23e596a0eec239000a1c3c16189d903b90b0e01f82a705ca4a4c9a582c305d6438c3b8948d08160de2175c2e52c8200fc21782a708aa1dc43434239800a1c3c36e833f04a60a9c01f82e52c8227640ee8626827f067ca2c8de480ab04fc11c80a701b6112c02a8f3b02de3cfc3bb8f2b006e52ec461895b1e8213746d188072cfa3cf46e884c680ab029c06d8089000a13c402a816f0c0a18ac01b94bb118623c43208777056a01fc67c98332fb2044c07f81f103f2148c0ce846731020de40cd82eb24a22bba320c641006e18140b790e309ba368c388864789ba4fa443c8da28c831dc4871462b8c0a05bc84d8777056a5f6403f8cf93066044c07f989b0c56067c53194368b131dc46d14055814e036c002909721a61ddc15a807f19f260ccbec80ff2d1e044c01b84f11db23b746f090350116015445e91270775112e09f8239014e036c00286c50896162481e8f2b29a2259445e8f1d1e8a362c79e85850c2247e4302852302623c5c08e95b88b1308e409f8f3b08971b1436e80a701b6022400284f1089605bc302903d0b121ddc15a86b92fb201fc67c811301fe148cc4d94bb118623c40f8819d3102066c4f5900281ff0ad419f825301fd18ae302816f313652ec46188f103e20674c40904c8b13029c06d86c509e2112c84d94d112ca22f46c590e721b615de3bc983488970cfc12986dd212e534445e88c3224e23c48698777056a1ae427e97d900fe33e42fa81131bca03fc1ddd055310206741008c6701490c5e05995c2827f28345d180a701b608e409f83171e7e136c278924906fe13e487193150cb6439c39e86c529a2436c41b871911890c5e01b82e92dee40ac864816b023a015ca17931521b50ba682c941f219104fe11c8a0d213501560b584f1117a449cb2588c311e2230446c9123006e067c05b94ad273e02940f7813f01ae01542bb8317079e22ca14fd6cd1a9108e6b47867b014e036c00284f10e1e0a7c174803d0472092402f9639267228cc089839921aa416c5f68605033e15cc36d43998d8a224484b903d20990a7e04e80a70cf60224002870f02720ba411c805f0b7e492414f9861020a19cc315922302661e643c2879300ea0fc41cc954b01621de444888332142425c4068b9e853f19ec38780a701b6027411c9639249216fc044800500fe0a7c886862b0f321e142938399309a0eec816817b21a90eee448873f18b6407a1ccc4db262a13dcad88cbb0afe16946518a9915c50ba679588911e8108e6b18867b014e12d46bd40db800a0e6404e80a7210602240db97e901b504de9a58771008a089411c9471026d036e0538089013a06dc00280db0ee20ba484182a932264bb45a794d68733029c044809d036e00141cc934b1c850e660028ec881b7029c044809d036e0cfc668800501b601ac09882e9210a404472f9083023e0aa43bb83710732148c83f8c3f0a3662a446d8bb921020e2c0cd95cb266e2874aef43998e1e136c960966921122fd4840437180d6398a174c4bb01b7036c0538089013a06dc002870f1e4a077484140db814e022404e81b7000a3c949a58ec8814f036c17480a682a7161c2c495fd2985029e0538153013a0dcc27881210c0a0f5c7b780db0d2e37c426e8ded00d61b449f486410c8e5bccad88e5485ff1814090804b0a3605b4b9a859f08ce25544ac91271176028c1b88f3482a7036c0a982e9a8de006c18196d309ca1dc43688d1b1b4508e6022877109ba1b449f4948d1b4656c432686451006622206dc0a700d6001406d9149026208e463782e90b1a49442918ad085d3027474990d484730014053806b01b64524098804b09e21b1417f812113a20ba42c682390a462b4428d88e320050ba605382ff01b64524278809d1d260ba4b69815d204e2ef4471905485ff001405380db013a264c1dd82ff2da6060c8228e591cba0e621ddd149000a40421ccc1670895036e7cf80db013a0dcc05384f11bda054c090860507ae37c47b7839905521ddc32482fd013a0dcc3028121000a1634035813117e209bc2918be517c6515c3a083ba8d2318447d146499ca6029a0a9c0051ef9036e27880a7013a0dcc0db81210c0a0f5c06d806b000a39547b780c302fe0b9c8fc84012c5a054c18f85111b4a019c25643dba856487a1ebc1631b69036e053809d06e606dc30281210b1a01ac00281311f3e3e1c5f8826f1ebe148c06d945717c60eee7d186111f350e6634b80a685fb01141728225252628ccb29839883bb4d2c153803f03b909ee0bf827a814f029c8a482fd1e0a37b46f882b501fd0dbe24b808507ad0bf605391491e0a00f48a48df11bda1c3c6a88f970b7e4924603935f0ca614d4b4c89b8852f058c0cf98a12e6508e644e88cb295903fe1b79434814f029c17d80ff1e0907763bb91431cae5ae207fc005054e00fc40040a7800a029c2c680ff0262148c7928f1702f7146cacf40ffac7e5a3c04e81b71ebe04747c3858d17e2148c7cf80db1f461de424480ff056a2f4a07fcf9f1f0e04e47ce95790e7e35ca06dc16d0d8a1d04406947d12ba25644c488d92ff61ba411c80da814f02741b98e932c7e3cea002c0ff03be02740538089000a0a5c2c6817b09e21c3c9d681dd005e480446588bf01161fcc044809d0e1e08a407541dd85fa07740ef809d014e))) (q (ReplayFast.packedGroup 6 0x252c2e4916717c23e6c7cb90171edd014e3a1831309e249ec46288bd132a449c390845322ce014c32d92491d290bbe7828ee51e550b96061817f0802524c66283c907865e72152d3d51e65036e06d806900aa3ccc115c1932b79036e02a806901b608ac799803d21621c3c62a90b5096a39e4857422b80aa3e4c06d80550e1e02743f984dd00aa13c48478037297622f4368912722462f8482882270eda42ca113c8c311e222f44a4816f0c0a06a452d995c81b70154387809d01b60dcc11390b11d0e3a147408642844f3a0485b908f2162534445e96f720a2058488284d32165036e02a8f9300aa0774673805501b6077685b90510d8a40f206dc05500d23a047998e85216e423c362889129a242d445e80db1b16015c8599017215d036e847803702de13c4115941b0efa028e0ce8585306d01a602a8005013a028c034899320ee3df472f8e5b277a232c46b80db03ba404425d811f07ba420c73a90450ed61fdc83682ef02a5077606d800500d2028c4158f7c81b70014034805520ee4ef446588d701463df426f809d132601ac7398c11060a40441ee904480d301a426f84f101b607741138c1924f20c14813815d177a4152113c4df1821077606d81dd277a233c478812100d2137c035800509e2163430283d7182204c42919279060a057480194572f36146c82b98b520bd036e0ee81211cea01a405184f101b6425c30283d7122d077603481210146015427880db2162181406ec3d719b501a625b8121014601ac02a84f10e1e02741b98f931c6e3e5c3028e752be20f5c7c38f9f1ede037432d84af053a577c200801f00d20cf426b846102b5036e04e80b58b1a3a4a051c0b50242028c26d802f009612ec98a80db18724ef446781371cea23c40d1862f21b606a427c97990ede439a0d1d5f1213504de05884f881b7028c02a809d000a4c5425b8121215e42cc2ff9457156a05ac82881812045028e05180b580aa001401784bb1cde57c484140a38976015405180b5297a22f489395f1277a42d205ad5f121a5028e25d812100aa00bc05180db1b8e02d4053870d216902d605a802f009630e486a90eb020f11b413340b58242015427890b10c0a0f5c05a40db80aa26f473a90b721620e9c053c7733069028e017804b09e2028c61c90d514d24372051d0b114d242ca02ac00503ba015409881a30cf6028c08380a701b63c5c08e837f1e8a1f6c56e96772b6e50fc1754055834619ec051810700aa0774002870f096a3ce4b1c8dd11b9a04dc17280452d32065c113839d0d4e14741528c290961068e05380db03ba041c05181a31e7e1ddcb3482eb9e2e3cf4131c16b244a06a446188f12ca9068e0ee810700aa5fa479f40a381460774083968f1e81028e36280a303ba041c79d810703ba029c06d903d1e39028e02a809d000a029c0ee8107063e3cec13180a3053a22f41869127225e3ce2051c0a703ba0154083822505ca594c6e684f10e1e098c14e95df080222f418684d70db2449c05181a300920aa43d94263aa123c5a0d1c30d01460294024819d095e5cbc0ad8c9d072a2a2a083c4bb020e029c017804b01b613c40d1941d20b1068e0d18107013a3abc002842e834712ec08380db0242029c017804b00aa08bc2788ead1d62434c0b78605297a099c1ed88bd1182069c0d1912711764804038831504c5041e02a80a7000a13c417581070eee0aa419f809d073200bc025808928361b9465198330c85041e3bb82eb2cd20bac04e8005020d0bae0538055055200bc02580db000a13c43bb82eb05fa41541b283fe85fb029c27880db00aa0aa43bb82eb1d460bfc8688e9f024200bc00284b7218a0bf461f808b117a230c89388f124020c34c0f934909a2112a17fc0a700aa022406d800528ae5fa413742eba97a099c45e8467224e5eda133c1210c0a1a6a02ac05504ce131c1758ba32c490bae26382eb00aa029c06d84f105fe067c826889120b1131e175826700aa029c06d84f1098e5c1475b905b02c22ef4a2b902d21ba134e0cb851c898f0274053805505d6099c06d800509e21ddc17f8399acd22a6217fc02f0096487ca0d88cb02c222fc451904c85d7099c002809d31c210ba161d66921b9099e06d8055014e13c416182eb05ce0bfcb1286d109ba1dc49f487090f7a099c1869201119612ec45f94bd21a50bfe0538055005e012c06d800509e20e641b2941b033e4162175c2c301b6015409080a7000a13c404e82eb06ca515c26982ff09ba08b426390e1153218241ed44d3805e012c278941b0116067c45e88c1209a415489388bb12ca4804038905f061a1dd21b2c08902de2d82175c1211d460bac72442ff82424354175905a8587015417f82c32c4a13743b884d28587189c02a80db014e00142788c3f05850bfe3138523000a0774098813b01b6015409080a709e21ddc61f945705ce1004161862b0b0a191c84e90d5205a181428d869b05fe2f445f288db10de1ebc1b2462ba0524374868909905fe1b4426e94c8858700bc02582c328360c340ce88408c4f001422ac09d063f0b9c20091f902fe135ca4982d700360c7a225d95b09ea0b2c2fa8d1e885f061c45c8107080b032c2e14107820e58ba18fc2e7018647e4c0c840502fe100426b8587063e5e74b2482d707925282175c60507ad0b0e900910324020c6446582e3117e) (q (ReplayFast.packedGroup 6 0x457c28588110ca659bc4a3953280a702740298089016a001403480db00a6035c09f8297023a0c4c02a870f013a0bbcae795f107b6327a14bd3d51e2d04fe06b805300d2015415240d780a6022404e80b501ae0c4c02980db00d20154002870f013a04fc08e829705de573cb1482db07b6435464f90c50e86029c5f3846d21b10bbe08e870f07b63cea14bc11d0626014c06d806900aa0014387809d03ba56f40ae83db1cfa43420eecf3b05263cf209fc0d70626014c06d8069000a13c478b902d204e573cb1486c50e8628f481282db17ce0dbc2369029014e40c206bc05300d2015479990b701d2015402980db00d23cccade86c509e242c467b8605052e060c828405380a604fc3db809d000a01a402980d706e60774189813f05de05ac73e82fd09e2315486d8747096a431c2df91e7013a457c4d8857f21322a6416e8d5285fb1edc79e42ef827e014c06d82ef0f6e40a2177c0db027e077402984a911a2254c62a902b10fa40c43b7861729a904fe0ee809d01ae0dcc02980db00d20154002870f04de3cec8138e9f023a39f4868813f0e8a00fc366413f862613c4387809d29ae17d409f822920a9077606b805300aa42c40ee87b72165077604e80d706e6015406d902302d6047485880530bfe2ad4a17905100ae15fc8af90ae81af014c26e860501ae077408e829307fe19447cd8e2b1edd077606b805309ba036c7af83a720521b4426c85852006067c6a28a651195035e302805309ba036c02a8f932046551c2b588a080a7036c04e81dd00a616341b982ef023a05ac73e80d701620b0a06bc16b006a0c4c278874305c232f461c837f1182001c39088d901ae0dec6b842ef9c5a40b47188b691a963354318802d313609f4921405383ba036c002809d04de014c1b990271d423a746b890d480a7077418980db00d20154278870f0c0a0bbc18a811d1cfa146c1ff8f9f00a6343417e924900be00fc32d865308a600ac4c789970166235c4698c991f650ffe01a9509117a230489388d913ce454a029c31309e20274362874300a63e6c1ff996f22a64b9446588cf106a49dc478947d0b3e07e47d1880708ce18443b988a887ff37b492485bf0a6a14c432d866b0cca114c4c7899124ee23c4a3e81f91f46119c308889e862b40b40298f5e85df0c5417741dd80aa1c3c7c981dd21620ffc9608e8687ff015406d9023006a05ac04588c311e2047485d86091bca07c4ac4905083bb015406d902302d600d404588c311e256cc85988c111b2047430281dd1f6607c42c2831687b7163428d85231696089c56842938a3605b408e946d0003000408e92ea845b04748e7979a844f618419e83c1076204ca06dc2271056089c02a870f013a1fcc06d8227045a0a4c04e83730e8a0f6c21787b707fd0f6e1ed82930e1e09221edc227045a0a4c04e837300d201543878f3b1daa1fcc7954293813a089c02a870f0fe6089c3b5809d045a0dcc06d8313000a0a4c1ed842f07fe59a4ae49097218a436416e846d09c110be04e822d06e6036c25488cb119e22fc4b389a3212e4254b7b862920990ffe86390d12132459c01b82dd119622fc04881612dee415a1edc76b062649242df94d70cca314429685f507fe0f6c30595c91d3e436480b846d20aa2d84b0b43db98da0f6a1ffc4f1035212a446789670b9e15ac8af43db98a21c748684293844e1dac116806918b23cea116c22700aa1c3c04e87f301b6089c30284dd06261c3c149803d045a0f6c6a88f97249216fc36886530fe2656cae483fe87b7181411380db02de0e9c1ed842f1d8a3574227861a885f05bc01e83130e1e017cb1c8a332b9210bc8268aa5214110be27882dd1aba378c82c43dba1b6357484c422d8526036c113860509ba0c4c002809d045a10bccb78f9722a6233c4b386d108963e6cae484d91f4616141ed444b83525a42217c00501b6089c149822d02de0e9c21784dd0da218cc26c8585089622f493d89a305b663f47388810889713c4893912322ce2f8482943a782de18140d484a932ba0e9c46788f10a8110be84c90c71ab6186a1ffcfa307b73dbc2369484874f13c40d48c13095108b62df94d70b1a137411683998bae457a116c22d0c3d0a4e06d822700d23c1479595f11249089e11382658082064ca9c422781b601a402a80050e1e089c132829321aa3d044118e868527099404e83732ed23352132c09d06e6099486a909d142200dc16e8d45119622fcb7b950f0121099604e8373062613c43a18cb716d233541bf845304ca1a0c84d80370c1d099604e83730732335427883130e8632dc1bf845304ca196c13e8b690c62033c33d86bb0d7a0a4c0e9877327ca065c04e96f70a3a2a640ea953717f211b46d84399928200dc84b437f931e265c4ca88bf12265444a4f808e844f036c03480550e1e089c18a837f1f3e1d0c4118d0d2492017cb1c865b14c23a3a1bfc05500d2036c11383150e1e014c11282ed2e821a9c15792492c65014e1708052862b13fc782422781b601a402a82ef044e0bf47cf909d1aba438a17eccb700a63e1c2928f9c844f015403480db05de13c417e8eb71f3e3aec84e89a3117a089c893912321ba459c5f090cb202e416a17ec3130e8632dc02982fd1306242489c97fb06ae18c47d1827d0ee61aec32d8e8f05ff5f648fc42fd9bda37c427891272246) (ReplayFast.packedGroup 6 0x23c403882ef04fa49443ec86be80d3001487440538ebe59a2007c09d00a6069c034825305d205841758e85001e136c03e99670dae0fec630879d0fb901f626d81610b26023c85788bd2492441485996690e461e72007c053034e01a412982e905d63a140cf90b10c0a1a2c0db86a5215e044c811805f29f200f403e90b504fa003c1fd908e85d71d9cc1094f505d5028e07f819b01450bae3b3819f02c2022404e802302720bac1ff868b0d4a409401e83da87ff425c51f90c487b7067c0b086050d1615cc0db90952192044c1718637253a56fc59e80b318290bae0cf805f09fa17d41758113023a01fc99c9027203e09f4815800f8c6e003a175c19f02c206dc9ef836e80470dcc15a807f0336008c57142e980d2094c0d3805320a253d43b39821209a534417180370ece02241b290550c0a296482b82eb07760dcc09c82e90c6e2e349b38611101a417a1ddd0552006066c1bdc52313d50bae17194f909fa416430886370b2a417a034c1a700a60dec0348f3303f20c4c30284db216101a60d394f5034e1d9c029837b02c201a426d82eb1e56534445e910512ea3cf2034c19f074e1d841bf80690d4a3cea1d3c3a71e721a2c79d43a7805e07e4a0f8605218901a60cf816106fe3cac79d8f3f006e0b8ca6886050ae62994ae689e3118a22f4477806886ff07e4302896a86f7414478e84b720a612ec3b0905886274a140fc42ebb03607e60b08121005e604c6f24069901a203c47f8068834f014c002905d2172067c0d3902f04c61a941bf90de834f00140d38f4303f2435c5068249219a507c01b89d9213d07e600286050d1606dc866811300be4ce20d3c161000a0484017808b118623c46f284bb0c12181487290ed2582435a051c2a715c6008c03f4055897e2694817405386f6015402983150625014e1bd83150146014c1bd989b00aa04ec8588c3f204e425c045826305c622f486891270b0a069c09c8c9305ce2cf20d3c76729f20ad467c807f218a13ac1dd405581460dec175816f0c0a1634051837b313652ec4618a5911e2256c02a902319ee42cc08e859f28fa07e440390bb08ce1d8c41e861111510156051805306f6626ca5d88c311e2230446c8a590b1a148c0b78605074e04740d395470a360b8c2b58aef00aa2cda1d3c767203e40a41718585074e04e48158637171a2e6c308874b20610e9e3b394f9056a409467c8cf531010dee0518005205e05ac91282631186437c4ad837b06ff4c5486b437ba05e1634302851b28fa148c1d38b7480a7028c02983db062a0bac189d4f521610bae11781a729ea408a029c0a302620f6c02982eb20463ccc858826309b6453c1bf42eb86260bac79d858509b61ec2189c76706f6098c18984bb21b659a4869437ba03e0dec1ff43138ece48943b0831287ff409cb34902880a70f6cc4d81310b1a148c029902307fe3c5a029c11d00a50ffec4d94bb118623c446088bb0b1a148c0b786050096048425b807103e212ec13e98eb00a638cc1ff902a80a752ec46188f1118223640b78605034e146caa38fb305c62f1c5dc856b00a50ffe80f902505c64e0cbdd86310b2a40c21edc131000a40bc7a182fd217205ac91282631186437c4ad84bb21ca1ddcb34852321ae181428d8be328fa0e9e30890ec86ff0af40908ac51e5a1334305927f15aa182485d437ba9a244a4b3f436fa3a2023a17ecddb023a3c62051cce7014503fe3b382a7225a5ae48a7805d00b604b42689838814703fc17e845506de423ccb3803d018618140b780a3027242d431b9367101a05fc99490bb149e1d8c34f40a3a9a222f44a4912729f242bc2259487014642ca1b9c767056a4514c3f888d286903fe17e800501fe276485c40ff85fa001484f90b929a222f489380ff21ae2834124926b3056433207fd09f1d7e05bc07f90e5027218dc0bf8af485fb115479982fd06df5bdc85842fd824218140b794bd28ae230c17e90b2862b136c4df4313809622f48939421096e431cb3490c485fb23c42c2945103e10bbe9198049002e4e5c3338121005e01c40f8827d31d61afcbdd82a5a9fe4ccc68342559e8612dc866423fa1ca12ec7a141a782de181408e92250a36236c46188f112b607e40f8947d0b3e0f3c34781a7241506de0cf8a6511de379206bd16324f501a60b79123006e067c8f0867d03ea638c11f40559f66014e059860503e21064b5a400580d2014c04e8055132602240db80d7007e0014387907f2d1a420c25a8e3920f901a6034809d00a601544c98089054901a6029809d00aa264c04481b700d200143878f2520fe0954124867884ab397c72d8642827f52348d5822504a9015609f805481af014c03480051e490156029809d036e035c02a80050e1e089417786d105e246ac4a394132a4a089c19e83c707660bf404e870f000a0154034805301ae06dc17791ab044e0c4c2c682f10a463bfc788826d0a362cda189d1ab044a0bc43688947067a0ecc1e3952528263c8c17ec03f270d0a9602a800505490bbe002805301ae0154152d0111d4e3df214bd5bd008246d402f875481af035c09fc05300d20014af18f2481b7017c6fd40d780a602740db80550e1e1fcc002805301ae036c8228f7d0ae609b40b4808f117a179484240db80a6027467381b681af0014029805520ed02d617a98fb0da2492402f85bf14fa)))) (q (q (ReplayFast.packedGroup 6 0x2c0a182c03d024a5d549fe970a846b07e47a041dd8d2a143463c4023860a077426f8023062e409c30282351e2e04841dd902509d60f5c3d59002877712ec36b902b0ebe258218bc305134e0772182c1dd001e008c26f9029046a3c5c02581212cfe515c466815d117649e480f82831e6908d648395cf147907760ee8023001e40b47af82e10646148c1379027011e1814ca688bd20621d8c308883d07b6409411a813131fe3c5a11ac2e109ea53e42e5902b033a1d341b7855d07f10776011800f205a3d7c81482e103ba0c54137902714b2023a0eecf5f194629ac80140e994b249ea011c0e90c0a0474328823509be008c0ee87ab20b503a601180e921a908d601181dd01d2003c86a8605023a194428d816d000a148c7cf905b2a12230c478979b077643aa011c1dd01d20474291802309be0c1409898b31e76292479d84bb21a61d7c11a430589be03a429181dd023a003cade9629120e573c93f8425193e181428d865116ca11b40c1905e804703a429181dd023a003c137802302622b445f8851b197a3cec46184bb11e2434caec80a721b1008e074826f0a46077408e800f060a181428d865100460c5c0cd8f6f18626534308905e862f0474302851b000a16143d583f90e9e0eec8678fa3054e00d418b8cbc87771614308883d186217bc6b7814b2c9a3462011c00f01d2077413783050c0a0474328851b0a464924a7c87d507761b5c19f85850f560fe439e8d110e9a3abc01143f996ea13cc5bd4305823a3e6401a8cbd118a22f44618911224e23c4aec90d90c2220f418290c507b71b5c4454305907a18443b182e129f213d4869995f09a21d340ce92a1250e0c34403925f0149077607481dd21aa0a4c86e41dd81d2003c1fc8131023a027429183db03ba137c18281d515322f0428d90d120aa057ca2b4305823a0c14868816d0a36060c5dc43058062012c08e82932cfe233445d8071060a0a0c84b43f981d20ffc08e85232b7a241cae783f915a2146c64f43f9823a627c1fc90d10c0a19440c1905687f3047414983f921890ffe074800f07b7047413783db21a23e6c3029547036e00d4a8482e106de15ac82b83179182236418b8fb287b70a4c1318f98863f136c2d9959d1cf503a626d897501d20274098811d062a075454c8ac281d303a418f89072b9e58ca18fc4db12ea03a486e82631f3d03a607484db12ea04741ff84db001e027418f83db259217d43d8857f19462a6415343db863e12d402b8d0d07b6436a1ffd21718a216fc8f38c6d249219b4a7c84db001e027418a8ca303aa2a643d889b10af64c9409c8cb7220e14e45df8bb3076a10c421585a90f910fe604e81a90a5e2c1c60f8ad287b70b8451d431f9f2e098c863424b91e25762011c83d1936008a04fc4d100fb1d8c308883d2542027ccaf40238ec6184441e92a117c6657c3d385f32641003e002800f2172008c1ff807c804701f4011918b001e0f6c18f8f332166092ca2b43db801e008c03e95bd032a573c4838ed080fb01f4007c023262a003c1ed8023000a0274a2a914902622e2c0ea8f4315320fe2007c3db001e112e0028fa0885f266463f43ff934e008a1fcc12115850f6e01183278ece6082191c4db12e90c7e18a802285630c8c36b987d0c5a45920c9c7670b7e314427c935f09fa14d42ee84d105620c9c39b40dd89a25fe2011c0232162008c002831f01ba42e448390b52b7a064cae78e9086e748f4a3e40dd863e18140118f3302420dcc85984ef01b90dce7998ee1000a42e43af84df096e42bc11ac23519f50c7e011807d801e3e4a011c00f004601f4b1f8f9880fb008c007807d2c7e3e7a03ec02304a6003c03e42e98e963664adb8d9a854f50aca43407dac7e01f20e3d01f205601a4818407d800a37c47d0876700fa00f407f8d0d269649242df805f26be0a943369339056260d4092832724561fc466f86ac80fb00147d0860504de2fc40e3807d1a1a3e6c2df81a909de4edc296895512920fe20e3cbf104de00147d094f91f2e071ca338f9a838f0ad467c807f17e2148c137876709fa5f640538fa328fa256446c94f51ebe3e1c45a8f6f3102071c2f0820109950a967c381391f3a01a47d140ff81fe0dca03ecbf10a461d9c03e82a70eca3e747d1891f034f1d2c66c407d9f3a04e46548d731ace1d2c3484023801e001401190d727e63e62011c0232292148c9f9807c8147146c814407d8262001481782fd316501a63a58d3680471814007809d1bda3c14090802300d23e6c27783d7063e3dba034c023000a3e843b38df11caa38dc9cb92330cce5eec29a801f002e59cc26891df05420a9435f40239e0a0484098852317e22b42007c00f216e003c002802309b659cc8744023801e069c011807d04a601a486a83db0d16432a03ec2e90047069c0cf81610276003c0448005013a01f412990e90146008a177c68b03f23d220d3c00f034e0bbc129806921aa438cb1883dba1c63aec3b3934b0b7e13e409c84fd0a5a134422e90dd0a6a1774308873728f20cac4dc954a85df069c174c00f05d10bae78f84bb20d10ba6b128f40834f003c002807d21d2435482d816f29ea53e4865805709d60ad467c87772fb2427401b8d85310101f6007806901a61ddc0078667272e48cc75d90d51e8214b400f80490c0a05bca5e8121005e230446188bb129a) (q (ReplayFast.packedGroup 6 0x9408e8073004a000406395e3026104260b6815f20c9031e0118005205e008c00280c681d3148c11a8bb8818f2c540cd82628003238c0118005205e00140118025023a0004039c523046a2b42000c0010b0a0094011800f067e001404e81130262618411380c700e638f481b8e3f207e3d94302816f329a0b841b79041033a1004957861102b65cbc2f680cb021204cc40c924907e222b43b9867280e700140078023004a000404e833f044e031c07482630b0a148c11a813116ca2d2c1a18347166e2c7420c807500e64b5cb979222818f0804c3d80c70e0d098e2918055846a2bba000c8e3000a008c012800f00aa03a408e8005046a098c000942e84c7001486f42358a36435a074ca0f02da3ea202ac005206e40fc7b2903b05c203a2012c025231600940cc84db004601542bc823480ab015401281992b7a04c4002802305fa084e04e81ef83aa06a4561405591c60096011809d004a015498a81d5000a065c7d080a5870e417202ad6f7004b008c0078005004a119c02a80a505d640fa052c005004601540fc811d004a119c0f74055804a008c007833f03b601540ed81870afe136c14f405599de02741478212804b008c00290e90046001401282a7205e003c0118005023a098c17782e1244a00d445e88c1224e236417f819f00aa267ca1180a50992144c1a592ce85ff001482e42ef8046112a131c00500460bbc13190de85df00140fc811d1eee23247d742a7804a008c0078005054e0bae8048f65033e0584a9a88c311e24b72153c0250046001408e81f903df112c91288c311e207bc0cf905c8353067c0d4906683f305ac0af8f76804b136c011800f000a15fc0c3802503f211b40ed8fb704c6440414fc60b1ccd076e26d881e804b061c2bf98e1013a38fc10984011172009406380cb0b86076c23092af19ae4bbc05d984f0f8e10da0fcc11d03f108d63058e7b10520c7c70241f9830e638404e8acf2e6204cc10988b9080a308a0e6c4b7219d031625d90e680fb5c742df402380460994007807d018a181401181cd03f20a7cc23823501ba0bbc82d42358c0a08d4175429f8b1a611c14f80dd074e0c4a06ec75f01b90a7eca686050b1a0eec1bf8f3f1e8a1d343b18611172107e606281cd02de01f40fc8f4128ae43720fcc0c5039a05bc03e800f05c2023c52c829f20ae18140fc8f3c853f0734062800f02de0b840478a590c0a1634011817f15e6187c3b18af90e9a0bfc86d41cd80fa395400780c500fa3e7c01181cd053e1b5c153875f0cce2de427e42a780fa38da14fc09d0c0a16340ea8d0106ce2c2430f876316161d347ce866709f234d49228b051112156c58641cd9f3e0bfc19f8f9d19ce0af409c8e010c6e644203ec0c5001e0734153829f071e05bc170994d011e1b5c45e8a59224e0e8403e819f0d164a741ed90ce80fb414c82f805700f90e860b783a10d16431a1c7d0cb0d16416a1c2c6d719060e141fd429f8046611c0078023018a0734153809d071e1d7c01e829e871f611c061817f265200f419f8ce70272293c1c790cb005243721c7c16f05c2023c52c90db2132303c1428c0a854f0734062800f071e34341b38f6f1f3e067c15380a71f450f6e003807c853f16340bf8401053e59221c7c023308e073406283679f3600a47cb41cd8046073400742a782c663044ab8a40839b017c4d7833f007a53e489f8c5131ca0fea092c9af18a216fc061817f29264ca418282a70796073493140c58046031409283671f323cec82a81f906fe17d498e40dd8cce13e49cb80dd09f90d9e71182ff8ebe0bfa092c023032e0c540929315013a075454c8ae31caa0584189cc4f1e3904960118315013a065c1b384db024a0eec0cf831302c237346e88ae303aa15e41c787830da90eee78e84bb20b10d9e029842e824b065c191842f1c6d031606290d50046065c18a836721963adc82d9945119e259c314851d21b9031600780c5024a0eec7cc82e120aa164c86243bb824a0314011800f249253e43ea8f991d3e41548699535117a19f443483fb212d04960628023308e05fc0619329013a524c01e82a71c9e434c3af83bb2c9260dc1fe84d72aba3524997812514c245841e543bb813a00f414fc17f01861b5c8fc8a73053d0a9e01e92490b7e1f5433796a90a720f2c2c393ce818b008c26d831506ce03144ba85ff001e415c15382e10b26431a153c6090bfe485c7d840c58646003c0118367013a0c540cb803d03aa0f5c9a682a705b60b8416f8d0d0ebe3e1c1ce82af0cc65b94664983304ae60b432580c4854f008c01e8197001e0d9c1eb809d062a075415384db07761d7c96083db033e05847d1874f190215442a1854f178631ec3cd8c8887b702740ea8f6f20be11b43a78a992a6e31d4640830d0a9e1eeca678c888777008c1b382a70776008c18a836718c50eee0b08d0c854f008c18a819709b6003c1b382a705c225d4011803d013a07541eb8d011ede2fec2a895811f350a9e0118367062a065c26d8975004600f4007809d03aa0f5c1dd875f25820a9c1d08f6e87af14dcc4f9874854f067c5fd8bff0aa21d3c153958121e10eee04e81d500462a645fe8bfb0c2e04442a78c008743027454c8ced20a50d9e0cb84db007a49242df87d50cda0e8426d8e7b0a620d9cb3443a1832e30a463683a111010c5e5858b0106a6) (ReplayFast.packedGroup 6 0x3e8a064cdf11bda01f40648e3685132e54adb8b92835b4a940004127824e39540008eb51f321d9c6f68f9f02a606b4953828f054906b600081531f3a049c7828eb51f321d9c6f88ded1f3e02747cd85f729ea3e1c1528ca902720a2430e928d0922295465c84cf09a253dc1498f5f053e3dbc0d68c85242a5844bb282be853f05d48ca8a27043218ec39a4293819e146c6f9412780023ad47cc87671bda049c6868f9f26965ef4152426384c609dc358428f8c261d9c480848705f206f414942778f0e4e62131c9af0cce1d7c9c191410d6d084e26d879c83f3079468641278ece049a0f7cd4d000107963af9300836f0114529800e835315e4392419f8c26526c521417d825201140c58a53073a287cc8b80f3112a007cc2087bf1abe11e4ba38bea82a71d9c06e84f92f7a1344bff4105a7564b22074c18b2a250326919801700ce003e11282ed25e234c2000c0050002003c8434073a9064112007c0010dae003c06484dd0f6201cc07490828193000400786d700e6420c06484df0f6203a6731875f0cce12ac39995570bc50326000807321061d7c842800f1e4a3df40649077243622f48938e6326a6037418693eb21010326000800f00e606a484140738002390c007c0010dae01cc3ac84dd2d1e41dc9ea8f7d001e420ca6b94f92d1a41f483684eb00ae268c45e9127127e44bc18689a90e6a1f9c32d86692101003e000809d00e6396c26e867b01925a3c3d88759001e41fc764856b1cb6397c2df89af09ea142c2fa85d7220e551c29c9011076a0f0401e8a5680e7003c00086d7210a03a483b8153210601cc3af94f91efa41f42758057020a41b44d188c5117a254c893893f225e0c3439a87370cb620d4253854f0a5e152484089ed2112539c3a7887a820b00040a9908329f241f40398f7d001e41fc08288bd224e32448974153abc6000484280e920ee1d34007907f0dae02747be826d02a641b4af589a3294e491c43488c5117a130418680090436262489382d901424e74844840125422a620a9c001007e089472d8e5f1d9216fc13b8535033d041672f9509070a4042074c00101d2420c8a2932a81d30004b1f8f7d210a53d483682e30ece464c007907f1cb6397c33d813901d21c0441f908131564044158803d0b7e4ea40828b8281931ec436b87592ab60bc41128abf007e52344d981530cea1e843de8757070a067c3228a952bfa0754949880302fa205c06441a98ec2398a0cfcbcd1a610426793811f203903a6841806921110296406874b0dd100a628d9010801f001400090870002003c0148073920e420a014c4bb001e00047648f25004b56f40ca95ce801f001400090870646003c0008e63004a1d7c26d92c90c2e280a012c0012106003c0008e42804715fc26c400f80520c5426d8001013a003c3af8a0d00a653e496092c903aa41dc8429081153241f484486d70f6214bc3a785a30b4a16f4640400f89b625d400783270046000418a90771cbe42148419081070a41b4a688869117a0024893892280470c5426d8327001e25d400090770002027413690452022420454c924e801f3df4000c023000200140078073004a02943b58ebf1d7a1bfa052c005047d01ce00093d5004b003c000802500460014b47807303ca41747d090b921ae067c53288ef148206da039c0010f6e003e0078001105604240398001004a008c26e8005035202740ea80e908960a3c05285a509f62c243b7860921d9029600280a481d300940078023007a301c0744109abe20002039c023004a01cc074c0050352417486690df290e4ba43144073a2be000202ac4dd0f61003e0128023001e015400282ff205e001411a8a5f28ba3d3202ac0010f6e0094011800f000a0bf40988212801f003c01d93d30001003e0118055004a003c0cd931504c501560008025001e066c3db8023000a40bc0118001001e02740ae80732d1e02d2007c023004a001402a95bd026203a40078109205d03a600280230002015401295bd05fa04c404e80e903dd003e007902e80ab0004011802503f203a42918223000a015481740e989ba15e4074829e83f30094011809d03aa00140d4844b15c607e48f740e98ede137441286170b7603a4a5842eb8f7a189432a42e586065b4a153c88709b10a4e1ba837906560a6213bc5bf0fe249220bec277077e5362074c5bb0b722084283852680531d6462c4025804a00040be80e8804b008c000802909ba0094715828f800a112c86b90df18e63d0a13dc4b71e85098e002844b21be3d0cb35902e8053000426e8e2b005106deae490ec805303a401280230002001486b8ebd0052128c06d8bb70ed609ea074c0010046009426e8e2b000a435c86f8293205d01ce002809d023a437c6f3942e804b15fc3ad8000804744ac000400f823a03a2000c00104ca01cc0128023001e001486b860505de0bfc0db826305c243a2131c5730aba28da0f2c1e502c605bc7bb41e5b1263ea2063c16f06dd01ce000817f0186008c007833f013a01cc8fc840109ae592406392af05b20b9400d93fc818f11846d283c5067901ce0009847013a01ccad4800102fe5b340f24073800200940118073308e00148cf85bf0052435a039c001308e00040bf8025004602746588587220e16fc0398029800a437c01490cc80e7001486b40018046001481780050046))) (q (ReplayFast.packedGroup 6 0x1b5c109896a80bb0c8c79d400f8192017c093800100ae184c007805d013e04140aa88c312b60004309810501ba12dc86794832f96414a082cf331e8a0b843a78603101a33ac6cd84310836310c4d68a28813f0004309924b107a0414087804b013e0552087cf3314523ce4170808f0dae222c45e405d801e032402f81270002015c309810f1a220174034c1551186256c3bf82e10976439c693806882ab5f2c0a9410f801e032402f81270002015c3098155021e3b4a0aac0012496184c0258153013f22f4893809f09f5054e017992924364142087c83d0002492c4808f3f1e6637345148f1d05c21d340478573118a230c488895b0dae27b464d8733250e0c3419a866d100e491c1ac835719e61674795846704fa144c28d88ab1e2e448490395a4801f015c00086131202032402f8127021e06b479d90b105c2486c462891102a643643a78a491d3e42c4919866726a6555c00b830d06ae0a0c007909682a7000430981051491043e02f81ad1c45017679f805d1e89017e00080570c264a9c0f281271a22017c05890eb29e243543018b9080bf049c0008057254e03240a981d300be0b6ccb382e1007e08945e68b1124da3a14abf8cab06621eb4087917480bf032402b80010c264a9c0f28127035a054c02f8155033e34440d3817d117a449ca43819d036e04a40e3c18b042106de461895b036e01a40ab9030836f146c6978d2882fb17049b489a3011e05a4be5900302fa27f20d3c4b52169067e86490cf02af180c40687db0511055600081e5193d017e0e9861300be492453e89af2236067c39491252d425dea0a9c0012602015a093c00100ae034e309876709f901a6873902b2906286a02ec6030549015e064806900ba054c0938ab103de034c277800102aa015c29784b71ba20a7c79d8dcd056215b436b81b71e56534445e893f26c21cea0aac4ef00023ce485790c5009600bc170921b0d520c6445e9053061a1b5c8938c210141049e0a9805d0ebe03240008d13229e3534268820709fa1cdc09390dd2166434487082e10e9e20345a08ba90fea20cc3738a6f0862564455594e12e9d049e02e8001229e13443af82070e6e20d439a865b09fa17d46a6806909de055486590d500ae14bc2b6812682ab13bc000805d1a26453c268875f040e1cdc8df88350e6a196c27e85f5099e353403581530cf601a4064815500ae14bc253894312ce17342ea856d0aea06740ab905482ab13bc85790c5097a433c170874f128a203453d86ed16be2d4449586c907ed054e02e875f000203a624397be80bb01a4b19815300d20324a8a888500ba06b40d3405d80024a9464f800100ba12d4c54902b02524cec0be818b149901760008155025200f499d807f1a1e01745f780e9057505d60bc96aa82ab62a4812415380d20004a8a8ed30ece59cc26897bd040e1cd439b862d2a8901a6064800100d21d7ca7882f105fa00043af94f129f2054c17882b1005e4e5c29692330092005c899866705d20bbc08f851b3152542446d90b311820e2c45d807104fa0a0c0708c6a80d300040d6806921ba438c86a856d0bee12ecaa38f41267a40b2034c1ad00d200040aa81a7009612ec01790db21a642d4aed98a90d5222f48159059224e05d42008af72c91069e0008f3b1e660ac479f82e10316069c3b18f4502221f6c4068f3f16862eb417691cb13c62e720d3c00105623cfc799874d03160afc30e8f4502224d020aac1ad00d2128c000933d0b7e0a4c29691e702aa1cf43b19479034e07e485985f7038d07e617081f92052349c87041f9b15240c43ed89b10272407c31b8b9c838f148c00090b32176408c67b87db02e22a7461b817920a1069e3b1852d0a46434486c90270bfa1f6c54e8b7d172641542ae84f30f62595c56e41558b7e479c29684a30526000499e84f9261213f4bec84d1040e3444a3c85f50e6e46fc2f4815b268207e2034c0010ece3ad4bde84fd2fb205540348f4121c64354875933d00be44d4a3c87db0a46494409c8d7f0d2635d20aac001009612ec01790db21a6439c35498a920b240ac061817502aa61540888205155101a63b380012f7a3ad419f82ff034e3cfc7a294f5027201a479541a780021d9c27e85f52ce6134419f82412f7a3ad4628933d00be16fc924913528f2081c291852d23ce19b409c8737038e46fc2f494e10a365f1c0fc81a704c50bfe79d90d30f3e4364a3c813919261f6c8c242fda1ba32bc86a42f1a72e31b49198067002e007c62889af0cce1d7c17892c909a24d4c8ef873314da1962178c75f0c3a5ffc26884f885df408c814921b0ada17dc45e86d70e750ba685890d105c213bc8cc8318857f3ccc14f82e10e9a33ac176813913c63652158cf3d1e7662a478b42a5901a1f6c174429f9e7a17dc79d429380022d248694263a1b640ac54e905883f343848188a9d20bd032600080c903f23e5c275809d32de00047cd852f1caa3434689914f0ebe4a947d184d1040e3e6430187350e6e15b432d8835024f631425340c9824e3e4c7cf8001035a3e64064861304c61d7c33392c909a24eac3998fa310861d3c301880d1b3620cc3da87bd0d6d098e3098f991c6e3e7499e92a70a462fc47d19479276103260d681271f2600047cd80c9052653e413142939f3e32dc7cc85f71c6e32a409c933d1ebe2fc414985f90c3a) (q (ReplayFast.packedGroup 6 0x3e9426e92652be20a7c16e82db067e09f4135835b0da2548c48584d911c2051c15d940504c60fbc39390ab16e22a3c41b85db2149051e26e86d109b215ac93e826b24ca067401f82ab044a523458787ad07e6054405981471c950a7e16d85051f310a4e14984d8852f206c4c94293863a17ac144c5830ffa1362002c297000909ee3bc84fc84e315cca3498c084c713743b7825f8da20bd45e241c78d8a071a128c0f101e60304bf1417782ee549c4ef4247811e447c6b0423f9452023a11cc26d20f508d6841846d21cd084e0bc978b053a100417695df087e237426b92c502b20e7c5454211abfe425a0fcc56d2d5907be300827083cb137425241dd89b616d20e3c741266906dea6588a6835b00047fd41a7806e0b8c31b82390121064e2918bb882fb181496941758cb6429a0abc74306b25524996415588325cec0cd412780ca571ca7589b72cc21444b23411185ce094206ccaf908622ea2064c1832b7902963af930105e1019e3af92330cce5ffcaad806709561ccc8ef86b109fa31b444486b70d7e097c13b40a1807a064a04ecc512f7603743af97ff0c3e134496440858eb202c2040cf45329a3c9202ed2f50992029202bc08916c20d9439c404b82de1ce2001c2e10005003e7998f2b1e8204e479f82bd00ae31243b18f44800b0324ae740038e9e34ba000c003001e0014040804b00ba028406c90b9000240bc042909f05ba268c14184b70976230446190cd21ca22ec4ad876b29ae3cd48af85f50aba15acadf859702d2201c40a905c810b003c0028001205e0364001809d0fe5000604080a100ba000c0078001000a12ecc5490e5010a437a050c003001e000400297911f41020600780051e860204093800f0002001404e933d0252055c0888155213e42e46f390cd09d6268c45e912701420674b21905d30b2437c30981c68223055c093803d000204a499e8003001e001486b8619031a33c43798e0302220f5c5f441578002049c99e800f000a06da0aac001024e564c0be4127801e001402e80811e8616342918003001e001406c8127205e427c85c823505ba2cba093c003001e00149ea8fa081b35a3c0014081801e00140408f42810b184ca6b40818002000c007809d0ac60c1a02ec00f000a06b486b40038002090c0078001000a0214403817d035a000c8748f4321ae020485c921b1186256c06c902f024e437c8cb805d20b9049e90d88bd224e00bc025800f00020014354966d27d6049c82e819d061a360a06cd21b1186256c46088bb05c200bc007800502e208d406c859d097e132418c8349248102060be8003000a003c04281ad1e8600bc02590d7000212ecbde90e521da1ddc243930121be475cc5486a914ee40bc82e87b51a45000e0d6817d010a003c00080051d7e3af487490d702aa4334275808121720b840ab8129007a12d468790e50546456423c905d17d60674001415785c2001400790d7100e40bc03485f5034e13f2040c005001e05548668001010a12d487287772cce091c15a9829010105560d68005001e435c874817d010a201c000933d205e055485c81e505c213f42fa806882ab4cf4817823521d2435c0aa934b2f7a1cf484f8ab721d905569808154810b0014007808502ae05f40ba90cd04f602140ab817d0162003c0028175219a077485c81d3035a069c75f8001025212d488d933b00fe5a84872805b26460d8cbbd41a7800a003c86b82e10e7a40bc11a8d2f21da1dcc0d341dd8eee001400781a7219905d6058873d001e000400281ad21ae077485c82e103ca4cf47a1921b097622f446190e5224e256c3b990ed101a520c934905d02ea487a0f2c0b1001e001485c82e121ae1cf40008523205e08d4c548d2f21be43b43b990e509763d0c47e909f0272353a0eec005001e06b486b87791aca43b20cfc235206d055e04284fc824f449c0078001000a6164b3689f320b902160078001000a049c04286190c2618740be90d70162437c87690cd101a14bcc548b89205e479c29e84b703160c147a14085824e003c00080050c26187430c817d02ae000430c800f000a021486b90e921be43b486684ef101a125c0cf827b000a003c00081b7a19a4dfc0d3c4b521c9067e86b8523205e05c411a98ab29661b7c6c0417d801e112a093c0010c2600140078001024e187430c873d02fa067c7d090b921ae02c486f90ed1e860b8490d84ef101a012c0178319117a4904354830d224e1b0c82e94730a7d067e0078001000a049c30e861902fa1dec279873d267a16fc92484090d563e8403f91070a16136436190b921ae02c4876902f196e12520bec00f000200143bb8155047d049e09380050002003c30e861902af42e486b90e92fbe43b2093c0010c32001400786130c3a17d427c84cf02aa3e8486b90e921be43b47a1856d101a012c01795cd0d5262a40ae905d205e61549c08487040607749f2812682ab4cf49a58fa1205e435c87490df199a427a093c0f30f724ccc4478894821f1efc660400fa256003a082c7590d961ccc8ef96de819300ecade93a904124b6a007c00f0486000204fc51b18120f72034c1710a3658ec9b4405f8f0e5fca02ec1690ae62fccb8b405785be34ca007c00100ae184c00780b109f9003e064805f024e015c000800f0e7a1d8c3af805d00d21d7c3b186131e7e055c7a2405d80ba) (ReplayFast.packedGroup 6 0x5e4415f818500661d6418588d5105a26ccbc884e50d961364aad876d31e25bcc3128104830b00cc3ac86cb13e20a8c019818502da07743ac830b11aa201c9c7838b07ae181c2aa41dda7aa0e12019c033070d0616415839e80671b44272803305ca51bc00d830305ae1dc420e8da280670bdcb148385105612ec17b84df0e1e1b44bc8839f06b60afc3b58709100e098c114883107160f5c151860302be1552002c033030a001413288e3073e00e41eb4005800a0eec17d81c6800b061401984df000a238c1dd9279182205740ee8385073e0f5c1c5811b0ae6203414bc60708da47320eec005070a137c6088743030a077c0198005073e046c0ee822b80020d6a0eec39f0b1a1dcc29181310a362f920cac4bb0695061612182be80670a8c60c83bb011200cc33d8993103612ec0134033832a0014044899303ba0a8c1c281c70e860a0c16f8033000a4b0409081df06560e2c304846d06ba243448788bb11e201c40cc81f7030a0124256822b0a3a0c7a115c19d31922a620cac2a30112264c730881a830b12541c2400584560614ade815d2c520b6c26f80052b0e13dc30882bf00d6009c1cf838b0a360dca002c18500d6009cade815d09be1c3c00286c5032a0a94158839f057e548494c895528fe0f5a0cac06b030a009cade81951ac60eea0cac39f0072060c1eb4185ab7a1c3c00280890b1a06540c28993262a0a94158839f07ae13a472241dd87420a5c1d1401189b616dc21481dc801b00440069770813b0274250c4bb06b5125625b82a486e70dccbfd449182d60dba0f9d475034218040f9447989c6531a230c5fb28ea06846704141802213140a04001800239da22ec0010ed111560008d8888a30004482444f8002240a225c0012b1510fe0008e06885f000471244158002385a204c0011c3510160008e1c836300040d843ff80023f7a1fec0011c290fe60008fc087ef00047dc43db80023eea1ebc0011f850f160008fc6877f00047ee43bb80023f421d3c0011c1d0e8e0008ff0874300047aa439f80023ef21c7c0011fe90e2e0008fec870f00047f5438580023c3a1bfc0011fb50dd60008fcc86cf00047fb436580023fe21b1c0011ff90d6e0008fe6869700047e7434980023f5a1a1c0011f910cf60008fd4866b000470443318002387a195c0011c250c9e0008e1086470004705431d872e4c0c25040cd8f0e276c1d180cc86372ca41a68b4286330c645b98b870abe2b4a18cc31916fa154c56843198a8e151456e4313aa8251d201cc605023a00e4183c51b1b250c1641b84ed0c0262520bed4bd118623c40be42ff803e005c07742f180424fc2177c0830122139c29785f70ada22f446189492ce2256c48d85cd0d8e1b249ca947b0b3611444fd94e885d314f4c4f85372cca0ed43c387e92ae50b9e3ff8d9085ab00048518fe0848f0b8412341ef82ca009c39e81ef09f90afe0008fca856300047f242a580023f82129c0011fd107be3a480010c2e3fb20b2c02702ca071e0008fd882cb136c02c926524fa4c5495284f709f2067418686170e7a42ec0b283c92e1e3a2474689b5314e008c4b486c310710596952825302160a4400c802d007600fc0b2902320ee3e4c26d84f7262a185c85d84f924fa0c34058816b03de02444628995038e42ca0f7c2e3212622e427681ef2095059626d84f70c2e57c4a3c8253021600ec148870f262a472485d92a5216a1f6c85990231f2641dc41b816b11da317a013c0272162000479d944d1fc504fe4b1898f314e4b840e340279e76009c3a1813f02ca0a8cbd1927d24ca1f2c1768de90faa3b1c59f8ed682cb0594af182a324fa0cbc84b805924fa3e94932830d0e863e647518e9f22de268c13e88c500fe262448891250f4e44e41ac907f0c6211b40a390d882cb434c00087430d8a1c3c158830d054a05940028e4c82cb1b143a18165054b49f415242b18e861b1484b8637050a0c6c37542a580023f4ca538f5682cb00ec02c833f2279009e79d8027027e0a9486a82a3004e1c3c9ea86d131f60bd416a865f24ca49f426e826309b21c9c158948d02ca37a420887d115423b8a158cf9909ba136493282b127f654642888a3516721c2c08795b7166e15145a142b1a4fa0c341589071248e422a158d27d061a499415882bf05ce2b9c0a6819a85cf491cc0e42bf8ad606748198f63134a2b9c0a690608563016419f803d227d0a96af890d4804f1cf427e80270e7a4c6a013c5f50e920cfc38782a3054a3e9c0138edb1dbe43f493297a31a2606741488bd7211a40d450b811d06dd0a9639e95ee854700047f1429f858a00aa0a8c11d2bb1051e3b987e30d8104fe0a38f3b069a0b6c09f815105b614147cc82db069a04fc16e90970e1e197c2338165979a2c44aff803f00b2089401591ab291a1b443e5926509ba098c26c87ad08be3b8c287858b0bb61f44547413f80020b6c19f870f2c523d5c17082dd1fe63f4caff80b51a3a5a348d587f3007e2aec7e28fef1fe23efc09f81650cba30320a3c00105b60cfc3878f3b028e58a47ab82e105ba3fcc7e980b52d1a4bec7f7414785b6051c0a8d62924ca49f45eb87cb02a20b8476f8de882a30b6cb148bd70f9649f49328df71bd1051e14f82dd00b20b6c93284dd028e425c01f807702061b44112948d082a13640158151145d051e93e830d00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x230c4a488f12e5a3d1441486172afa16ec1d684d70bfe18a497f8bfd1e72075c28884b2827f136c00e96731e85044600e8f4305c20b8c09f400f9e763c140408f3d0bf605d478e8161034215d4042801d1e860e1495c926f106a3cac01b8091118a22f44c491231292050c2e983f309ce044479c8c95001d05d67a0808501023cf400e8f43070a1b5c19b92b91a2a238c9378315080220d47998f051e563cec95b82d90ada06740da821b00423c942fd89a310d222f479f8949246617442978f38827f36f47994085803a3d0c3b18f45010a1d640408f3d070a37446e6813f1e7620340ba8f25067642b419c81d11e2e08fc4c3895b252205c40b38f0509863c7211fc01d1e861d9c3ac875f070a49bc00741d1890a062c9038397043203cc17f9183015a5644bba4175803a3d0c3b38f330ebe3cfc3b18f45010a1d6439e80811e7a6534782928304ca3cac4f18f1705be05b4378413f803a3d0c26d875f070a2bc47694081803a3d0c1c280811e8a1d8cb9e4081870a00747a186fb070a4c5479d80811e823ccc09f8f25329a3c141328309007104fe1c2801d2efe3d0a040c385003a3d0c26e86cb0c6637446e686cb0eb20cdc9ee82f50e6a26cc46a881105d5007604084dd070a57c427c876f003a0c0479e401d9e8a0e1427b85f509f20074013813f1e661c3c2e0856d106e1ffc0ba94eb323a56b418686ae82eb3cfc387838504f23ce2040c01d004e04fc79983851e82020479e81d11e0a020c17082712936091c7928175117a4da478b93db047d05d600e80270d8a04fc7998385129659c479c94eb323a0c340ba424785c2020c2fd824684e304fc79982e1010600740138f3d0ada13b436283850bea0bec792927b117a2524b3896631e7107460408f4109be13dc17d88e303a102061c280811e0a137c184958703a213da040c01d004e3d0409f8f330e861b141c280830102446c27e949b13ae3c74514857304e23c94b7495c7249a0c3479c883509d209cc38f4271803a009c2b9813f1e663d041708083070a6534a9a8f45118a22f43b989892246428c79f91391e72278c4db819d2e6e320a040c01d004e04fc79986130c220202123d27b13de311a00ec01d142a3c1200ed2a5003a3d04362813f1e663c941388f1d2a6a22f4123943b1e79091e792801d1e8204fc79982711e3a54d446088d902c2091c40384db287e39ec289819718063c5a00ec13f1e6609ec3db8f3d0eb615ec2be813f1e661c3c6e88dcd003a0bd413189c91e7e2e647a295fd106e3cac15e8285192d09ee6e88dcd05c20b747a08dd51e5509c679283850afe04fc799875b1e820b84b7b8f17197a2314461891111e209c418680af033a072c79e816b2ca909c6b6381db1e8904fe173827b070a04fc9a88270827f0e146cb813e84e33ce42748497070a1c3c09f82e7063e3c740438f4522b63d043628f2504e24c54013431fae76117c66142e7870a04fc30998bb03a104fe1c29147027e1a3418f8f411e8a1d0479e8f45106e0e140328f390042005c09f870f148e14bc25a82e70eee3cfa18fc02127c20e12182c5fd25950bee3628f3d09da1c3c1c285f50c3a18648e48f45004e20dc3a0856d2596005c0108065148e3ce424b852f15220bea09fcf3d070a137c26e84db1e0a3d0401380830ada0c7c1828f3904e60d2c30e813f1e890d2e26e8f411e7a136c013856d09be3c1404184ed063e0c1479c90a312aa09cc4b1834b1e8a07e4a3d84872f890d2ebde831f870a35f418f84db004e3cf479285fb09be3c140b7856d010613747a084cf09da0e1438782732146258c4aa97b52cfa3d144038779091222a441a93c32ece174c78e819d26190c7e26d802709be3c14792816f1e7a15b404184dd1e82133c0e883051e7209cc851896312aa5484b4894511e2d0c169a8838483a317d479283851e3a0c1478281d1004e136c30586171e7a3d1427688372ece25b447a972d1e6635f425a969f1e7d07461828f051e4a0e1418f86111e8a0744799834b329a02c427995f10603652c76941d18c223d1478e81610bea0e141b9895503a213a479c9949136d07461c28f1d0ae6021c0e88f410d8a428c9ad97891e7107461c281d1039e0c943b8830083a30744b8843019ba237341e5838506420c021b9cf1d0ae65ed4b8b8f41100e13742c4431f9e3a0c147828f25063e3cf2182cf1d1e4a0c1401384df231a00e678e8f251e2e4a0c01c8f2a860b182c30b918b1e7a3d141828f1686973c742fa8f250696009c30586171e7a3d14276972d106e211a1a5cf1d1e4a05842fa8573063e3cf43088f450e9211b4ca68f410da2137426c85d706961544bcd91cd11de201c45f8abf0c363caa1a5cd41187a10942149712863f05842fa84ed0342299447789632e5215049c4864e861713743198d2484f309e432e8ba48613137c0e5973b0eda0b3c0574303866e48bc057802100c2558ca9781d6830b21240e8818485f74fbc2e642f7a4f6458cb3e42e5870e112cb2d835a8453118c2e34105820a1b3c3cb87950f161394185881d0e160c2440896e2820b1c4c08241dda996213c0c2c463015d041636884e5020a1e1c3cc86330612139418595e927a6006c0c297910616139497c8709104e187a0c2c76b0caa278416b410589ca136401984e52bd24f4c0c180170b1602ac2ed84f68067) (q (ReplayFast.packedGroup 6 0x1404ae0406d89320b843a1921b118a244412f86c513121bac4ca802f248222f4041835700da09e40ab897b130222c405e892884f312644e289c7116223e405ec0bd115d09c64bc89c102ad08fe0dc83a1010606f400e921b117a0e1c119856f21460b843a188c51222097c36289890dd626540179241101e08fc221844712fe11dc38d425f861e0a041ab423f837a0e1c3a1801d03720e8401782e10d8a490411982710016486c46288bd2246004c4c486eb118222ec4ca89111162097c49c893512fa27040ab8347047e001c05e807107b223e211fc387037a06e41d0801d005e486c45e8499010615bc85188c1118e0054024823e8427000c198840904260f1212fc387037a1b143a181b90742007490d88bd010615bc85182e1118222ec0179241101a231c23883d90516097a138c00b070e06f4362874303720e8400e921b117a020c2b790a305c223144c486eb118222ec4ca8911005e490440688c7138a25ec49b815708e20d1c1ec825f80e20124003823e848f0a74ada83f6847f15bc28a85030a5a12b41524233870e06e41d0801d037a0b8436287432436231445e912300262624375802f2482202c40788b712e212ec31f422b868e06aa10dc33d00060d0a0d5c46b11ee069608b889882af1d0c362815706b20d5c27497a880270e841be8381064610fc17684011665002e0de838700161d0c0dc83a105c21b1400e921b118a26243758631010622f4a2484990936004c27689952f6623fc488802f2482202c4078327116e62a448a839f2b6a0eec07d8283093a08ea005c387037a06e41d0801d038e13b42b685f70436231445e88c312a625244ad800b034a0e2c4068741106e1c5a0d2c5c12f7a0afcc54816f02fa5c0c1cf96f51531002e04186c5043622f4a2484990016126c461895b118222ec4628989064e0ff401783bb05c65fec1c597bd057e05bc090817d2e060bdc03881ab034a1464405827f26ed086e01786c5082a0cac2c684ed0dba52f415f821b04560eec171809102d25abc1eb422b8316121c17c839d30f25c5411987fa843717dc041858d0a460e7c0b8851b023e52cc5098a7504122812103c1c705ba0eea0f9c5f529ad06f60de8252838712dc00e41bdabe208aa0dcc387034300cc0028252832312ec00e417783161874579400db29a17ec0d095351856299494e836f117a258c891800d2dfa59342a385d0828706d4682413da15a0cec19c813e81c32bcc5b384291729035e26e825e816b13b40fc409f82de035c2cd4081866e48bc36b82f32915003eb4784bb010202d41524003800613749444003801e03840e3800f027a038404f919702ee0e84001814303220b841cf8d111a4e0e2a0c8c09f0c26122c0dc400381c2027c0bb83a10006094a0bbc4df02ed000e09e809f232e03841cf851b0006034e053838a813f03841eb813d01c2027cac983a10286034c90d88c312b6520c1c58191014e0d6a0c8c06b0001034e0708385013e04a4309928922365a84103977a813f0384129813d01c2027c06995870742112490d40d381c20e7a04fc0e1073e04f4070809f0a360d6c689838b2b0e000c1d0409f81c204f40b385730a36027c2ce895f118e090c1d082e126d1027e09e880d01c219ec0b38573010e003c1c2838b2bc64a9c1d08387034e0b841dd936911fa0b5445e400f8c2613dc04f833f04825b2c309813d01c2133c92e800f04a60644069880d0716121c3bc9507037a31720c8d6cb013e003c309925d0385034e070813d2d961b8c04f84df0742003c129820709a20cfc2c6839f0a464d2428d817108a204e422582e31aee33742188c32813f03840c883a1005e04f40418613090e06e4b65825307ae15cc0b4809f054a07cc1dd82e3012222f485180d3070d07ce070809f054a04f4309848703720f5c2b996cb04a606441d08083067e09041478387214612e44aa948308b9027e0708191074204f4309848703720f5c0b496cb04a6105419f82412cce0d6c0f98387034e0eec11296991b8a0e7c04f880d07161de444d81bd053107ce24387672f7d027e2b9809e827b4c5409e41c1896a0a920bac02f001d050e0708252827b0a8c070c1cf0c26571c070977f03822acc26785cb0bda4dec0c240e18382185407083bd03a6571c27d8bd521fd03860e086152b8e073cb7480e12d4a118c2c085f081c318540e081cf2f025e3c24096e9296a005c00f8809240e0fc409e94b50042007c00b88170382073cbc787f92b8e03849fd853b0f324c243b98c4b2eba5742070c1c10c2a5e040a195c7039e2f5424085812a0e52d40108017003e5ba40e781c12f1e2024903881707c603820a1c1c10c2a04f6a4d85ec82231ed4419410980d60484084408580ca26dcad68fa5021a04f201cc1a1062500761c2801d1e860b4c007c0811e7a00747a181751e3a003c1328f17010a3c940af80392a52485c7998f45023a11b40f94039801e09940ba808500723cea042c00f04ca3c5c0ba8f1d1e820214a78960d0322063c79d8f450a463ccc0b3874f0a3630d2007cf41010a020479e801d1e860e146e88dcd1e0a04440078f2529e20cec85683391e7604fcc558f16827f12140c5920703a2187410c400f9e823c1408880811e7a05d478e8085003a3d0c1c28dd11b9a077c0d08161249e003c78b84db032e04fc7999535117a) (ReplayFast.packedGroup 6 0xf5cbb8817f143102e6302816f26ce054440383870ec601a4158883d0c2222a46748425188101a61c3832707fa05bc0ef858d000a15b400682ef07ae0494152404f8776186c4628989006e094c19383fd0c6204e413b815101a60e1c35882b105de0a9200ac1c7002a094c170927b118a26241958415000a56d41fd863102a20e1a00ac1c7003a001c25b86d709760134152835b01f6019a004c3ff05ba0d22002c005022e0a8a002c009003a013c00284f909ba13f430880bf04a5002600a84a0800b0e7c002804f00121d9c0e38069009e001400487590ec602e426f804d074102e60348005003a05b408d804f00121d643b187b10ad60e2c05e829680d3013c002801d002a000c0ca4005809e000c15f839f000a1dc43ac876f00d2005402780330742542446188f1022a12d40074005873e05f40ad8763009e18443bc80150006170408b851b0a46002c12983870c0a04740028c3117c60e840cd8227053a02e20adc0b1017f0e7c28d817d002a013c2e0800b07160d6c302811d28fa1f6c4ac84b5129a0a943448568817b056c129406982ba05bc0af4015809e034c00a81a100d2113c034968f038d01a60278003057e06941d081a1073e05f405e4015809e034c00a839f034a0e8401a81a10c0e2034ca681c70eee0ad4bec807f19f2047405f806907ae0b6cc40820106f1005600a804e834b00cc08c82528343013c0018131073e013c2e081170a4605ec005404f822e013c151417d82ba05c40afd5bd0741013e08b804f073e05f41c382b10bee15b40d0815e832314b429785bf054905f6158839f02fa06441d08243073e045c291804f057e04740b693b712aa448ca3a83d703220e84064c0c9030604c45dc4191b1560b841718455038d05f615885f70ada0e7c08b804f04a600cc0afd53d0741056e406838a82a30b8489c403982be00e208bc117028b4a9415f4117822e4c541cf8253056200cc1d0816b0072274c1eb4117873e4c54158811706b6047450681c702320e840b580352bb600e446183d711e2076caec838a823300144838386822f045c1d0800103be00940e04117873e4c540b58117070e333c1dd8001007e19ec25a8c070549045e1cf9315056205ac01c831507ad04561df815106c503f6a1d93b281f7199c3ae40bf8c0a0c1a05ec22d2a1102e61ad82bf038e0eec1c3820702de0a1430d88c51222355c1c5889104c6094a036c1c106b5013e151851b073d01361c5994d04a5004e013838e80170afc00182b080134c54151800787fa00240c8800b00260ac4003806d306a0e2a009c007001606f400e81b9074200bc1c3880d00260cf41b3837f05521ddc17c96cf06ea52ec0b78607118a57344c4856b0ae60134bf34013870e06f400e81b9074200bc406800700260b6c00a94bb02de181c46295cd131215ac2b997e7038e0136318802f2976230c478835b07760aa41eb96d527c610040ad8d8f073d004e1c381bd0e822034362801d037209d41d04009870e06f40dc83a112ca0c9c00e81b90742002c003804d037a0e1c13383a10d8a0b8c017804d297623144c48013118222ec47f800907560ea413f821d009e11bc038823b1272046cacb4009874201340b78009088a05f2036c06d21761ddc1b1406d8ef21dcc1df4013901e18e43774009805e52ec46188f1118222ec46288ff02de0b8c009800900e20a1c2378939126e23e430281f101fa01b440585712b9901b604194bb117a55640b782e300da24ccae0406d85c6020c262856f115e087c1188973101e4d9a026c01506ca0dd4bde837e802b000c15f40098012005414383cf04750056c87846e80270f6408b9178800f002c1c381bd0d8a06e41d0801d005e486c170874324822314460880f101620344c4891111fe22ec46c86eb04be001c91a80fb050618d41ab831107fa004c11d800900e2048490d88c512221d0c07d8283118222ec017807107b20b841ab83110d8a23fc91a825f248220342388939023223e2009c02f079e004c0b781a5124206ac48a89730722145c05c92d080270f3c2388939126a24641c88013080a000c19a401391f2306c08a4007837a0e1c3a181b907420b84362801d243623144c486eb0c6222f48918995122200bc920880d067e002c00980bd000e126c31186210776089400a82ed2b6a0134186829d05a20fcc036857302d24d5c1ed800307f101b61099044809b1d0c3628eb906b209c438d893529c500561d0801d2436231417087431222097c36289890dd618c44608995005e4904406880b010616340ef816f00da0c3475c83590e3611a441d89c711f2013400a80fd02f902f61d0858d0f9a1f3c20283a70e36000c186833502de01b614e82ed2b6a623a003c3870372002c1d0801d037a0b8436287432436231445e9123002624444c486eb0c6200bc920880f010608cc24c8007260e0d741ac828b061a0c44133821b00da02f44578c1b12e218fa05ec01d03720e840de83870e8600bc17086c52482486c46289890dd6244412f8007260e203c11089770c7d01b605f80b9048d001e0dc83a1037a007490d88bd070e1b14119856f00160b843a188c52246004c488825f118222ec0179241047e05bc234846b00da0d1c11588b1034a23e447580bd000e055c4968473028a06c20abc16f02f902f62b78499005e020c03888af03da))) (q (ReplayFast.packedGroup 6 0x41f405e908881fb0004a26801d01ba00bc07e40d380024d4406990ca822f18640c6951e822b448c0a0970081fb058407e406995e601a456040ffa1b6438c873947b21a50376000832100024d9400094eb01ba000207dcdc1000103a637d800081bb513472a40d381a6000206dc4d1000200341909147015e0084030972105b1034ea2681c2817f0ed4a1e40bd80021b1403288370e820c1205dd91d000102e6ad68000814b2b0456a81eb159d0286000944d003a12e4862409f9bfe431204ecddf15c901f6000944d003a12e4867406983da2bb2006c00126a20032033c5f70ada019a006c0011a2a00343bc806d00d20c94a26801d096e54546638e9705424b9c1c9400d8002003403a8777289a0f4203ad351000101b60008061038a02aa006c00126de00040da800d3042187c27e406980020ca40e480ae80cf00bc695405d8002137cca5405b85f2120c1ca94712dce624421e4053800200fc340404d8006003c0cd4029809a578c014404d800200a402680ab002e5782026c02909be13dc026800f0002000c00e8121023e021425b9012809b000c0988523009a2b4400185df0262150c569404f95b62b3c1a98ac4809b4b6c014c003001e066c1118029145500ce18480008053003c000803300064114014801d289a49940ce907f202241dc2b9826d133d00a600180330df2000c019907f000600cc0148003131a02240cd806b0262064a019c089000600cc007819b009e013400e404f80060224007819b006605bc1bd800124ca0674a26816f0c0a1a0401f90032046407c2b982dd2b8215741b7404d82de000c0358121284900ce0078089000626340cd9027023a00cc000944d284900ce8588001204e0474001808903362634019806b0d02009c0e78ac1007e01d486b987b212e2b944028aed050a1d7c3b182348067409c08e80030112066c4c69424804b08e44cf901a802b04841254013805241fa007c9d700010036c5d80008017374c00040078af2182c92d84db105202ec2988292800b1d9c27d4001801a001c26e914f001a001c3b580330742137420a832b004a0004158800b2cd213ec15185f50da211ec3c184d9040e0c2c2b580148003001c0028025001e0004094807f2d42350a000c007001a003c0c885c1004a0e1c035876b0002128c026801303de4b041748b84809b001c00682bf004a00cc1d0876b09ba05bc026820705ee201c3688c86809b001c0f2800c804b001c002800d06561054007803d2286451415a805b286a0ec43064015900e027a007c01d096e0002006c35b096a000600080072be20d6a000c00d070e001c26e80010d96008c3ac867b242e53c4b348b8f0716075454c968f0fb632243a881c6800300341c382a3054a0004003875909ba001499e968f0b7e492427a82bf0cda17d4007839900f9003e0038033074205bc0e387590d9619ec26e80050776081c01b89a3050a2314461891112b6355c1c5927f13ba57342cc88070a261c0c32a87870f8a581429c400d854a1c3c33d80070dba00140de800f007a301a004c2e106d9001e0048007001a071c506835a8013001c002800923160e82004c00d06b61054129832b000e00140048015003a498446288c3131223c40128619031a12dc15280a5070e358489c88070c625e84bf294090a3e4c92012c01d000a0afc09084b7054a4b0498a838b056206045419798802b1054195800519e2190c15f83bb29a2230c4788015070e0c54029921707ae0ac4b96838a802b0eeca6888bd057e001419586c52dee134c1eb943b0561002619f800505b60b840049525085e190c0d64007800e0a8a006c00d000e0514151400d8cf6001c00284b500020a8c12982a509b60034b398248801b19ec0ef8001096a0a9400a83d7004a0e840e3800d2a690056002831501b500360e38001096a0a942df852d03be00941d08005118a00341588181002a0f5a006c9111312071c17084db000a15e400686991aae0e2c0cb9498802b230c47888bd129217fcb96974d0716485c1c3400da2721ec41c34007801a000400395e307410036129835b000e04641d04007801a0134003876701d20052026c00d002a00149bf933d00d900560068253002a08bc0268455000d013600689d900090056006858d057e0cac00a801d000e12dc04e82a4802b0eec01b816f05c6024446288ff131222f4195800d0106001400a82a5092e013407f83872ee25fec06982b0809b00341dd803705c605bc04888c5131223fc00a82a51186256c19383fd06b6112c17281a700ba0bbc1c592a705610056002803d07760cac3a992490b7e4d7c22582e504fa08f40508c64801b003415f800d04a6013400a8007003a001425b82a5014a128200ac04f000a00f400a82bf0252002c20a832b07fa0c9c0e383bb054a062c034816907ae030c8ac8067265209a49c34069892e00dc041861b188e0bba033c005031604a401e80c32c8661248ac9329036611d49c3404f800a4cf415f404d801a0afc0018005008a094c00a818b2b6a0e74673974105da30a48ce83d702d2305c60e85530a8a152c5da8a4b025205d200ac2e1038d00360e3800d003a001c25b86d709760a941ad80dd00cd003600a816f01060014129804d0776081cca680370c36231445e88c31312256c02780b908961dcc06982b10ada59f400680690dc2) (q (ReplayFast.packedGroup 6 0x64c2fb8053028a12dc48d801d033a06b2029c1930192069402981a1032a042c000817f02d2020c05a91230b1a08b40da81e5033a00740a08055034e5dc409e8180821703240d281930ada02d4891818d02e2042c0bf93d9033a06b4616801c8217014c0d081bb04a208aa064c053034202d48919593038e06340bf93a7033a06b40da826880a7064c2c681df00a60694085801d024212dc0a281b5033a087c020818d0426148c518816d0191087e0c9810b003a12dc0a28065040e07140da8053034a077c88e821f2ec60a7a10fc10b003a12dc0a28053034a06d4a9c815d033a04840ef858d031a084c2918a31019303240bf410b80a606940ca822d0076042a0e0c1a721460602029c05305160072029c0b5129206b40ce9691028a07940e0818d00a6069c10f98aa851712dc0ab8145050306740da427f896e0512093d5f1024d09460328268816b08b40ca8955016a069414081931ad6063414581a104fe17dc000817f2972144c128801d0b1a12dc0a282532be2049c8af4251831601649be8129007a081c04f82508517255405a81a50502064c6b5818d04fe22f4a5e801d2be207940ad8287896a0512140c0b5034a22f42c68195045a0a0213fc0b5034a22f42c68195045a09fc0c9828180060a04014427f816a06944aa88bd032a08b46b5818d04fe0a060d094bd03df07bc00e427f9ad606340d38195045a00040c5817f29060884245861d04f502d64aa80b5032609940c6952102ce05b40bf81c7034102d626f858d231a00a202ac055020a069202ac949224606d40ce95f102b601942e084dd032a08b40ab81a10ff208ac110809b02fe1f6c9d38169031a02d40c0824100aa56143ac8b8f0256144410281ff150211f44318c5e838315b426e912b250a0704276818084f75f2410a821901f604ac90380db00c602b213cc4dd114109de30294bd018e23040ce88bb1bba02aa0f1c1df04f2078c5b3827715a909e65818ac304ef08c41f4815e804b54c4c7a4005800a0092000c4070001050e0a1800083a307440004085810a00020eec1dd000109d61818000830b06140004271b296000209ec13d000109ae178800084d3001422d4165800a059212fcc530001095618e8000824f049c000415582aa00020a9c00502a5094e8d98000849733940004249800a5012123cc57000109068568000847f2914000423d936a000211dd26f00010206040800084731acc0004235800a127a119c00519dd08c665f8000845b0014740422baa360002114d2fd0001089ebc780008443001485d421f800a659a10ec0050899086e0028d108427001467b410382060002103cfa5000108062d78000839f073c00041f9adf200020f8d8090001042e085800083df0a4400041edaf2a00020f2c5910001075e917800083ab4f0400041cda64e00020e5d17d000107269ed8000838f130c00041c5a9d600020e1c9cd000106be0d780008383598c00041bfabf600020ded2cb000106eea8c800083730cec00041b5936e00020d9d30f000106c69108000835b499400041ab800a1dea031c063000101860308000834f001485b41a5800a3e4a0d0c00520ed06560028e84832700148594191800a42c20c6c0052045060600290b882ff0014828417d865e0002054c0a9000105d619b800082bf0014249415b800a42d20a8c3330001051600290ae827f001415d4125800a0b0208fc0050571016602c80008237001415e40af815e0002055c0ab000102b605680008233072c0004117836a000207fc1bb000103f60e2800081f706fc000406580ca0002074cacf00de2c6a06ec8970b56091206dd3030001034e16e8b1281430fc43d3409f8002018c13580ac813700042328229015d01f656e8ad70cfe2b6203ac3c90786075a00ac015118501ce979800080b7001421c96c30875011e002907704da3df2002d68f0009003600095ad323a53ac4db85110e5900160008005001a0cfc120832501f601cc9e083ed091a5f5c000400d8002034c00280e90006026c02390df20524d443628003001a415c863849709d2016c95290d080b7000406e8083289a00742b9946b07b9011e0008005067e090419280fb00e64f0424680470eee01d2023c005254a000404d8005067e090419280fb00e64f042468047042e0674bde800101ba003407c93510002034c074800d289a007402d895500fa1b1404f84ed129207e49ad905e80fb0004a26825480b7034c002800301fe0284a3d807c808f0004002804703fe4dba023c001000a000c07480dd01360cfc120832501f601cc9e08089289a007402d80471f22545204dc001067e0014120832501f601cc9e08117027d01ce000944d00e6007203ac2b3245101ce25b8cc6800b00143bc857701b613e2002c00101a6513400e800500ea026c03981cc81370004a26809a80e7000406e944d003a020c00680fd297a411483e80730ae61bec4aa90a3210d03f6000944d003a0034461895b00e66304627407381ba003403940058002136c006944d003a001482f904502424c5482b84b720a60cb44db905d0ffe57147674005800262f426d80d3000a4c5400080dd289a007401790e1302e4202002c0fd023217d42ff8005210d0466000944d003a037401784b70232058409098148233000483e832d210d03f60008575289a007436284b701fa) (ReplayFast.packedGroup 6 0x5ae26d809900aa032c5738161166203442c683d3071a24744748173027605ac21e882f03b61fa45a18565167616b454341dba54a00140378b1307de2d0c2a9856516722cec30580bf045105ae952815f07d62d0c2b285530abe2cec59c8b370c16575411441618242001202ac055158d032e95280050376001400592a5024209b202ac27509b602640058055069e0d341a08adb159e2b2414d817515b60014005828302c6136c9528f7d00a6098407e83eb07be2b8456e8acb2c02076448a88530c1224ac56f8ad5273616ac208855b17a101560be84db0132001400592a5158a01541708f7d0196185c960821d0149032e7be800b02162b3c2368fa280ab2b14560827509b602647cf92a504ea4214005804d02d60b740b08055200e413c1ce95550a3a030202ac4db009a4a9413a857f03b622e420096f7258e042c0658e3b1b650016952800500a909fe01f8a08816b02b411e82c90f39001630b860b00b202d411e82330156081cc4581d7000a136c07e81a704ea13e403f81ab0d6a09fc16485a30d2909fe02c82070c1602ac05a988b000a075c11e80bf0c2e08cc00e803f04ea136c27c81ab00fe1ad41e4816d01fa069c34a85a30b6247641678432816b136c0d3802305920b3c05a411d82162a6a05ad0050afe016410380ab0c2e02d42d881590032007465a807a800b001430b81a70c16136c2fa827504fe008c16482cf08f240142fa80590156067411090eb20623e8c08e82e1092109fe8708059015608f41e4810d017205b4867903120be139c67140058c2e422402c82070156185c0eb81a704fe0a3436184d705920b3c1668005200a02d42d88159003201ec00e81952dad02d60c3805a800b136c27c873d00b202ac0ce860b009a17d4822823d0792204c0f7803b210215d405a8004851b136c27c80590156081c30b80fd0c16168c011823d311608cc03f86b50d2900160028f8284ff136c13a861700b2075c0d584f882030404ca7427598b21dac13f82752a290a2e01e807684ff4a940b289d30f6e016462c876b034e09fc0554289801a343213fd88b017e007403f803f2ee509d605c8baf036909a65708add10a62b7a129c2750f6106a60d4809a82bf08c40af410b8462042a116c03d025201da0e9c11f07da4c420c4c1c709be062402c81a7007602ac88e80ff058a0b240158a2f09b105b602681ee82a300f4094801c81f7144411440f582a203ec057404d83a6013426d84fb03a60134a7883bd0c1603d402c98e1047903d60e9804d29e2185c1dc860b0f2e212c1d783bd329e0ee40af87890fd208b40e98e5b1d8204842368bdf17b6216c5ee404d809a367c0e980f516f608b427c84dd096e3adc74b874304a63af2026c0f502da367c1d780590f4a02ac01d803d009a31b45b982692dae1544568426980b202ac0b681d303fe13f207ac27f01ea016401e87a481eb09fc6cf83af077a0e0c1c48269329e03d400b80410156067474f8ded02ae396a134c27f031605b66cf81d3070605b4134991701e6005c6d580aa84d3367c1d783bd070609fc577826900d60a1c717427f9d3e146c717426980b21e940b6822b007603aa0b6c3af077a0e241c18d9f04d204cc13f8e2f050e004c0b68e9e850f2d540688ad084ff0ebc1de83890706367c13481332b3638ba138c4dd0dee1362134c0f301ee653c01e417d80c605f405642558462123c0ea411f813e047a128c03f025e068210fc28301d22cb442c885f16562ca43d08110825b04b40d0c1a100ed08761f3811e83cb0fc4ca741c1838a1ca405d41bd8fa21f4c1af8efa837704847be41ad87d2653a0c9c03f032601ea0d3c0590159069626e8225291a1b44015880309b104d603d8c8b003904c617682250d4d01ae0358134824b01ac098411f80d6049208dc06b023d01e6035811a803b01e400e407b80f6007203bc077003901fe03f801c825f04bc00e412d825a00720d0c2ab0039065615b801c83270abc00e41298252007201dc03b003900f601e801c807f00fc00e405980b200720c8c38304a9034e069800a81bb1efc06e40c3930a002a060c0c3018103f607e87fe81431f44050418d996e002a0c0c87f06d5043e2d3810e82ff0184c41407980b201e203dc05900f501de02c807682cb0544b4a4163851a002a0adc00304bd05166288e9a8283022410e411988b2042e1f3815e8183007c060823c81fb0a240c240c98bb2178439780ae816b20dc0de405389b6185c27b4033ab1a5584057400b8016064426d8053229e056c019828680a70604029801d006609fa029c00b00d60592019c0330326002c0c88053105220c411081a7016a05fc2ba80bd04a6060205ac03300160644059c6610171014e019800b0322136c0da80b326c603f402940b3801606440598619010902ce005819100ab136c27b4053a77e02e2019c00b0322136c138400b8b1a02d4891805300060684019814500ca06d40e2800b033a05fc01495e503ca02cc00e8157034a010414f911c8067014c00181a1016a00cc0ce811902fe021c0b1857300aa060427490a3034e137406485db09b21b0c9ad40c9816a014c019811902fe021c2b980550302428ccb081a680ab014c00181a101020694145801d00b2075a019c1ad003a014c00181a1016a0a2c0d2803302fe021c2b9810501020702029c0b51292)))) (q (q (ReplayFast.packedGroup 6 0x262c463921b1f323dbc7cd84b70ae63e5c0e080bd1f41008e2798a8e802b214400180cd14ed004e00882f3005a00440098023308e0304005806101a20374074846d16de2dac00280b1101a41545b08f99002a54d2074c0051efa1b4c822907f29ce015c49d40dd80161d3c06e846d2109037639e8867039e01345b7885510da2dc45b385e1015602bc00f80170cb20fc41f780e881a30bd40084061800a004c4288431085a018490880f32306043c13c811080c32144009802301a210c40608a8f14ee1bf427980dd00c202b405585db1899034620d87f501a1030602680c10fa607ba060c0ef00b202ac0608a7906be176c07640ef809a1f440f740ed834e13cc62640c180b202ac42880c10bb609c402681ef01cf00143c0878b1065030602681ef0063497427b40238026008c00288510c3e2a3c06487b524224f948a5843108360ed407982ff047a1424290402390a2034a009c0c110a2004c0118419006200ca06ad93909f9004e06088510026034e01991bf0061004e00281b30446004a066d2d914de02ba009c0050a462bb4577821308da004a060c00510a2030421880cd0052187a066c00510a20334109801308da2a3c5768b67242207a456740cd800a148c5c08b6510ca2dd2060c00510a2030430f80c981922dc45b7885716cd03260648bb110e22e5a064c85910ca2e52060c005004606cc1118aff15da216457e402d80222144212815f0216107c21383eb07d2032401680c1019a0014428861f0516002c1a280e70506182483640c1819a0304aaa40cd800a148c428861f14fe039c5b1860900260a1c80a402d800a00a4002885100221094085842702be0fac1f480c9328606cc20f823304ca0bfc079828b00160d14141802d112a03bc3e180cd01a6039c02b80ec805b214400884250216109c0af83eb07d20324ca182650516002c1a28283083e0bfc056830d08ce00b402280d301ce14cc1ac890b117e0352076c0051ef2181c7cc40d5811a3e1a069c005015602b42ed81d705922f2426c874909e621ca064c00502be0fa4206841f084a0324014800501e6460c068c03103090326002815f07d20fac119861f13361e548c1854c816b001403a81ef044502961198183318d02660ff80aa802302d45a38011166a218c42c886510be2d045a28b3b1686478cb4e809880230044428815f0216029205ac851016a0216042809a816b004442880c9016a2cd2064c00501922d042798b3b09ba21dc43880d08193001426e80c9166a21d443780d1968606045a240c98022214405ac11902be02961f48099958e2c4c037807e810b03f4064884509f6213439585e7015d004602688510006002c0088b470fa646fc01981b9048253645a28485086a2cd41f083e510d60c6a008c005000620d40428b3b002221843018b4121a21d7c41b90d6810b02145a1885f166a08342b38ac6810b02145a0800310a24f94b0199391662095c5898b3d046e483c84c875f106e427a042c85510b6218c5a28b432bae2cd2039c0730042075a01cc117145a08aa018c26b03ad008e002800302a9004659d8b4710ba219442b8b43166a14a45a24007801606347cf82dd213900160038099000a002c0118199032e061c7af8f6f00723e6c2bc860b002202147d14011800a00c49528023032e049404c812102ba18242368d3d17b223bc00888d70a2659e2042c4bb25823e7202acf9f01624be2003c09904ea001c0588023032e061c816905b00720b0a003c005254a008c0cb8085030e002c90d88c311e2230445e9123005e02640ae804d096e34f425d80b521ce40c486780a500aa070c0598513000e50fa05ac005254a008c0cb8085030e026441480b500aa144ca1f92c120b251d486d40cb85c2096a05ad2c1205502ce33280ba814b417c96a90e080c3007c00b80612e72653c078408582421be202ac8d928464164960905e80a712dc0a2402380aa008c00292a50206653c1f183b1024a06b426d804d086610f428e96f7018208f4c458017015e5ce4167805280ab008c00292a50206653c1f183b1035a049426d804d0a3a5bdc05a988b0182005c057973905925dd4029c5a709b1008e02980050242015426d92a5000a0dc427b81c5010a0b24011405380a6026626d92a5000a0dc427b931501660212029c055000a002c26d92a50b1a014c04c8ad50c16026c57080a5159e11b40688adf0fde032c20993e5159a2b743d182948197014c26d809915aa182c04d8ae101a22b7c3f7800500164a9402a80a5159e11ac2368ac10b1a2b2c07680d515a2168406584d881a3001400592a500aa014c26d809915aa182c04d8ae1014a2b3c2368ac1085a16ac56580f315a2035481840cb80a6136c04c8ad50c16026c5708005254a015405282cb086d0296005810b02be0fac20f8427158a2b745658adf02c60a0cc064099a54a014c560805509b617d40f580a503c6109c0af8ca52f6202fa02ac005254a136c04c8055019606ec0b080d101a605ac0b98b13013e046c08f839d25824f94085810916862cd442f8875168e2d040d480fc82e701bc002416ba54a0e5483640d3801608bc14180d3013e0f8408d40d1800a4a9426d809900aa06ec00580cb15ce2cc4068805302d608bc14180d3013e042c08d8079166a10f41d883ef0cf62d0c1ea856510be2cec5a3860b1105) (q (ReplayFast.packedGroup 6 0x425c02580230d2a650c1f4819b081e0da416b402390a245c200ac00505b6000c121800709ba1b4413c824b0e121c2c3b58a3480270054009801105b601340be80f500461f4402981d507de095a011c85100220b6c1128047003e1a54009801105b6008ca7e840b252a001400882db0026008ca7e8851044a011c00a918f003e05fc6f89937084207b407c99428047214400882db044a011c00a8013231e56d402140158026004416d801f10a20054011801b008e1a540af810b153d008e00a801300220b6c00f8851044a011c12c810b0d290056009801105b6214400a822527ca097200ac851002a006c005801f00220b6c4288047004600b41a8896e8047004c00882db10a2580cc11401380220b6c00f8851044a011c0098039049e002c546802280a71f441f281d48073004416d80532526004c4288225008e4f9401c40538026214400882db044a011c00f91c50d29004e002817d00220b6c8c7804d10a208c4009805302160f9c00181d5001637c43c5878f03da0b842c582791d75014e118885100220b6c112817d009a4a4c1ef809302be01dc02981d48027214400882db044a011c8c7801f002e00fc022824f00260fac1f4834500de09a2023c073010a117cb284043800a02ac00f822b040a07f40758a7e80270014055801f009a21440af822b040a07f400980eb01aa29fa01cc695003f010c00882db0072007c023918f1ef9011e026801105b605f401c822500ae011c005405787820f0c1d881ae808f011c002806d02fa004416d80730072007c02688512bfe2c4400780e7022220cc1e587bd0f820e6c12b81ab0239011e002801105b601cc42891ad08da00e48c7801f1622015c0cd822315da011c0858423291a5fb412b4057800a00e4588801f10a25d04ada810b23ca471453b4043800a0044005801f04da11b41708039045e010c86a8211291a015c023c41d08222bb2021c0110086002c00f810704d9010e00882db0072463c00f880700b202ac0ce800b008e0b84021860702de2904477927714ca5e942cd859f0ad6017c72481f91d55017e0268059015600fc0d3827f04f2036c096925080870014013807321ad00e6002801f00220b6c01c911d2da6041400b803b008210a40558207001600a4471988b0086421416f906c8087002c23688de8073001400f8807002221440058047000e11b413c803905ba425c304826702de038402c861f0bb602aa01cc4dd2be20a2200fc80700220b6c0018039003e001c039824b04f215ac021805f2be2343202fc005024d010e002800b00220b7484c9097213e41343018749106e05a42cd895d12a621ec3ed81a2803f07b4002885100220b6c026817d044a010c00f801700be20b413c948d2356330420e8417082202a407b92bb102e083a02fc005162203d4073883303aa1ef4baf4043800a21440088039162205f407a82db00e6000c066804d015603fc02180e7022220cc0ea8d0903a20e6c075821b035629c40ff847c8087001405580ff10a2004401c8b1102fa03d416d8003019a01344168279291a59842c5841d08221e3c28781a5268e010c0758561150900e616d818f2da500ce29590588047017c030401587d6057a009c0030fa6019a008c011002a109400882f3000a008c29180150026000c04e803317e22bbc002804d01d608ac03680631a1100ce00280130006008c04e8523002a004406090d1204e17f401980f9081a00e2019c41f00660fa4acd4033800a000c8688231009a21440ea8241044e00cc86b82052a39030600280230a46004c00180c1205205c44f540c180460044c5580c105ea40b2060d8ab0c06004c0018023013a0054008880d084e12141188003009a21440ea8241044e00cc8178205187502760028eab1d4637c4c558e328047001400a801110a2107c00995930046109c212840d047e02743e887d31d4637c4724816914fd02762428231009a05f40ea40238462082c102823505fe02aa00ac0050026000c0268851002a008c26784dd09be027427980c1039203240de8f9f21aa416c09e818b02d200cc02f8afc8193002c3a7800500060134428886712de1f4409e803281830014011809d09e6004c00a84df09ba002c0018523017a1d3c001885110ce2dec4b793e50aba46fc21b820915b502f60028f9f21ba4354c55902c813b004c00a800310a2034c064409ba1a2323482a4067848200ca016c05f16dd008e00a80130006214404d869500260054011802d09f101864b78b2b06a62dba02fc96f10de21545b8402d800a1ee442887d100060134b01802d04821fb4c9d876b017602c412f805f101a431486b84b7004d017e5c4854316fd00b61f887e100fe0034a8a4023800a21443f483ef07e20ec41d987e527ca1f4400980030136002c008804d05e607c427c99390ed6074405884f700fe03ac04e81ff015650cc10f80052132425c7c3880d00cd00560098011009a214400a87d12422452c1f7802305e60bd400283b10766002c0e8843103e203ac4024023800a1ed421886fd30ae13cc1224015800a21440098003019a004400a84310dfa017c179841b0072008c02c81a7015603fc29c802d09e605440758ae90d3900b600286fd00be0b241534023800a004c4288011002a10c420d803905e61bf4058805f0e7a000c06688070016008c15386c30dda) (ReplayFast.packedGroup 6 0x2cdc00887a9058e2d6c0298441006a0fd2029c011163a0f34000846907ea24bc3508670803700145f880c7004e067a00cc0050096148c00081df0032066c1118ac100aa2bba00cc0050096148c0d38019059255ea00cc0010036006456381e715cd006600d81a7005600cc23382c7034e007403f801902b25f643b988972ee60f84bba401b800a069c0ba804b0a46005402c80ab0066119c0a6814b09b213cc00e801b05ae10c445281dd0f2a34ec18c404b800a00ac02c80ab034e00cc026800103be119c3e883a5009605f402b88932eea014c0cd4057800a069c02c80ab0002077c026804b08ce015c0cd822300d1015e0be87d100b202ac0268053839a0fbc03f404bb0c2028201ad375127900ae00280110002077c00a8193006a04ec01f80590156069c026852302ea08940be802b0292053c8f380b90cee012c5778aeb0426110423583f5125e26ac07187d1014206840e6404b800a00040ef84671ec6079caef82ed0db210cc31e824d072a4484b6b807c806b0164055827f047900ce0088001006a012c7d1801500664382025c005002240c486c8029008e060c870846120bd00d600880351f46137c4724035800a0044019802921c100ce0089031000a004437a4001800a0044025800300a600cc87090d9006a0004c54903080030544002801121b2000c87085f71d86000482f8169005e12dc579864f219e144c0da820301e62b049f280558abe2bea01ac011009600cc01a818b206100d6002801102ba014c025803321b2002c01a804905c20b740bc90eb2142022c82f948d117a02dc1f998688093001400890d9000662ac870403380a60224025804d08ce1fe40198059034e02ac07f804900ae054402a40578112002c17080071d76094406d4055800a016429180ab03f603fc0d3861d009a000c04e807f013e06c41f7854d0ab21e542189231036d0126002804b00660164055822b034e18743fc8053011201340018467043204a407580490112002c5798ae500d6322c170809c8093012c019805900a6022430e8467043204a409780ab01fe069c005804d00060d3404e80da80670014025861d00a6119c02b805f00c60154024816300ce00ca028c00521b617dc86940498c3a08640958113009a1fe403080ff005e002c001806703a62c84035921b118222ec038804900a202b40a280da80d7001486e85f721a9019e30e804d0ee65f4c13d405580961874031805515ca344c0e940638096062c02b4061800606d410b8215015e04ac09180df02b6039432c85c5152d017e08b837680af012c30e846702860014025861d0ff2014c044846701d64d5445e912300ae085c0ce965d000a119c025861d00a602240758057042e0674005800305c2026c002804b0016014c170808908ce18740758057042e06749aa88c51222000c02f8d1300b61d3425c8357061a0714533405f800a012c005805305c2119c30e808901d6015c10b819d0006058c1a9805b0ee62d045c880d90a46163c5bd405b80160b8486d89f520b1015e002804b00a61fe49aa88c1117622f401780830006044c02b81fb036a02ac024807102c6344c98490e321b6434c86487630ada428c87240578206015457283ed00d5015600280530096002c4ea802f0ff2020c001846704fa058c1a6880501221d8c3b980b1117a439486d977121a5014e02580532b26137c0e3805509ee004400280030c3a40c487090d920be433c12f852302ce12dc297851b00b202646174055800a004402581c709be564c0da819d25b618740df903121b2417c04a8a310075014e00880050096000c7cc8fa31f361fe430e805500a601941158f6f0bee015c0eb8fa080af06d40ce81c5061a15b400584ed0d8a015c4f7889c80af13b44b1898f0b9e114c296865b0955014e7cb84b70022012c0298f5f1f46187423381291995014e008800500963e5c7d1861d00063e6c7cc80cf04be148c5f8952c80970014005804b00a63df426f810504ca0bcc941802904a6025c471817d002e411411e80ab076a067408d8005010e41fc842901120da420484385730d8a4e9c14182df09da239c511894e80a7012c005846704da498446288bd131226544a4805706e20014008908920fe02e405d865b038619ac8438053210a3584403805b210217dc27690a7061a091a02dc773009a184429a84d480af383402540538022098c844404b800a002c025826d00b202ac026907f1cbe07bc8089369117a448c11c98ab2101012e7be804789be00ecc7b404380224222020c03d00b204b4100403980b202ac0d384df0076025c04a82c9029a1362016c0bb2a29008e1db83c70235008600290d6803f00147cc4015800a00a2009cbdb00de329a008c01105b60084b698183000a2144008801f0026005416d80212da6447400b80ab008200a405280ad09be02fc01183a5086a0b3c20184d92d82162a011c0050026008400882db223a010401480170156007c00a88512da6029426f80850d290086008801f0026005416d8851000e1b4413c81650046100416b805b00420534055402380260044003801f05b6137436887090ed61c2c4288085001605f401182dd1f3a0a148b8801f0d2a007c00982490689008e00280110026001c0b2804d02fa007c16d84dd0da21c243b5870b14a209e451a81cf0796214404280151f0e))) (q (ReplayFast.packedGroup 6 0x4200cc30d0019005e004820680230024055400d8002069a004c0590003000400484b700ad002600095150ee64c6c000802b26120dc40398e530003002c00c80090022070c00b800d1efa0b8484380010085003600880170006344c00640178172137c02e802d038a03ec27b84d9037e0b24b6940118012314400c86dd002200bc941817d027254c403c8017164601dcb0e402f805e00248418281005e0044032802b0032000c11580511f3a416402d816902ed00be004801118a200ac00c816300fa00bc7be80030c3a3e6c2fb8b2100c20f9c08f402f82c6004400c86dd250605f409c8079002e2c8c03b95ea8023006436e803500fa1d340119283010206ac061400d83860024032801900560044021822b036a011c0118153008a067436284ed117a05a408a40098032002447788bf243600bc0068696805f006400488ef117e486c479899503be070c01680bb0046071432d80a7061a3e848538f9a805b137c02e802f00be13da006c4df00190026015860502420a04025400180321d0c05d866b01721dcc90d8009118a18c4488802d006609f41868147039604040348457000100ae029802b09be00bc25d8054805f1dcc27c402b896e00ac0058019003e01f490d82e100aa23140e1891100421d0c019830d0389006e8b4802e8033006400d81052be21a5a009c04d0081000600080128107013405a407d8002032a03dc04d026901de0268254800b00145f8401180224382013c005004d01ce000826680e30014075406f809a3272036c005187d01ae008822080d30134b704067809a036a031c00103e901860008b6680bf001430f40578022433a02ac00521a5014e002801121b1013e0089030809700040fb4047802243b2022c01120bd00d600890e6806700041ac402f80020d52016c00106b900ae00290c480530044850402380223e8a00dc0050032006caf8896a8037006425b80110002006c00584dd04ce09b483e908924c21dbc4628911004606740e5830d06aa058c141908308f641b2011c0110002002c133826d24c222f44a490890976420c0e195c903e602e484390810a5a24c200dc0110ff257c40624019802243ac05880192612421200cc0050002006413390d480333e7c26f8136802f000403c9531163500060028019002e0004132802d005e002c00d80792a62008c39e876f02722c8c6478c93297a2314488802906ae0c340e29514805305046474023805a00bc00d80790016005c00081df08ce00d40198023008e00aa011c011005a00bc00d807908ce002c55780c32a62006400b80cf004600a41ea86852a962c941758730804700bc016801b00f200d401984670002002c557953103be0b1c58c8045009e040c0f2401b80321dcc01180d70035011e1cb842b100a07840f383170202013a015c02b0015008e008867b000200bc0168019002e033c04f811b0fc60e5c1f6802307aa6372011c02f005a027c08d83ed06c2000200dc02d005e00643b980230002002c233801b002200bc005804b06a600643b9846700022abc01a803305920b1433d8017019e077c081819103ca011c5ac404b802200643b98467000200bc0058aaf006a00cc16482c7058a19ec00b80cf03be2c64022804f020606440f28b17008f0f540144045806a00cc000800b08d2005c067846703ce20142158431162e3284595403580160d341a88b26806731dc005402380461ae2017c02d0032005c017877302da57c43ea9806805f005c026802f076e07ba017c02d02fa005c01e813f00f500b600c8017009a011413195b5005a01640d38193025a08043c097ce805b001400b97412b6a4674588822505da08ec098846700320e74022802d0ee600bc32584f9112a029c26881dd05ae1074452402f802200643b9867b0016000411781df02060794ca782ad00520764015cb1706a62d62014c00b16520d4c5d340198022005c1328fa3000a004411080010032428416e90d90052048414182768053005c0b6802580223b0a00cc017003200440268ec3219e12dc0f740198176005c11d8130802f00ac00b8033002a098c00282fc802f000400c8033004a1dcc0158035008e070c05d865b002e001400582e1005e0234462899503be00a40ab8125033a072c186804b205e62a486f404b800a148c0058743214e028c5f24017800a011c01280b9038602cc628800b00560b840008019005e0234461803511e2077c00b826f00661dcc02690d70e86148c0928be517762f2cab980292862066c20c87df23ce27fa023c01913ca001400c8a490056006425b8005005262a4863403580320484000402b8002005c00c80051ebe3e640ef8523024a05ea012c0190976005c7ce800521a640ac014847e802f0014000801903be00a4005928302fa0bcc471911d002e081c05580bf3116046c012800500320004005817d250600a401988e303be0bcc88e8017015602fc08d82073116119c3b9801b8242013a00cc0470066098c0158007000a012c291802b002a0164055819d034e081c019800108ce00640ba93c50ee604e400d8b7516ee1814649401b8002609c01a8b930abe006a01ac005027200040f5855715f62e742188c930b1e2eb200cc0050032040c00081df02660f8c00a8059040e02acc45813b009a069cc178c8b022617d40258523033a05d400d8b7d16aa) (q (ReplayFast.packedGroup 4 0xac002801f0002004c00a80070016000c30d88c51222009c0a8805a804f00643a6990c80430004004802703ae0082017c16d202100b6002802b0c0a00b404740158022005c0008013002a02fc6d3988b027e01fa00ac001005e05b400a402f8022008c00987d7076e0f1c3e9813f005e01d4308949b0bd500be0008029003e000c11680070139004e0178013096a0512017ceb300270034000801104fe004c033801504a202fa00fc089000b0004002801f007a005200fc0050046003400080110c2200c403d4005803e00147cd401f801a000400880090076447416281890072204c11e4005805200ac0068023003e3e7c005856d000a097c7cb852f1472258c0ba8fa1096a09cc3a18f9d0ee62a22002c011001a005c0008023005237c405c80bb021a575429c807b02da01bc3c38799007e001432b802f0ee606543f197b8805f00a40068f9f00163e74a818ca9179d00b68e780628053098c0114025807e01ea011c001001a00440128029004600ec03d4029802200040068025005e00a4016804301fe0944033402d805600bc014802d00a6181403188ef117e2994a84804519ce013a017c02b005a014c035803705ba024446188f1005e010c3028062805f000403582dd00920544027402d8012014c0b78169008608ac022402b833a) (ReplayFast.packedGroup 3 0xd0022000400180250009000e000800b000a00fc001982f0039000e004800314160016003802100160004002806d02de397c0b640078042007c014800f001600040028007005a397c84098ab005d003e00780028017000c004822a8007005c0088023000200a400c801f000a000c68980a7311601fc13e819300ea05b4c4d80830016001c00d809080070004011801f002a1874001815d00e2122c09482188007005400980270052007c00080070006054405e4027805200ac002801f0002004c00a80070006009c84c904d249e054480f40278052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42182 : (runProg 6 (evenMask 217) (s42182,get4 s42182 0) p42182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3144 121),Z7176,(R u1 Z3 1)⟩,⟨Z809,Z4060,Z809,Z809⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5070,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2445,Z6090,Z2445,Z2445⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3292,(R (R Z7448 u34 34) u98 98),(R (R Z193 u72 72) u100 100)⟩,⟨Z995,Z4616,Z995,Z995⟩,⟨Z1642,Z5288,Z1642,Z1642⟩,⟨(R u36 Z2650 36),(R (R Z6454 u34 34) u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u91 Z544 91),Z3496,Z7848,(R u91 Z544 91)⟩,⟨(R u94 Z1136 94),(R (R Z4768 u8 8) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u57 Z2074 57),Z5555,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2797,Z6717,Z2797,Z2797⟩⟩,⟨⟨Z704,Z3792,Z704,Z704⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4875 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z5812,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2930 121),Z6942,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3196,Z7209,(R u65 Z26 65)⟩,⟨(R Z852 u21 21),Z4240,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1538 94),Z5111,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u57 Z2490 57),Z6154,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z322 u8 8),Z3310,(R (R Z7530 u34 34) u98 98),(R Z322 u8 8)⟩,⟨Z1022,Z4676,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5354,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u36 Z2667 36),(R (R Z6547 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u44 Z583 44),Z3572,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 Z1177 85),(R (R Z4792 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5679,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2831,Z6779,Z2831,Z2831⟩⟩,⟨⟨Z728,Z3837,Z728,Z728⟩,⟨(R u94 Z1352 94),(R (R Z4895 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2356,Z5852,Z2356,Z2356⟩,⟨Z2946,(R (R Z6999 u34 34) u98 98),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3247,Z7292,(R u65 Z66 65)⟩,⟨Z910,Z4356,Z910,Z910⟩,⟨(R u27 Z1554 27),Z5172,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,Z6234,Z2568,Z2568⟩⟩,⟨⟨(R u65 Z434 65),Z3375,Z7676,(R u65 Z434 65)⟩,⟨Z1040,(R (R Z4733 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1880 37),Z5408,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2699 u100 100),(R (R Z6566 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z640,Z3645,Z640,Z640⟩,⟨Z1202,(R (R Z4809 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u44 Z2224 44),Z5728,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2861,(R (R Z6845 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z759,Z3880,Z759,Z759⟩,⟨(R u91 Z1388 91),Z4928,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z5958,Z2382,Z2382⟩,⟨(R u121 Z2979 121),Z7048,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3272,Z7384,(R u65 Z125 65)⟩,⟨Z936,Z4468,Z936,Z936⟩,⟨(R u91 Z1596 91),Z5192,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2618,Z6326,Z2618,Z2618⟩⟩,⟨⟨Z488,Z3443,(R (R Z7762 u34 34) u98 98),Z488⟩,⟨Z1111,(R (R Z4750 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1939 101),Z5478,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2764,Z6666,Z2764,Z2764⟩⟩,⟨⟨Z673,Z3750,Z673,Z673⟩,⟨Z1231,(R (R Z4846 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5793,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2892,Z6911,Z2892,Z2892⟩⟩,⟨⟨Z780,(R (R Z4000 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1422 91),Z5021,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,Z6026,Z2418,Z2418⟩,⟨Z3093,(R (R Z7128 u34 34) u98 98),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3160,Z7186,(R u1 Z10 1)⟩,⟨Z816,Z4108,Z816,Z816⟩,⟨(R u85 Z1493 85),Z5079,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2454 44),Z6111,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z247,Z3296,(R (R Z7452 u34 34) u98 98),Z247⟩,⟨Z1005,Z4633,Z1005,Z1005⟩,⟨(R u94 Z1647 94),Z5307,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2654,Z6460,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z554 91),Z3545,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1140,(R (R Z4777 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z5586,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2803,Z6727,Z2803,Z2803⟩⟩,⟨⟨Z708,Z3816,Z708,Z708⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4881 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z5816,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2934 121),Z6953,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z3200 94),(R (R Z7252 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4280,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1542 94),Z5140,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u121 Z2523 121),Z6176,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z343,Z3314,Z7555,Z343⟩,⟨Z1028,Z4692,Z1028,Z1028⟩,⟨Z1811,Z5382,Z1811,Z1811⟩,⟨Z2678,(R (R Z6551 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z602,Z3579,Z602,Z602⟩,⟨Z1182,(R (R Z4796 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z2168 u98 98),Z5702,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2839,Z6794,Z2839,Z2839⟩⟩,⟨⟨Z733,Z3859,Z733,Z733⟩,⟨(R u27 Z1364 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2362,Z5858,Z2362,Z2362⟩,⟨(R u57 Z2950 57),Z7025,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z88,Z3259,Z7304,Z88⟩,⟨Z921,Z4380,Z921,Z921⟩,⟨(R u27 Z1564 27),Z5177,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2580,(R (R Z6256 u34 34) u98 98),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z447 65),Z3382,(R (R Z7737 u34 34) u98 98),(R u65 Z447 65)⟩,⟨(R u85 Z1072 85),(R (R Z4737 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1885 37),Z5415,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),Z6586,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z645,Z3663,Z645,Z645⟩,⟨Z1208,(R (R Z4815 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5735,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2868,Z6853,Z2868,Z2868⟩⟩,⟨⟨Z764,Z3886,Z764,Z764⟩,⟨(R u91 Z1392 91),Z4959,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,Z5982,Z2398,Z2398⟩,⟨Z2998,Z7068,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3276,Z7392,(R u65 Z130 65)⟩,⟨(R u91 Z964 91),Z4528,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1614,Z5216,Z1614,Z1614⟩,⟨Z2627,Z6354,Z2627,Z2627⟩⟩,⟨⟨Z500,Z3456,(R (R Z7766 u34 34) u98 98),Z500⟩,⟨(R u85 Z1124 85),(R (R Z4755 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1970 37),Z5488,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2774 u38 38),Z6678,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z680,Z3755,Z680,Z680⟩,⟨Z1240,(R (R Z4854 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2246 44),Z5797,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2896,Z6917,Z2896,Z2896⟩⟩,⟨⟨Z790,(R (R Z4015 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1426 91),Z5029,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,Z6046,Z2427,Z2427⟩,⟨(R Z3101 u108 108),(R (R Z7134 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3180 u30 30),(R (R Z7192 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R Z825 u72 72),Z4132,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u94 Z1530 94),Z5085,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u104 Z2469 104),(R (R Z6129 u34 34) u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z272 u38 38),Z3301,Z7506,(R Z272 u38 38)⟩,⟨Z1012,Z4645,Z1012,Z1012⟩,⟨Z1652,Z5320,Z1652,Z1652⟩,⟨Z2658,Z6482,Z2658,Z2658⟩⟩,⟨⟨Z560,Z3550,Z560,Z560⟩,⟨Z1157,(R (R Z4783 u8 8) u72 72),Z1157,Z1157⟩,⟨Z2112,Z5618,Z2112,Z2112⟩,⟨Z2811,Z6749,Z2811,Z2811⟩⟩,⟨⟨(R u94 Z713 94),Z3822,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1330 u30 30),(R (R Z4885 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2342,Z5834,Z2342,Z2342⟩,⟨(R u121 Z2938 121),Z6958,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u94 Z3204 94),(R (R Z7256 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z887,Z4296,Z887,Z887⟩,⟨(R u94 Z1546 94),Z5158,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2541,(R (R Z6195 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3321,(R (R Z7646 u34 34) u98 98),(R (R Z352 u69 69) u103 103)⟩,⟨Z1032,Z4708,Z1032,Z1032⟩,⟨(R Z1815 u100 100),Z5386,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2686,(R (R Z6555 u34 34) u98 98),Z2686,Z2686⟩⟩,⟨⟨(R Z613 u108 108),Z3596,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u85 Z1187 85),(R (R Z4800 u8 8) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨Z2850,Z6803,Z2850,Z2850⟩⟩,⟨⟨Z750,Z3866,Z750,Z750⟩,⟨(R u91 Z1379 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z5864,Z2371,Z2371⟩,⟨(R u57 Z2955 57),Z7030,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3264,(R (R Z7333 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z927,Z4428,Z927,Z927⟩,⟨(R u27 Z1572 27),Z5183,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2589,Z6278,Z2589,Z2589⟩⟩,⟨⟨Z471,Z3388,(R (R Z7754 u34 34) u98 98),Z471⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4742 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z5440,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6654,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z660,Z3706,Z660,Z660⟩,⟨Z1216,(R (R Z4822 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5748,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2877,Z6877,Z2877,Z2877⟩⟩,⟨⟨Z770,(R (R Z3975 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1396 27),Z4993,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2405,(R (R Z5992 u34 34) u98 98),Z2405,Z2405⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7085 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3280,Z7405,(R Z162 u8 8)⟩,⟨(R u91 Z973 91),Z4552,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1629 u30 30),Z5233,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2641,(R (R Z6364 u34 34) u98 98),Z2641,Z2641⟩⟩,⟨⟨Z507,Z3472,Z7790,Z507⟩,⟨(R u85 Z1128 85),(R (R Z4760 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1974 37),Z5496,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2779 u38 38),Z6694,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z689,Z3775,Z689,Z689⟩,⟨Z1249,(R (R Z4858 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u37 Z2284 37),Z5802,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u104 Z2901 104),Z6926,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4024 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1430 91),Z5044,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2433 u103 103),(R (R Z6064 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u57 Z3112 57),Z7159,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u94 Z3188 94),Z7199,(R u65 Z21 65)⟩,⟨(R Z829 u72 72),Z4175,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1534 94),Z5096,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u104 Z2476 104),Z6134,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3305,(R (R Z7526 u34 34) u98 98),(R (R Z297 u69 69) u72 72)⟩,⟨Z1016,Z4660,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5331,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2663 36),(R (R Z6535 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u44 Z574 44),Z3566,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1169 u21 21),(R (R Z4787 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2129 44),Z5673,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2827,Z6762,Z2827,Z2827⟩⟩,⟨⟨(R u94 Z717 94),Z3829,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1347,(R (R Z4889 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2351 u38 38),Z5847,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z6995 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3233,Z7282,(R u1 Z43 1)⟩,⟨Z901,Z4312,Z901,Z901⟩,⟨(R u94 Z1550 94),Z5163,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2559,Z6222,Z2559,Z2559⟩⟩,⟨⟨(R u1 Z415 1),Z3351,(R (R Z7650 u34 34) u98 98),(R u1 Z415 1)⟩,⟨Z1036,Z4720,Z1036,Z1036⟩,⟨(R u36 Z1828 36),Z5397,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2695,(R (R Z6559 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R Z617 u108 108),Z3616,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1193,(R (R Z4805 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z2219 u108 108),Z5722,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2857 u103 103),(R (R Z6839 u34 34) u98 98),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z754,Z3875,Z754,Z754⟩,⟨(R u91 Z1383 91),Z4912,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,Z5870,Z2378,Z2378⟩,⟨(R u121 Z2975 121),Z7037,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3268,(R (R Z7358 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z932,Z4452,Z932,Z932⟩,⟨(R u91 Z1586 91),Z5188,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2593 u98 98),(R (R Z6309 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z481,Z3415,(R (R Z7758 u34 34) u98 98),Z481⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4746 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5461,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6661,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3745,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1225 u8 8),(R (R Z4834 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2236 44),Z5752,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u104 Z2888 104),Z6901,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z774,(R (R Z3984 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1400 27),Z5005,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,Z6014,Z2411,Z2411⟩,⟨Z3052,(R (R Z7108 u34 34) u98 98),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3284,Z7431,(R (R Z189 u72 72) u100 100)⟩,⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u94 Z1635 94),Z5278,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2646,Z6390,Z2646,Z2646⟩⟩,⟨⟨Z511,Z3486,Z7839,Z511⟩,⟨(R u94 Z1132 94),(R (R Z4764 u8 8) u72 72),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),Z5507,(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨Z2790,Z6706,Z2790,Z2790⟩⟩,⟨⟨(R u94 Z700 94),Z3784,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1253 u72 72),(R (R Z4871 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2304 101),Z5807,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u104 Z2905 104),Z6932,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4039 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1470 u30 30),Z5060,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2438,Z6082,Z2438,Z2438⟩,⟨(R u121 Z3137 121),Z7166,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3150 121),(R (R Z7178 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z810,Z4080,Z810,Z810⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5072,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u44 Z2447 44),Z6094,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3293,(R (R Z7449 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1001,Z4620,Z1001,Z1001⟩,⟨(R u94 Z1643 94),Z5291,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2651,(R (R Z6455 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z546 91),Z3508,Z7850,(R u91 Z546 91)⟩,⟨Z1137,(R (R Z4773 u8 8) u72 72),Z1137,Z1137⟩,⟨Z2086,Z5556,Z2086,Z2086⟩,⟨Z2800,Z6719,Z2800,Z2800⟩⟩,⟨⟨(R u94 Z705 94),Z3810,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4876 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z5813,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2931 121),Z6944,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u94 Z3197 94),(R (R Z7228 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u65 Z859 65),Z4255,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1539 94),Z5134,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2497 57),Z6158,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z323 u8 8),Z3311,Z7534,(R Z323 u8 8)⟩,⟨Z1025,Z4680,Z1025,Z1025⟩,⟨Z1765,Z5360,Z1765,Z1765⟩,⟨Z2674,(R (R Z6548 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨Z592,Z3574,Z592,Z592⟩,⟨(R u85 Z1178 85),(R (R Z4793 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5698,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2833,Z6781,Z2833,Z2833⟩⟩,⟨⟨Z729,Z3841,Z729,Z729⟩,⟨Z1353,(R (R Z4896 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2358,Z5853,Z2358,Z2358⟩,⟨(R u57 Z2947 57),(R (R Z7000 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3251,Z7293,(R u65 Z67 65)⟩,⟨Z911,Z4360,Z911,Z911⟩,⟨(R u27 Z1558 27),Z5174,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,Z6238,Z2571,Z2571⟩⟩,⟨⟨(R u65 Z437 65),Z3376,Z7678,(R u65 Z437 65)⟩,⟨Z1041,(R (R Z4734 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1881 37),Z5409,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2700,(R (R Z6568 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z642,Z3647,Z642,Z642⟩,⟨Z1203,(R (R Z4810 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5729,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2863,(R (R Z6846 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z760,Z3881,Z760,Z760⟩,⟨(R u91 Z1389 91),Z4933,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,Z5973,Z2388,Z2388⟩,⟨(R u121 Z2980 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3273,Z7385,(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z4500,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z5205,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,Z6334,Z2621,Z2621⟩⟩,⟨⟨Z489,Z3445,(R (R Z7763 u34 34) u98 98),Z489⟩,⟨Z1114,(R (R Z4751 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1940 101),Z5479,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2766,Z6672,Z2766,Z2766⟩⟩,⟨⟨Z675,Z3752,Z675,Z675⟩,⟨Z1232,(R (R Z4847 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5794,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u104 Z2893 104),Z6913,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z781,(R (R Z4004 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1423 91),Z5022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,Z6030,Z2420,Z2420⟩,⟨Z3096,(R (R Z7131 u34 34) u98 98),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3166,Z7187,(R u1 Z11 1)⟩,⟨Z819,Z4112,Z819,Z819⟩,⟨(R u94 Z1527 94),Z5082,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u104 Z2463 104),Z6113,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3298,Z7475,(R (R Z269 u8 8) u38 38)⟩,⟨Z1006,Z4636,Z1006,Z1006⟩,⟨(R u94 Z1648 94),Z5308,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u36 Z2655 36),Z6472,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u91 Z555 91),Z3546,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1141 94),(R (R Z4780 u8 8) u72 72),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2102 121),Z5589,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2804,Z6728,Z2804,Z2804⟩⟩,⟨⟨(R u94 Z709 94),Z3817,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1307,(R (R Z4882 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2325,Z5820,Z2325,Z2325⟩,⟨(R u121 Z2935 121),Z6954,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3201,(R (R Z7253 u34 34) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z872 65),Z4284,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1543 94),Z5144,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u121 Z2525 121),Z6188,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3315,Z7556,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1029,Z4696,Z1029,Z1029⟩,⟨(R (R Z1812 u100 100) u103 103),Z5383,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2680,(R (R Z6552 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z603,Z3589,Z603,Z603⟩,⟨Z1183,(R (R Z4797 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z2169 u98 98) u108 108),Z5703,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2841,(R (R Z6796 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z734,Z3860,Z734,Z734⟩,⟨(R u27 Z1371 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2367,Z5860,Z2367,Z2367⟩,⟨(R u57 Z2951 57),Z7026,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3260,Z7308,(R u1 Z89 1)⟩,⟨Z922,Z4412,Z922,Z922⟩,⟨(R u27 Z1565 27),Z5178,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2582,Z6272,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z450 65),Z3384,(R (R Z7738 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R u85 Z1077 85),(R (R Z4738 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5416,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2729 101),Z6590,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z647,Z3666,Z647,Z647⟩,⟨Z1210,(R (R Z4817 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 Z2229 44),Z5737,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2870,Z6870,Z2870,Z2870⟩⟩,⟨⟨Z765,Z3888,Z765,Z765⟩,⟨(R u91 Z1393 91),Z4962,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R (R Z5989 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7072 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z141,Z3277,Z7399,Z141⟩,⟨(R u91 Z967 91),Z4540,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1623,Z5218,Z1623,Z1623⟩,⟨Z2630,(R (R Z6361 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨Z501,Z3463,(R (R Z7767 u34 34) u98 98),Z501⟩,⟨(R u85 Z1125 85),(R (R Z4756 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1971 37),Z5490,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2776 u38 38),Z6682,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1242,(R (R Z4855 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2276,Z5799,Z2276,Z2276⟩,⟨(R u104 Z2897 104),Z6918,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z793,(R (R Z4016 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1427 91),Z5032,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2429 u103 103),(R (R Z6061 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3102 u108 108),(R (R Z7135 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3181 u30 30),Z7193,(R u1 Z17 1)⟩,⟨Z826,Z4155,Z826,Z826⟩,⟨(R u94 Z1531 94),Z5086,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u104 Z2470 104),(R (R Z6130 u34 34) u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3302,Z7507,(R (R Z294 u69 69) u72 72)⟩,⟨Z1013,Z4648,Z1013,Z1013⟩,⟨Z1657,Z5321,Z1657,Z1657⟩,⟨(R u36 Z2659 36),Z6484,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z565,Z3551,Z565,Z565⟩,⟨Z1158,(R (R Z4784 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2117,Z5659,Z2117,Z2117⟩,⟨Z2815,Z6750,Z2815,Z2815⟩⟩,⟨⟨(R u94 Z714 94),Z3823,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1331,(R (R Z4886 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2345,Z5837,Z2345,Z2345⟩,⟨(R u121 Z2939 121),(R (R Z6972 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3205,Z7279,(R u1 Z38 1)⟩,⟨Z894,Z4300,Z894,Z894⟩,⟨(R u94 Z1547 94),Z5159,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2542,(R (R Z6196 u34 34) u98 98),Z2542,Z2542⟩⟩,⟨⟨Z406,Z3331,(R (R Z7647 u34 34) u98 98),Z406⟩,⟨Z1033,Z4712,Z1033,Z1033⟩,⟨(R Z1817 u103 103),Z5387,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2688,(R (R Z6556 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R Z614 u108 108),Z3613,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u85 Z1188 85),(R (R Z4801 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2211,Z5707,Z2211,Z2211⟩,⟨(R Z2853 u103 103),(R (R Z6819 u34 34) u98 98),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z751,Z3868,Z751,Z751⟩,⟨(R u91 Z1380 91),Z4904,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z5866,Z2374,Z2374⟩,⟨(R u57 Z2956 57),Z7033,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3265,(R (R Z7353 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z929,Z4440,Z929,Z929⟩,⟨(R u91 Z1580 91),Z5184,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2590 u98 98),Z6282,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z475,Z3390,(R (R Z7755 u34 34) u98 98),Z475⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4743 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z5442,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z6656,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3727,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1219,(R (R Z4823 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u44 Z2233 44),Z5749,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2881,Z6882,Z2881,Z2881⟩⟩,⟨⟨Z771,(R (R Z3976 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1397 27),Z4999,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2406,Z5994,Z2406,Z2406⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7089,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z175,Z3281,Z7408,Z175⟩,⟨(R u91 Z977 91),Z4592,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1630 u30 30),Z5261,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2642,Z6378,Z2642,Z2642⟩⟩,⟨⟨Z508,Z3473,Z7836,Z508⟩,⟨(R u94 (R u85 Z1129 85) 94),(R (R Z4761 u8 8) u72 72),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u104 Z2051 104),Z5498,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨Z2781,Z6698,Z2781,Z2781⟩⟩,⟨⟨(R Z694 u30 30),Z3776,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1250 u72 72),(R (R Z4868 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2285 37),Z5803,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u104 Z2902 104),Z6927,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z800,(R (R Z4028 u8 8) u72 72),Z800,Z800⟩,⟨Z1447,Z5051,Z1447,Z1447⟩,⟨(R Z2434 u103 103),Z6066,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u57 Z3118 57),Z7160,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3192,Z7200,(R u65 Z22 65)⟩,⟨Z830,Z4180,Z830,Z830⟩,⟨(R u94 Z1535 94),Z5097,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2477,Z6150,Z2477,Z2477⟩⟩,⟨⟨(R Z298 u69 69),Z3307,(R (R Z7527 u34 34) u98 98),(R Z298 u69 69)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5334,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2664 36),(R (R Z6536 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z576,Z3568,Z576,Z576⟩,⟨(R Z1170 u21 21),(R (R Z4788 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2130 44),Z5676,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2828,Z6765,Z2828,Z2828⟩⟩,⟨⟨Z719,Z3830,Z719,Z719⟩,⟨Z1348,(R (R Z4890 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2353 u38 38),Z5848,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2943 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3234,Z7285,(R u65 Z62 65)⟩,⟨Z904,Z4320,Z904,Z904⟩,⟨(R u94 Z1551 94),Z5165,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R Z2562 u34 34),Z6224,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u1 Z417 1),Z3353,(R (R Z7651 u34 34) u98 98),(R u1 Z417 1)⟩,⟨Z1037,Z4724,Z1037,Z1037⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5403,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2696 u100 100),(R (R Z6560 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,⟨Z1194,(R (R Z4806 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z2220 u108 108),Z5723,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2858 u103 103),(R (R Z6842 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z755,Z3876,Z755,Z755⟩,⟨(R u91 Z1384 91),Z4917,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,Z5871,Z2379,Z2379⟩,⟨(R u121 Z2976 121),Z7038,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3269,(R (R Z7359 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z933,Z4456,Z933,Z933⟩,⟨(R u91 Z1590 91),Z5189,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,(R (R Z6310 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨Z482,Z3417,(R (R Z7759 u34 34) u98 98),Z482⟩,⟨Z1095,(R (R Z4747 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5474,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6662,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3746,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1226 u8 8),(R (R Z4840 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5789,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2889,Z6902,Z2889,Z2889⟩⟩,⟨⟨Z775,(R (R Z3988 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1401 27),Z5008,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,Z6016,Z2412,Z2412⟩,⟨(R u44 Z3069 44),Z7113,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3285,Z7432,(R (R Z190 u72 72) u100 100)⟩,⟨Z985,Z4607,Z985,Z985⟩,⟨(R u94 Z1636 94),Z5281,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2647,Z6394,Z2647,Z2647⟩⟩,⟨⟨(R u27 Z518 27),Z3489,Z7840,(R u27 Z518 27)⟩,⟨Z1133,(R (R Z4765 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z5530,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨Z2792,Z6708,Z2792,Z2792⟩⟩,⟨⟨Z701,Z3786,Z701,Z701⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4872 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z5808,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2907,Z6934,Z2907,Z2907⟩⟩,⟨⟨Z804,(R (R Z4040 u8 8) u72 72),Z804,Z804⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5065,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2439,Z6084,Z2439,Z2439⟩,⟨(R u121 Z3138 121),Z7167,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3155,Z7182,(R u1 Z7 1)⟩,⟨Z813,Z4087,Z813,Z813⟩,⟨(R u94 Z1483 94),Z5073,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u44 Z2448 44),Z6098,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3294,(R (R Z7450 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1002,Z4628,Z1002,Z1002⟩,⟨(R u94 Z1644 94),Z5292,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2652,(R (R Z6456 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z548 91),Z3512,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1138 94),(R (R Z4775 u8 8) u72 72),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u121 Z2093 121),Z5582,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2801,(R (R Z6721 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨Z706,Z3811,Z706,Z706⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4879 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z5814,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2932 121),Z6947,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3198,(R (R Z7248 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4256,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1540 94),Z5135,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2516 121),Z6160,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3312,Z7552,(R Z324 u8 8)⟩,⟨Z1026,Z4684,Z1026,Z1026⟩,⟨(R u36 Z1773 36),Z5367,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2675,(R (R Z6549 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z593,Z3575,Z593,Z593⟩,⟨Z1180,(R (R Z4794 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2166 u108 108),Z5699,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2834,(R (R Z6783 u34 34) u98 98),Z2834,Z2834⟩⟩,⟨⟨Z731,Z3854,Z731,Z731⟩,⟨Z1357,(R (R Z4897 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2359,Z5854,Z2359,Z2359⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3257,(R (R Z7297 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z913,Z4364,Z913,Z913⟩,⟨(R u27 Z1559 27),Z5175,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z6248,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z441 65),Z3378,(R (R Z7735 u34 34) u98 98),(R u65 Z441 65)⟩,⟨(R u85 Z1069 85),(R (R Z4735 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1882 37),Z5412,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2703 37),Z6578,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z643,Z3652,Z643,Z643⟩,⟨Z1205,(R (R Z4811 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u44 Z2226 44),Z5731,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2864,(R (R Z6847 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z761,Z3882,Z761,Z761⟩,⟨(R u91 Z1390 91),Z4943,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,Z5974,Z2389,Z2389⟩,⟨(R u121 Z2981 121),Z7062,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3274,Z7386,(R u65 Z127 65)⟩,⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z5213,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,Z6338,Z2623,Z2623⟩⟩,⟨⟨Z496,Z3446,(R (R Z7764 u34 34) u98 98),Z496⟩,⟨(R u85 Z1122 85),(R (R Z4752 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1941 101),Z5480,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2768,Z6674,Z2768,Z2768⟩⟩,⟨⟨Z676,Z3753,Z676,Z676⟩,⟨Z1234,(R (R Z4850 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2242 44),Z5795,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2894,Z6915,Z2894,Z2894⟩⟩,⟨⟨Z783,(R (R Z4007 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1424 91),Z5025,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2421,Z6042,Z2421,Z2421⟩,⟨(R Z3099 u108 108),(R (R Z7132 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3172,Z7188,(R u1 Z12 1)⟩,⟨Z822,Z4116,Z822,Z822⟩,⟨(R u94 Z1528 94),Z5083,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2464,Z6114,Z2464,Z2464⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3299,Z7476,(R (R Z270 u8 8) u38 38)⟩,⟨Z1008,Z4640,Z1008,Z1008⟩,⟨Z1649,Z5312,Z1649,Z1649⟩,⟨Z2656,Z6476,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z557 91),Z3547,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1148,(R (R Z4781 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z5592,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2805,Z6730,Z2805,Z2805⟩⟩,⟨⟨Z710,Z3818,Z710,Z710⟩,⟨(R Z1328 u30 30),(R (R Z4883 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2329,Z5822,Z2329,Z2329⟩,⟨(R u121 Z2936 121),Z6956,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z3202 94),(R (R Z7254 u34 34) u98 98),Z35⟩,⟨(R u85 (R u65 Z875 65) 85),Z4288,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1544 94),Z5145,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2529 121),(R (R Z6193 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3316,Z7560,(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1030,Z4700,Z1030,Z1030⟩,⟨(R (R Z1813 u100 100) u103 103),Z5384,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2682,(R (R Z6553 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z605,Z3591,Z605,Z605⟩,⟨Z1184,(R (R Z4798 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2170,Z5704,Z2170,Z2170⟩,⟨Z2845,Z6800,Z2845,Z2845⟩⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,⟨(R u27 Z1377 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,Z5861,Z2368,Z2368⟩,⟨(R u57 Z2952 57),Z7028,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3262,(R (R Z7310 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z924,Z4416,Z924,Z924⟩,⟨(R u27 Z1566 27),Z5179,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6274,Z2585,Z2585⟩⟩,⟨⟨Z455,Z3385,(R (R Z7739 u34 34) u98 98),Z455⟩,⟨(R u85 Z1081 85),(R (R Z4739 u8 8) u72 72),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1890 101),Z5425,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6594,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z648,Z3668,Z648,Z648⟩,⟨Z1212,(R (R Z4819 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2230 44),Z5741,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2872,Z6872,Z2872,Z2872⟩⟩,⟨⟨Z766,Z3890,Z766,Z766⟩,⟨Z1394,Z4963,Z1394,Z1394⟩,⟨Z2403,(R (R Z5990 u34 34) u98 98),Z2403,Z2403⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7077,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3278,(R (R Z7401 u34 34) u98 98),(R u36 Z151 36)⟩,⟨(R u91 Z970 91),Z4544,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,Z5219,Z1626,Z1626⟩,⟨Z2632,(R (R Z6362 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨Z504,Z3469,(R (R Z7768 u34 34) u98 98),Z504⟩,⟨(R u94 (R u85 Z1126 85) 94),(R (R Z4757 u8 8) u72 72),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u37 Z1972 37),Z5491,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2777 u38 38),Z6688,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z684,Z3757,Z684,Z684⟩,⟨Z1245,(R (R Z4856 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u37 Z2278 37),Z5800,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2898,Z6920,Z2898,Z2898⟩⟩,⟨⟨Z796,(R (R Z4020 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1428 91),Z5033,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2430 u103 103),(R (R Z6062 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3103 u108 108),(R (R Z7136 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3182 u30 30),Z7196,(R u1 Z18 1)⟩,⟨(R Z827 u72 72),Z4163,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1532 94),Z5087,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2471,(R (R Z6131 u34 34) u98 98),Z2471,Z2471⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3303,(R (R Z7522 u34 34) u98 98),(R (R Z295 u69 69) u72 72)⟩,⟨Z1014,Z4652,Z1014,Z1014⟩,⟨Z1659,Z5324,Z1659,Z1659⟩,⟨(R u36 Z2661 36),(R (R Z6533 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z567,Z3563,Z567,Z567⟩,⟨Z1167,(R (R Z4785 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 Z2118 44),Z5660,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2819,Z6752,Z2819,Z2819⟩⟩,⟨⟨Z715,Z3824,Z715,Z715⟩,⟨(R u94 Z1344 94),(R (R Z4887 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2348,Z5839,Z2348,Z2348⟩,⟨(R u121 Z2940 121),Z6976,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3211,Z7280,(R u1 Z40 1)⟩,⟨Z896,Z4304,Z896,Z896⟩,⟨(R u94 Z1548 94),Z5161,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2548,Z6198,Z2548,Z2548⟩⟩,⟨⟨(R u1 Z408 1),Z3339,(R (R Z7648 u34 34) u98 98),(R u1 Z408 1)⟩,⟨Z1034,Z4716,Z1034,Z1034⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5388,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2691,(R (R Z6557 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R Z615 u108 108),Z3614,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u85 Z1189 85),(R (R Z4802 u8 8) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2214,Z5718,Z2214,Z2214⟩,⟨(R Z2855 u103 103),Z6823,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z752,Z3873,Z752,Z752⟩,⟨(R u91 Z1381 91),Z4906,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,Z5868,Z2376,Z2376⟩,⟨(R u121 Z2973 121),Z7035,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3266,(R (R Z7356 u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z930,Z4444,Z930,Z930⟩,⟨(R u91 Z1584 91),Z5185,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2591 u98 98),Z6294,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z478,Z3412,(R (R Z7756 u34 34) u98 98),Z478⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4744 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z5445,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z6658,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3742,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1222 u8 8),(R (R Z4829 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5750,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2886,(R (R Z6891 u34 34) u98 98),Z2886,Z2886⟩⟩,⟨⟨Z772,(R (R Z3979 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1398 27),Z5001,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,Z6006,Z2407,Z2407⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7090,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z181,Z3282,Z7409,Z181⟩,⟨(R u91 Z979 91),Z4595,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1632 u30 30),Z5264,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2644,Z6380,Z2644,Z2644⟩⟩,⟨⟨Z509,Z3475,Z7837,Z509⟩,⟨(R u94 (R u85 Z1130 85) 94),(R (R Z4762 u8 8) u72 72),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z5500,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨Z2784,Z6702,Z2784,Z2784⟩⟩,⟨⟨Z698,Z3780,Z698,Z698⟩,⟨(R Z1251 u72 72),(R (R Z4869 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2291 37),Z5804,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2903,Z6929,Z2903,Z2903⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4032 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5053,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2435,Z6078,Z2435,Z2435⟩,⟨(R u121 Z3132 121),Z7161,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u94 Z3193 94),Z7201,(R u65 Z23 65)⟩,⟨(R u1 Z833 1),Z4184,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u94 Z1536 94),Z5099,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u104 Z2481 104),Z6151,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z300,Z3308,(R (R Z7528 u34 34) u98 98),Z300⟩,⟨Z1019,Z4668,Z1019,Z1019⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5338,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2665,(R (R Z6545 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u44 Z578 44),Z3569,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1175 85),(R (R Z4790 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2150,Z5677,Z2150,Z2150⟩,⟨Z2829,(R (R Z6769 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z724,Z3833,Z724,Z724⟩,⟨(R u94 Z1350 94),(R (R Z4891 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2354 u38 38),Z5849,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2944 121),(R (R Z6997 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3245,Z7289,(R u65 Z63 65)⟩,⟨Z906,Z4348,Z906,Z906⟩,⟨(R u94 Z1552 94),Z5168,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2563,Z6226,Z2563,Z2563⟩⟩,⟨⟨(R u1 Z421 1),Z3372,Z7674,(R u1 Z421 1)⟩,⟨Z1038,Z4728,Z1038,Z1038⟩,⟨(R (R u36 (R Z1841 u34 34) 36) u40 40),Z5404,(R (R u36 (R Z1841 u34 34) 36) u40 40),(R (R u36 (R Z1841 u34 34) 36) u40 40)⟩,⟨(R Z2697 u100 100),(R (R Z6562 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z621,Z3620,Z621,Z621⟩,⟨Z1199,(R (R Z4807 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2221 u108 108),Z5724,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2859,(R (R Z6843 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z757,Z3877,Z757,Z757⟩,⟨(R u91 Z1385 91),Z4921,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,Z5872,Z2380,Z2380⟩,⟨(R u121 Z2977 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3270,(R (R Z7360 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z934,Z4460,Z934,Z934⟩,⟨(R u91 Z1591 91),Z5190,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,(R (R Z6311 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨Z485,Z3420,(R (R Z7760 u34 34) u98 98),Z485⟩,⟨Z1107,(R (R Z4748 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5475,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2753,Z6663,Z2753,Z2753⟩⟩,⟨⟨Z671,Z3747,Z671,Z671⟩,⟨(R Z1227 u8 8),(R (R Z4842 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5790,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2890,Z6905,Z2890,Z2890⟩⟩,⟨⟨Z776,(R (R Z3992 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1403 27),Z5009,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,Z6018,Z2414,Z2414⟩,⟨Z3074,Z7114,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3289,(R (R Z7444 u34 34) u98 98),(R Z191 u100 100)⟩,⟨Z989,Z4608,Z989,Z989⟩,⟨Z1640,Z5282,Z1640,Z1640⟩,⟨Z2648,Z6398,Z2648,Z2648⟩⟩,⟨⟨(R u27 Z524 27),Z3491,Z7841,(R u27 Z524 27)⟩,⟨Z1134,(R (R Z4766 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),Z5552,(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨Z2794,Z6710,Z2794,Z2794⟩⟩,⟨⟨Z702,Z3787,Z702,Z702⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4873 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z5809,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2915 57),(R (R Z6936 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z806,(R (R Z4044 u8 8) u72 72),Z806,Z806⟩,⟨(R u94 Z1476 94),Z5066,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u44 Z2441 44),Z6086,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3142 121),Z7169,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,Z7185,(R u1 Z9 1)⟩,⟨Z815,Z4104,Z815,Z815⟩,⟨(R u85 Z1487 85),Z5076,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2451,Z6105,Z2451,Z2451⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3295,(R (R Z7451 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1003,Z4632,Z1003,Z1003⟩,⟨(R u94 Z1646 94),Z5305,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u36 Z2653 36),Z6458,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u91 Z550 91),Z3536,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1139 94),(R (R Z4776 u8 8) u72 72),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2096 121),Z5584,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2802,Z6726,Z2802,Z2802⟩⟩,⟨⟨(R u94 Z707 94),Z3814,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4880 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z5815,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2933 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z3199 94),(R (R Z7251 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4272,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1541 94),Z5136,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u121 Z2519 121),Z6162,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z326,Z3313,Z7554,Z326⟩,⟨Z1027,Z4688,Z1027,Z1027⟩,⟨Z1791,Z5369,Z1791,Z1791⟩,⟨Z2677,(R (R Z6550 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z596,Z3577,Z596,Z596⟩,⟨Z1181,(R (R Z4795 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R Z2167 u98 98) u108 108),Z5700,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2837,Z6792,Z2837,Z2837⟩⟩,⟨⟨Z732,Z3858,Z732,Z732⟩,⟨(R u27 Z1363 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2361,Z5857,Z2361,Z2361⟩,⟨(R u57 Z2949 57),Z7024,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3258,Z7301,(R Z87 u98 98)⟩,⟨Z920,Z4368,Z920,Z920⟩,⟨(R u27 Z1560 27),Z5176,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,(R (R Z6254 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨(R u65 Z443 65),Z3380,(R (R Z7736 u34 34) u98 98),(R u65 Z443 65)⟩,⟨(R u85 Z1070 85),(R (R Z4736 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1883 37),Z5413,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2706 37),Z6580,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z644,Z3661,Z644,Z644⟩,⟨Z1206,(R (R Z4812 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2227 44),Z5734,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2866,Z6850,Z2866,Z2866⟩⟩,⟨⟨Z763,Z3883,Z763,Z763⟩,⟨(R u91 Z1391 91),Z4957,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2392,Z5975,Z2392,Z2392⟩,⟨(R u121 Z2982 121),Z7063,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3275,Z7390,(R u65 Z129 65)⟩,⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2626,Z6340,Z2626,Z2626⟩⟩,⟨⟨Z499,Z3449,(R (R Z7765 u34 34) u98 98),Z499⟩,⟨(R u94 (R u85 Z1123 85) 94),(R (R Z4753 u8 8) u72 72),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1969 37),Z5487,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2771,Z6676,Z2771,Z2771⟩⟩,⟨⟨Z678,Z3754,Z678,Z678⟩,⟨Z1236,(R (R Z4852 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5796,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u104 Z2895 104),Z6916,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z789,(R (R Z4008 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1425 91),Z5026,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2424,Z6044,Z2424,Z2424⟩,⟨Z3100,(R (R Z7133 u34 34) u98 98),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3175,Z7190,(R u1 Z15 1)⟩,⟨(R Z824 u72 72),Z4120,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1529 94),Z5084,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2465,Z6115,Z2465,Z2465⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3300,(R (R Z7502 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z1011,Z4644,Z1011,Z1011⟩,⟨Z1651,Z5318,Z1651,Z1651⟩,⟨(R u36 Z2657 36),Z6478,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3548,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1155,(R (R Z4782 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u121 Z2109 121),Z5617,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2806,(R (R Z6738 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u94 Z711 94),Z3820,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1329 u30 30),(R (R Z4884 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2341,Z5832,Z2341,Z2341⟩,⟨(R u121 Z2937 121),Z6957,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u94 Z3203 94),(R (R Z7255 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z883,Z4292,Z883,Z883⟩,⟨(R u94 Z1545 94),Z5157,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2537,(R (R Z6194 u34 34) u98 98),Z2537,Z2537⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3317,(R (R Z7643 u34 34) u98 98),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1031,Z4704,Z1031,Z1031⟩,⟨(R (R Z1814 u100 100) u103 103),Z5385,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2684,(R (R Z6554 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨Z608,Z3593,Z608,Z608⟩,⟨(R u85 Z1186 85),(R (R Z4799 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2175 44),Z5705,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2847,Z6801,Z2847,Z2847⟩⟩,⟨⟨Z749,Z3862,Z749,Z749⟩,⟨(R u91 Z1378 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2369,Z5863,Z2369,Z2369⟩,⟨(R u57 Z2953 57),Z7029,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3263,Z7317,(R u1 Z91 1)⟩,⟨Z925,Z4420,Z925,Z925⟩,⟨(R u27 Z1571 27),Z5180,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u98 98),Z6276,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z459,Z3386,(R (R Z7740 u34 34) u98 98),Z459⟩,⟨(R u85 Z1083 85),(R (R Z4740 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1891 101),Z5436,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z6596,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z656,Z3670,Z656,Z656⟩,⟨Z1214,(R (R Z4821 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5747,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2874,Z6875,Z2874,Z2874⟩⟩,⟨⟨Z768,Z3891,Z768,Z768⟩,⟨(R u27 Z1395 27),Z4988,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,(R (R Z5991 u34 34) u98 98),Z2404,Z2404⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7078,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3279,Z7402,(R u36 Z161 36)⟩,⟨(R u91 Z971 91),Z4548,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u30 30),Z5221,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2639,(R (R Z6363 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨Z506,Z3470,Z7786,Z506⟩,⟨(R u85 Z1127 85),(R (R Z4759 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1973 37),Z5494,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2778 u38 38),Z6690,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,⟨(R Z1248 u72 72),(R (R Z4857 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2281 37),Z5801,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u104 Z2899 104),(R (R Z6922 u34 34) u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4023 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1429 91),Z5039,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2432 u103 103),(R (R Z6063 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u57 Z3106 57),Z7139,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3184 u30 30),Z7198,(R u65 Z19 65)⟩,⟨(R Z828 u72 72),Z4164,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1533 94),Z5094,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u104 Z2475 104),(R (R Z6132 u34 34) u98 98),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3304,(R (R Z7525 u34 34) u98 98),(R (R Z296 u69 69) u72 72)⟩,⟨Z1015,Z4659,Z1015,Z1015⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5326,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,(R (R Z6534 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,⟨Z1168,(R (R Z4786 u8 8) u72 72),Z1168,Z1168⟩,⟨Z2124,Z5672,Z2124,Z2124⟩,⟨Z2824,(R (R Z6754 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u94 Z716 94),Z3825,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1345 94),(R (R Z4888 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2350 u38 38),Z5841,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z6992 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3219,Z7281,(R u1 Z41 1)⟩,⟨Z898,Z4308,Z898,Z898⟩,⟨(R u94 Z1549 94),Z5162,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2554,Z6218,Z2554,Z2554⟩⟩,⟨⟨(R u1 Z411 1),Z3341,(R (R Z7649 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1035,Z4719,Z1035,Z1035⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5389,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2694 u100 100),(R (R Z6558 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z616 u108 108),Z3615,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u85 Z1190 85),(R (R Z4804 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2217 u108 108),Z5721,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2856 u103 103),Z6826,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z753,Z3874,Z753,Z753⟩,⟨(R u91 Z1382 91),Z4910,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,Z5869,Z2377,Z2377⟩,⟨(R u121 Z2974 121),Z7036,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3267,(R (R Z7357 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z931,Z4448,Z931,Z931⟩,⟨(R u91 Z1585 91),Z5187,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u98 98),Z6304,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z480,Z3413,(R (R Z7757 u34 34) u98 98),Z480⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4745 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z5458,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6660,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3743,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1224 u8 8),(R (R Z4833 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2235 44),Z5751,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2887,Z6895,Z2887,Z2887⟩⟩,⟨⟨Z773,(R (R Z3980 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1399 27),Z5003,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2409,Z6010,Z2409,Z2409⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7092,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3283,(R (R Z7424 u34 34) u98 98),(R Z188 u72 72)⟩,⟨(R u91 Z980 91),Z4596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1634 94),Z5277,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2645,Z6382,Z2645,Z2645⟩⟩,⟨⟨Z510,Z3479,Z7838,Z510⟩,⟨(R u85 Z1131 85),(R (R Z4763 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z5503,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨Z2788,Z6704,Z2788,Z2788⟩⟩,⟨⟨Z699,Z3783,Z699,Z699⟩,⟨(R Z1252 u72 72),(R (R Z4870 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2296 37),Z5805,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u104 Z2904 104),Z6930,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4036 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5056,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u44 Z2436 44),Z6080,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3136 121),Z7163,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z3194 94),(R (R Z7205 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u1 Z840 1),Z4188,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1537 94),Z5100,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2484 u108 108),Z6152,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3309,(R (R Z7529 u34 34) u98 98),(R Z321 u8 8)⟩,⟨Z1021,Z4672,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5341,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2666 36),(R (R Z6546 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u44 Z580 44),Z3570,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u85 Z1176 85),(R (R Z4791 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2162,Z5678,Z2162,Z2162⟩,⟨Z2830,Z6776,Z2830,Z2830⟩⟩,⟨⟨Z726,Z3835,Z726,Z726⟩,⟨(R u94 Z1351 94),(R (R Z4892 u8 8) u72 72),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2355 u38 38),Z5851,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2945 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,Z7290,(R u65 Z64 65)⟩,⟨Z908,Z4352,Z908,Z908⟩,⟨Z1553,Z5171,Z1553,Z1553⟩,⟨(R Z2565 u34 34),Z6228,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u1 Z424 1),Z3373,Z7675,(R u1 Z424 1)⟩,⟨Z1039,Z4732,Z1039,Z1039⟩,⟨(R u37 Z1879 37),Z5405,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2698 u100 100),(R (R Z6564 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z639,Z3642,Z639,Z639⟩,⟨Z1201,(R (R Z4808 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2222,Z5725,Z2222,Z2222⟩,⟨Z2860,(R (R Z6844 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z758,Z3879,Z758,Z758⟩,⟨(R u91 Z1387 91),Z4922,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,Z5954,Z2381,Z2381⟩,⟨(R u121 Z2978 121),Z7047,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3271,(R (R Z7361 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z935,Z4464,Z935,Z935⟩,⟨(R u91 Z1592 91),Z5191,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,(R (R Z6312 u34 34) u98 98),Z2616,Z2616⟩⟩,⟨⟨Z486,Z3441,(R (R Z7761 u34 34) u98 98),Z486⟩,⟨Z1108,(R (R Z4749 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5476,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2757,Z6664,Z2757,Z2757⟩⟩,⟨⟨Z672,Z3749,Z672,Z672⟩,⟨Z1228,(R (R Z4845 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u44 Z2239 44),Z5792,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u104 Z2891 104),(R (R Z6907 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z777,(R (R Z3996 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1421 91),Z5011,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,Z6022,Z2415,Z2415⟩,⟨Z3089,Z7115,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3291,(R (R Z7447 u34 34) u98 98),(R (R Z192 u72 72) u100 100)⟩,⟨Z992,Z4612,Z992,Z992⟩,⟨Z1641,Z5283,Z1641,Z1641⟩,⟨Z2649,(R (R Z6453 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z541 91),Z3495,Z7845,(R u91 Z541 91)⟩,⟨(R u94 Z1135 94),(R (R Z4767 u8 8) u72 72),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u57 Z2067 57),Z5553,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2796,Z6716,Z2796,Z2796⟩⟩,⟨⟨(R u94 Z703 94),Z3789,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4874 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z5811,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2929 57),Z6940,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z807,(R (R Z4048 u8 8) u72 72),Z807,Z807⟩,⟨(R u94 Z1477 94),Z5069,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u44 Z2442 44),Z6088,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3143 121),Z7173,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42182 ok42182)
