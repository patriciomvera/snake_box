import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 128105521225897) (lf 90169483231246) (lf 128105521225897) (lf 128105521225897)) (lf 16040714383) (lf 1144045712428351662)) (node (node (lf 96217938911367) (lf 1144031966183538774) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 655402) (lf 101716973625493) (lf 101716973625493)) (lf 16711753881) (lf 16846250171)) (node (node (lf 50031738724379) (lf 136352327729216) (lf 50031738724379) (lf 50031738724379)) (node (lf 2072757) (lf 8117261023746805940236) (lf 2072757) (lf 2072757)) (lf 9371950412022486253726) (lf 1157563659344150720)) (node (node (lf 8191075032088930599054) (lf 15973376110) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 8117450185926272122912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9076870068535266394278) (lf 3547567))) (node (node (node (lf 1597573) (lf 900827138058944536) (lf 1597573) (lf 1597573)) (node (lf 15906250893) (lf 96766955749396) (lf 15906250893) (lf 15906250893)) (lf 51132995510293) (lf 8121131109)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 108864805060676) (lf 1466535) (lf 1466535)) (lf 14967070931) (lf 141304224653533)) (node (node (lf 15944730714125) (lf 139653010145376) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 8781650055176219508748) (lf 12819325087) (lf 12819325087)) (lf 141302345490593) (lf 3326221)) (node (node (lf 106113677910169) (lf 98417028759584) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489704943750) (lf 990882084149657636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 128108608659625) (lf 3293515))) (node (node (node (lf 4630683653) (lf 1116999921246863400) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 120956614574106) (lf 131403519221903) (lf 131403519221903)) (lf 16443416725) (lf 16443547829)) (node (node (lf 7822122132367603810436) (lf 9371702679952213475356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 14898937936) (lf 3825541145) (lf 3825541145)) (lf 12839366271999406669852) (lf 141304358756543)) (node (node (lf 14832345243) (lf 16577052686) (lf 14832345243) (lf 14832345243)) (node (lf 106115691323553) (lf 6493974571253223391252) (lf 106115691323553) (lf 106115691323553)) (lf 64328745918533) (lf 3195163)) (node (node (lf 1017911383462019235) (lf 107764152664132) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695949) (lf 8117459201921619902512) (lf 1695949) (lf 1695949)) (lf 7315742763) (lf 3277149))) (node (node (node (lf 13355901063) (lf 954870336271843392) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783081) (lf 130852622024736) (lf 106114751783081) (lf 106114751783081)) (lf 16711868629) (lf 17249018089)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 140753058660456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69825498701911) (lf 70926889590849)) (node (node (lf 88521357615247) (lf 13288128563) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 8707854076080038838292) (lf 581699) (lf 581699)) (lf 9003074085041039229092) (lf 3375413)) (node (node (lf 11745419427) (lf 87970325725196) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 1071978764487606352) (lf 15906480269) (lf 15906480269)) (lf 16980484325) (lf 3309933)))) (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 1044936279962468516) (lf 108861181181966) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1513262256791076936) (lf 2007267)) (node (node (lf 927837191354310794) (lf 15033983072) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516153) (lf 15838576682) (lf 516153) (lf 516153)) (lf 1117010369560772760) (lf 68727732019293)) (node (node (lf 85232590957988797898440714) (lf 123158724870216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 8117288045344570212364) (lf 1564735) (lf 1564735)) (lf 53332690051105) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 806234502648332300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 999887084515360800) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3260741))) (node (node (node (lf 1597575) (lf 1144021517937393688) (lf 1597575) (lf 1597575)) (node (lf 1941645) (lf 120956211920916) (lf 1941645) (lf 1941645)) (lf 12544308434414017740820) (lf 8389566549)) (node (node (lf 14161191059) (lf 1135043458626453624) (lf 14161191059) (lf 14161191059)) (node (lf 2023615) (lf 127556503011396) (lf 2023615) (lf 2023615)) (lf 16846119067) (lf 16980549869)) (node (node (lf 51129505521685) (lf 138553901154406) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325151) (lf 882783596853936142) (lf 17114325151) (lf 17114325151)) (lf 17248821409) (lf 3326223)) (node (node (lf 123708011454617) (lf 1153057305299779620) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874311) (lf 8781695104366632828964) (lf 57729796874311) (lf 57729796874311)) (lf 136904835899561) (lf 3244369))) (node (node (node (lf 13221601413) (lf 1008913530592428078) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176731410598) (lf 130852219371546) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1761367) (lf 974935)) (node (node (lf 7822230220957885309060) (lf 9150593952646429409308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 17180917840) (lf 12416622761) (lf 12416622761)) (lf 139103053766869) (lf 9445881521099734106302)) (node (node (lf 10805813389) (lf 12013797408) (lf 10805813389) (lf 10805813389)) (node (lf 12953526433) (lf 738671708118220820) (lf 12953526433) (lf 12953526433)) (lf 128108474425509) (lf 3178789)) (node (node (lf 10773348921001831055364) (lf 1112519962998456388) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695939) (lf 891820483728162884) (lf 1695939) (lf 1695939)) (lf 16846266603) (lf 3211615))) (node (node (node (lf 122891) (lf 1116999922857476160) (lf 122891) (lf 122891)) (node (lf 483379) (lf 107763145932836) (lf 483379) (lf 483379)) (lf 15101255833) (lf 9445854497302812360888)) (node (node (lf 1261038684137005078) (lf 125355600674856) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1581243) (lf 7231763265011608305676) (lf 1581243) (lf 1581243)) (lf 105785658228184424664121374) (lf 14167680482238421270592)) (node (node (lf 122606352326807) (lf 655411) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630403) (lf 6493992588950267789338) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3506485)) (node (node (lf 1384489) (lf 107761535320076) (lf 1384489) (lf 1384489)) (lf 5436465167) (lf 13503584176538450182222) (lf 3244399)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 10994736874783047434250) (lf 127552879132686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14698586323) (lf 2023603)) (node (node (lf 5435940877) (lf 15302418532) (lf 5435940877) (lf 5435940877)) (node (lf 319511) (lf 108863462883376) (lf 319511) (lf 319511)) (lf 6376104027) (lf 14020102025499227619420)) (node (node (lf 8043492070650799079562) (lf 138551887888456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523358271) (lf 7231916387398939181068) (lf 8523358271) (lf 8523358271)) (lf 70925010313297) (lf 3514795)) (node (node (lf 53328528793625) (lf 98415686582284) (lf 53328528793625) (lf 53328528793625)) (node (lf 98530627489893313900199942) (lf 9445732852826087604256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500754985) (lf 3211591))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 130851816718356) (lf 61026184060971) (lf 61026184060971)) (lf 121510330785989) (lf 16980582645)) (node (node (lf 1220629) (lf 9371648634557661675544) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 13288210502) (lf 1515577) (lf 1515577)) (lf 68725718605909) (lf 2089087)) (node (node (lf 88521223397517) (lf 139654889193596) (lf 88521223397517) (lf 88521223397517)) (node (lf 70922862469153) (lf 8560172033800502018062) (lf 70922862469153) (lf 70922862469153)) (lf 15504007331) (lf 3277077)) (node (node (lf 1008911880453079196) (lf 12013142058) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147973) (lf 1044942872669356074) (lf 128106595147973) (lf 128106595147973)) (lf 1049465172316979368) (lf 3490133))) (node (node (node (lf 882795696851353733) (lf 878307492533633076) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1071961176664227982) (lf 96767761055776) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967038163) (lf 2023639)) (node (node (lf 10671562903) (lf 138548935098396) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 130856648556636) (lf 16711688377) (lf 16711688377)) (lf 9298167940976811344076) (lf 2105473)) (node (node (lf 121506572181645) (lf 1466410) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559265) (lf 8117360107336654782484) (lf 17248559265) (lf 17248559265)) (lf 130307766132933) (lf 3457321)) (node (node (lf 15369314469) (lf 1153057307581481030) (lf 15369314469) (lf 15369314469)) (node (lf 1925315) (lf 8781695121958818873412) (lf 1925315) (lf 1925315)) (lf 1941613) (lf 3342687))) (node (node (node (lf 1171595) (lf 13423370312) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 122056797306916) (lf 1466515) (lf 1466515)) (lf 16711950549) (lf 8523833435)) (node (node (lf 10805780631) (lf 109962840309806) (lf 10805780631) (lf 10805780631)) (node (lf 2072763) (lf 7231790286609372577804) (lf 2072763) (lf 2072763)) (lf 140202833862863) (lf 141304358969537)) (node (node (lf 87421577519247) (lf 14765416540) (lf 87421577519247) (lf 87421577519247)) (node (lf 55531042054213) (lf 8707655920994969059354) (lf 55531042054213) (lf 55531042054213)) (lf 128108608643271) (lf 3506487)) (node (node (lf 10920940896786378440740) (lf 122055186694156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 7449862223) (lf 131407411994799) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620749) (lf 84672327663636) (lf 11879620749) (lf 11879620749)) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 3288604685) (lf 15436636262) (lf 3288604685) (lf 3288604685)) (node (lf 1515687) (lf 127555160834096) (lf 1515687) (lf 1515687)) (lf 14967087323) (lf 16980599021)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 990868890010124300) (lf 12953575599) (lf 12953575599)) (lf 15101321437) (lf 3195149)) (node (node (lf 4362346521) (lf 882803943187972116) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 7231916400593078714404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13282196222757368004680) (lf 3162443))) (node (node (node (lf 1409392645) (lf 878307491728326696) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 96767358402586) (lf 97318524477583) (lf 97318524477583)) (lf 16443482325) (lf 16980549861)) (node (node (lf 83418980732527781374738436) (lf 7084306414808068325404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 129755660517446) (lf 8120639541) (lf 8120639541)) (lf 53332555767837) (lf 141304358985951)) (node (node (lf 10537361557) (lf 16577036300) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705503264) (lf 693635711844433940) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 59930162520133) (lf 3424537)) (node (node (lf 2885984291) (lf 140754065293354) (lf 2885984291) (lf 2885984291)) (node (lf 876623) (lf 882802289357127728) (lf 876623) (lf 876623)) (lf 1925227) (lf 3539291))) (node (node (node (lf 4765048839) (lf 1144021519816441908) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 120957017227296) (lf 4362477609) (lf 4362477609)) (lf 14430036119) (lf 13872496543863466164280)) (node (node (lf 14429642899) (lf 123155906297886) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 130856782774366) (lf 1531963) (lf 1531963)) (lf 9298154428528259072156) (lf 70927023808609)) (node (node (lf 18144022454287) (lf 11812134960) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197630113) (lf 1071938082557263892) (lf 141300197630113) (lf 141300197630113)) (lf 134706081079493) (lf 3260715)) (node (node (lf 3154452519) (lf 1153057310131617900) (lf 3154452519) (lf 3154452519)) (node (lf 15906480325) (lf 8781650087062056714310) (lf 15906480325) (lf 15906480325)) (lf 200119438647402) (lf 3178861))) (node (node (node (lf 918820095354028164) (lf 14228676692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716797751741530132) (lf 140748495257636) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16711852185) (lf 16980599003)) (node (node (lf 12416458905) (lf 123157785346106) (lf 12416458905) (lf 12416458905)) (node (lf 16980123829) (lf 5903651734897633214476) (lf 16980123829) (lf 16980123829)) (lf 8265145767599913156766) (lf 1157564759124410560)) (node (node (lf 122608365592731) (lf 15570722920) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910645915652) (lf 1071941381092147226) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407143526599) (lf 3350935)) (node (node (lf 128104984289447) (lf 140746884644876) (lf 128104984289447) (lf 128104984289447)) (lf 16040714439) (lf 1144045712696983758) (lf 3424627))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 828759099802173604) (lf 9529802766) (lf 828759099802173604) (lf 828759099802173604)) (lf 1071978770998018190) (lf 111830139851395718072385586)) (node (node (lf 783713206178758790) (lf 1026943873429831776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 14764703786) (lf 134702591025317) (lf 134702591025317)) (lf 1117015867253227720) (lf 9372081034554964132026)) (node (node (lf 50031738707987) (lf 138551351017536) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980025501) (lf 8781343810401557757964) (lf 16980025501) (lf 16980025501)) (lf 1843297) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 16577839214) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 8707745996286051516448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076843046387410583718) (lf 3178821))) (node (node (node (lf 1138823) (lf 1035935126880305176) (lf 1138823) (lf 1138823)) (node (lf 1351821) (lf 107762072190996) (lf 1351821) (lf 1351821)) (lf 64327672045589) (lf 8121131093)) (node (node (lf 1812111379) (lf 17046683659) (lf 1812111379) (lf 1812111379)) (node (lf 1466519) (lf 13153992772) (lf 1466519) (lf 1466519)) (lf 16846151899) (lf 17249050861)) (node (node (lf 51129237069845) (lf 139653278580836) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 6493920524759159963662) (lf 17114325179) (lf 17114325179)) (lf 17248821469) (lf 3162383)) (node (node (lf 123708011454623) (lf 98417297195044) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 999889283538616356) (lf 1646665) (lf 1646665)) (lf 136904835915945) (lf 3342667))) (node (node (node (lf 4630814725) (lf 1144021519011135528) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 122056126218266) (lf 131403384938639) (lf 131403384938639)) (lf 134705007206597) (lf 991351)) (node (node (lf 7822230220957885309074) (lf 105563585773596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 15570108496) (lf 8120639529) (lf 8120639529)) (lf 12839492374438441861148) (lf 140204578824415)) (node (node (lf 88521223348365) (lf 12013699092) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744817) (lf 7231844334202947633172) (lf 141300197744817) (lf 141300197744817)) (lf 59930162274341) (lf 3277083)) (node (node (lf 1351717) (lf 1112516664463523908) (lf 1351717) (lf 1351717)) (node (lf 1679555) (lf 990888681219424304) (lf 1679555) (lf 1679555)) (lf 7449960491) (lf 3293533))) (node (node (node (lf 13356032135) (lf 1008913531800387648) (lf 13356032135) (lf 13356032135)) (node (lf 12953460905) (lf 140748226822176) (lf 12953460905) (lf 12953460905)) (lf 14430150809) (lf 141303956185273)) (node (node (lf 1261025489527685140) (lf 116559507521576) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819325083) (lf 130857722298476) (lf 12819325083) (lf 12819325083)) (lf 69825364451415) (lf 70926889394241)) (node (node (lf 105014166282395) (lf 13289021510) (lf 105014166282395) (lf 105014166282395)) (node (lf 680003) (lf 8781641052375011262484) (lf 680003) (lf 680003)) (lf 8707908163813707907236) (lf 3391797)) (node (node (lf 15503515811) (lf 90169349013516) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1153043558988234832) (lf 5436465223) (lf 5436465223)) (lf 16980484301) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 1044936280432255142) (lf 9530114062) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 5839167571) (lf 2007251)) (node (node (lf 7600842271574514024582) (lf 1117015865977405536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 466983) (lf 15972810794) (lf 466983) (lf 466983)) (lf 1117015867253129368) (lf 70926889492573)) (node (node (lf 85232590957989897410068490) (lf 125357748158536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 882782497342308364) (lf 4362592315) (lf 4362592315)) (lf 70925010329681) (lf 3318163)) (node (node (lf 1318945) (lf 98415686270988) (lf 1318945) (lf 1318945)) (node (lf 43435608825863) (lf 1153009474127659040) (lf 43435608825863) (lf 43435608825863)) (lf 66527500755045) (lf 3293509))) (node (node (node (lf 1204363) (lf 711654507528044572) (lf 1204363) (lf 1204363)) (node (lf 129754184581260) (lf 122055723565076) (lf 129754184581260) (lf 129754184581260)) (lf 14832804051) (lf 8389566517)) (node (node (lf 10403111059) (lf 1144050657881211000) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 129755526299716) (lf 1368215) (lf 1368215)) (lf 9224371956933029675162) (lf 16980549853)) (node (node (lf 51129505521677) (lf 139653412798566) (lf 51129505521677) (lf 51129505521677)) (node (lf 9371810785588751483038) (lf 7231916388498450808846) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1153045214564941984) (lf 3178773)) (node (node (lf 864779649745649816) (lf 107764152565802) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57729796874309) (lf 882802288551657514) (lf 57729796874309) (lf 57729796874309)) (lf 136904835670185) (lf 3260753))) (node (node (node (lf 11074183301) (lf 1035935128356700206) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082833550) (lf 140747824168986) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 52232641372183) (lf 2040055)) (node (node (lf 2080579607) (lf 9371954881531346681884) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 122060555403356) (lf 16711622837) (lf 16711622837)) (lf 139103322218709) (lf 9445881521099733975230)) (node (node (lf 121506840682637) (lf 16577200160) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 792714901499232276) (lf 17248559289) (lf 17248559289)) (lf 130307497681093) (lf 3227941)) (node (node (lf 10773348927598900822020) (lf 108863664291910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1794255) (lf 990899676335702084) (lf 1794255) (lf 1794255)) (lf 16040943843) (lf 3277151))) (node (node (node (lf 221195) (lf 1135014321366990912) (lf 221195) (lf 221195)) (node (lf 1482931) (lf 108862657576996) (lf 1482931) (lf 1482931)) (lf 16711868617) (lf 2056315)) (node (node (lf 1261038684137005076) (lf 126455112319016) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 16980123835) (lf 5682263784414951669772) (lf 16980123835) (lf 16980123835)) (lf 105785658228184424395685918) (lf 141304359002361)) (node (node (lf 105014166282383) (lf 1466448) (lf 105014166282383) (lf 105014166282383)) (node (lf 1728707) (lf 738675006653104154) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3522869)) (node (node (lf 57727649128485) (lf 108861046964236) (lf 57727649128485) (lf 57727649128485)) (lf 6375989319) (lf 13503516619794991923246) (lf 3260783)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 10994736881380318601226) (lf 129751902421006) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 14295916691) (lf 2056419)) (node (node (lf 3288604687) (lf 1117018065000661092) (lf 3288604687) (lf 3288604687)) (node (lf 93696104730989123072213014) (lf 11811815472) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6241869851) (lf 141304224768221)) (node (node (lf 8043618172539944263818) (lf 139651399532616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341791) (lf 8117360102938608271372) (lf 4228341791) (lf 4228341791)) (lf 53332555735073) (lf 3547567)) (node (node (lf 4362346527) (lf 1071955127001006092) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 792723697592254500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273269289) (lf 3227975))) (node (node (node (lf 1597603) (lf 10469531676) (lf 1597603) (lf 1597603)) (node (lf 61026184060967) (lf 87971265249306) (lf 61026184060967) (lf 61026184060967)) (lf 121510330785941) (lf 16712114405)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 120959567364166) (lf 4362543157) (lf 4362543157)) (lf 51133398294557) (lf 70927023726687)) (node (node (lf 10805813403) (lf 9395658764) (lf 10805813403) (lf 10805813403)) (node (lf 11806208975238511067168) (lf 8781532962685419290638) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8634112179769926238370) (lf 3326229)) (node (node (lf 1008911880453079192) (lf 16576544810) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15638012103) (lf 1071964470836232234) (lf 15638012103) (lf 15638012103)) (lf 9150634525732254580904) (lf 3539285))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 107762877497376) (lf 1450033) (lf 1450033)) (lf 14430134471) (lf 2039929)) (node (node (lf 10268893319) (lf 139648446742556) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 140752253354076) (lf 12416524441) (lf 12416524441)) (lf 8265136760400524181660) (lf 70927023841401)) (node (node (lf 14832345237) (lf 2023466) (lf 14832345237) (lf 14832345237)) (node (lf 106115288670369) (lf 8707655917696434176020) (lf 106115288670369) (lf 106115288670369)) (lf 134705812644037) (lf 3162411)) (node (node (lf 15369412773) (lf 129754385449040) (lf 15369412773) (lf 15369412773)) (node (lf 1925339) (lf 990900775847329862) (lf 1925339) (lf 1925339)) (lf 68726792478821) (lf 3514795))) (node (node (node (lf 1269899) (lf 1135017070347386952) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 127554355527716) (lf 1482805) (lf 1482805)) (lf 15101239449) (lf 8523833403)) (node (node (lf 101715631349909) (lf 123156980039726) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980074653) (lf 8117234002149041668108) (lf 16980074653) (lf 16980074653)) (lf 140202833862815) (lf 141304358772929)) (node (node (lf 122606218076311) (lf 16577691740) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940565910847266882) (lf 891797393983979546) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 131407277777095) (lf 3522871)) (node (node (lf 10920940896786848227366) (lf 127552744914956) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 6375989263) (lf 140203773485231) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3178881) (lf 1106053) (lf 1106053)) (node (lf 15906250917) (lf 87970862596116) (lf 15906250917) (lf 15906250917)) (lf 1744981) (lf 1859763)) (node (node (lf 5436088333) (lf 1135033563021803622) (lf 5436088333) (lf 5436088333)) (node (lf 1515671) (lf 129754184122416) (lf 1515671) (lf 1515671)) (lf 14832853203) (lf 16980599005)) (node (node (lf 18143888236565) (lf 139652339056726) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1152998479011381260) (lf 12953575583) (lf 12953575583)) (lf 123710025212065) (lf 3244301)) (node (node (lf 6509830169) (lf 1112496870032703508) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 8117360116132747804708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13282128667113555558440) (lf 3195211))) (node (node (node (lf 2483134469) (lf 963877533915988008) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 107762474844186) (lf 131403519221927) (lf 131403519221927)) (lf 14832803989) (lf 16980549845)) (node (node (lf 83418980840616371454885892) (lf 8412471988117571960860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 130855172161606) (lf 4362543145) (lf 4362543145)) (lf 68725987057693) (lf 141304358985919)) (node (node (lf 121506572230805) (lf 9529876494) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268019740704) (lf 8117261028144852451348) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 59930430971973) (lf 3473689)) (node (node (lf 2886000675) (lf 882803945067020336) (lf 2886000675) (lf 2886000675)) (node (lf 876611) (lf 8117450194722365145136) (lf 876611) (lf 876611)) (lf 7449976939) (lf 3178845))) (node (node (node (lf 10134610055) (lf 13087752250) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381430824) (lf 122056528871456) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9076798001593970114710) (lf 13872528070710259417144)) (node (node (lf 10671546503) (lf 95668786282536) (lf 10671546503) (lf 10671546503)) (node (lf 34638576050203) (lf 140752387571806) (lf 34638576050203) (lf 34638576050203)) (lf 9298167940976408625308) (lf 70927023808577)) (node (node (lf 52229017165851) (lf 16577331248) (lf 52229017165851) (lf 52229017165851)) (node (lf 9445602264933327044768) (lf 1153002877057892372) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307497435301) (lf 3309867)) (node (node (lf 6912548903) (lf 78074720927756) (lf 6912548903) (lf 6912548903)) (node (lf 13758931085) (lf 999920069864292432) (lf 13758931085) (lf 13758931085)) (lf 1639378441399517284) (lf 3195245))) (node (node (node (lf 1171471) (lf 1135023667417153620) (lf 1171471) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 11811553322) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16711950537) (lf 17114816747)) (node (node (lf 828750302635278484) (lf 109964048269376) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581213) (lf 6493947545257412608012) (lf 1581213) (lf 1581213)) (lf 9371954918371161194654) (lf 9482770506747171569856)) (node (node (lf 122606218043535) (lf 16577790056) (lf 122606218043535) (lf 122606218043535)) (node (lf 112713432342661) (lf 792721500716531744) (lf 112713432342661) (lf 112713432342661)) (lf 131407143526567) (lf 3375425)) (node (node (lf 101716705222821) (lf 81373390077966) (lf 101716705222821) (lf 101716705222821)) (lf 13893165199) (lf 1144045712696983726) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 8560118009301034123428) (lf 96766553096206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436465225) (lf 2023669)) (node (node (lf 927828394254614662) (lf 1035951072684589152) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12148056213) (lf 14898937898) (lf 12148056213) (lf 12148056213)) (lf 1008923978503880856) (lf 2072701)) (node (node (lf 85232590831888008332066826) (lf 139650862661696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2072733) (lf 9445426597056309575692) (lf 2072733) (lf 2072733)) (lf 53332690051153) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 17181335680) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 8781541979780278698016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870068535266164902) (lf 3195205))) (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (node (lf 1941669) (lf 108861583835156) (lf 1941669) (lf 1941669)) (lf 12544308438262509879364) (lf 8121131061)) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (node (lf 1564839) (lf 120959433146436) (lf 1564839) (lf 1564839)) (lf 14967070875) (lf 17249050845)) (node (node (lf 51129237069837) (lf 9298276031209849946212) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 6493947546356924235790) (lf 12819226783) (lf 12819226783)) (lf 15101304993) (lf 3211535)) (node (node (lf 106113677893785) (lf 135800692539428) (lf 106113677893785) (lf 106113677893785)) (node (lf 44535120453701) (lf 1044925280483409956) (lf 44535120453701) (lf 44535120453701)) (lf 128108608430249) (lf 3178833))) (node (node (node (lf 10000375941) (lf 878304193596047406) (lf 10000375941) (lf 10000375941)) (node (lf 131404458745999) (lf 127553684439066) (lf 131404458745999) (lf 131404458745999)) (lf 121510330671253) (lf 1040503)) (node (node (lf 7822230218758660702340) (lf 9371810766343270563868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 15838576720) (lf 8120639513) (lf 8120639513)) (lf 12839492372788973043740) (lf 140203773386943)) (node (node (lf 10805813397) (lf 12013748250) (lf 10805813397) (lf 10805813397)) (node (lf 141300197744801) (lf 8117288049742616723476) (lf 141300197744801) (lf 141300197744801)) (lf 130307766132963) (lf 3293467)) (node (node (lf 55528894275619) (lf 1112518863486812228) (lf 55528894275619) (lf 55528894275619)) (node (lf 1794253) (lf 8191345257408394657840) (lf 1794253) (lf 1794253)) (lf 16040960235) (lf 3342685))) (node (node (node (lf 891803995751956615) (lf 12885450816) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 105564995961000) (lf 11006197796) (lf 105564995961000) (lf 105564995961000)) (lf 15101255881) (lf 17249018041)) (node (node (lf 10330428900450345598996) (lf 117659019165736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856923) (lf 140753327095916) (lf 16845856923) (lf 16845856923)) (lf 105785658228184424664186958) (lf 70926620958785)) (node (node (lf 122606352326811) (lf 13288529990) (lf 122606352326811) (lf 122606352326811)) (node (lf 811075) (lf 9445723839029763080212) (lf 811075) (lf 811075)) (lf 9003056068993060733092) (lf 3424565)) (node (node (lf 11745419399) (lf 9395585036) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 8781650099156684619868) (lf 6376005711) (lf 6376005711)) (lf 1135037413930598604) (lf 3162479)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 1044936280432255140) (lf 120955809267726) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 6107619411) (lf 2007219)) (node (node (lf 2214715405) (lf 1135030264486920288) (lf 2214715405) (lf 2214715405)) (node (lf 466967) (lf 17180917802) (lf 466967) (lf 466967)) (lf 1117015867118911640) (lf 68727329366109)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592303) (lf 76971182997516) (lf 4362592303) (lf 4362592303)) (lf 53332689952801) (lf 3326211)) (node (node (lf 18144022470681) (lf 1112496869495832588) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630687899719) (lf 8191345248612301635616) (lf 56630687899719) (lf 56630687899719)) (lf 57731273498697) (lf 3342661))) (node (node (node (lf 1597579) (lf 878297595318222876) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 127553281785876) (lf 1433647) (lf 1433647)) (lf 14295916741) (lf 7852564533)) (node (node (lf 14161240211) (lf 1144052856904466556) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 130855037943876) (lf 2023591) (lf 2023591)) (lf 1810525) (lf 16980484317)) (node (node (lf 51129237020685) (lf 138555109113976) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 8117360104038119899150) (lf 1581121) (lf 1581121)) (lf 15504023779) (lf 3195157)) (node (node (lf 1008894837821505688) (lf 135802839924778) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1477237857281687620) (lf 990888681219162154) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 1117020816129425608) (lf 3293521))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176731410574) (lf 90170691190816) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12618104422856248672278) (lf 2089207)) (node (node (lf 5838675991) (lf 126454307012636) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 127558113624156) (lf 12953526441) (lf 12953526441)) (lf 123709890928797) (lf 9445881518900173848766)) (node (node (lf 14832378013) (lf 12013830180) (lf 14832378013) (lf 14832378013)) (node (lf 12953460897) (lf 7231916391796985692180) (lf 12953460897) (lf 12953460897)) (lf 125909316706469) (lf 3309861)) (node (node (lf 10773348927599102173188) (lf 135802974240838) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1925327) (lf 999906875724660804) (lf 1925327) (lf 1925327)) (lf 16846282987) (lf 3293535))) (node (node (node (lf 352267) (lf 1144021520621748288) (lf 352267) (lf 352267)) (node (lf 1532083) (lf 11006509092) (lf 1532083) (lf 1532083)) (lf 14430052505) (lf 8523849851)) (node (node (lf 88520954929301) (lf 138549740404776) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980074677) (lf 5903624713299868942348) (lf 16980074677) (lf 16980074677)) (lf 140202833862875) (lf 141304359002337)) (node (node (lf 122606352326799) (lf 974928) (lf 122606352326799) (lf 122606352326799)) (node (lf 1859779) (lf 7231916395095520575514) (lf 1859779) (lf 1859779)) (lf 61029942616135) (lf 3359031)) (node (node (lf 57728185999397) (lf 9395896332) (lf 57728185999397) (lf 57728185999397)) (lf 7449731143) (lf 13503584176538449985582) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 10994736881380117200906) (lf 130851414065166) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14698602707) (lf 2056403)) (node (node (lf 5436088335) (lf 1135032463510175844) (lf 5436088335) (lf 5436088335)) (node (lf 1515699) (lf 120958090969136) (lf 1515699) (lf 1515699)) (lf 6376087579) (lf 17249050875)) (node (node (lf 8043618171440365453450) (lf 123159530176596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341883) (lf 882782498147827724) (lf 8523341883) (lf 8523341883)) (lf 70925010313249) (lf 3383707)) (node (node (lf 35736342732825) (lf 1153057303689166860) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 882795691481841700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500738601) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 13087506460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 90170288537626) (lf 61026184060943) (lf 61026184060943)) (lf 117112149942421) (lf 16712114389)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 122059079008326) (lf 3825639465) (lf 3825639465)) (lf 68725718605853) (lf 115457138711704186634747966)) (node (node (lf 121506840682651) (lf 12013633548) (lf 121506840682651) (lf 121506840682651)) (node (lf 11806492703664705568816) (lf 5903651739295679725588) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1876069) (lf 3375385)) (node (node (lf 1008911880453062808) (lf 120958292295722) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15638012101) (lf 127550328799274) (lf 15638012101) (lf 15638012101)) (lf 1117020816129196200) (lf 3359063))) (node (node (node (lf 4764852231) (lf 1116999922052169780) (lf 4764852231) (lf 4764852231)) (node (lf 3288719401) (lf 108862389141536) (lf 3288719401) (lf 3288719401)) (lf 14967038151) (lf 113643749955258445950943288)) (node (node (lf 14429659287) (lf 9372062967922403770396) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 127558247841886) (lf 16711622825) (lf 16711622825)) (lf 9298167940976811344028) (lf 70927023841377)) (node (node (lf 14832345229) (lf 11811577904) (lf 14832345229) (lf 14832345229)) (node (lf 141300197695665) (lf 8117450179329202356244) (lf 141300197695665) (lf 141300197695665)) (lf 134705812644005) (lf 3195179)) (node (node (lf 8412526037914533249156) (lf 130853897093200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634058124478226382986) (lf 999907975236288582) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1639378441399517284) (lf 3228009))) (node (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 129753378816036) (lf 64324987297813) (lf 64324987297813)) (lf 16711852233) (lf 17114833147)) (node (node (lf 10805780629) (lf 123157382692916) (lf 10805780629) (lf 10805780629)) (node (lf 1581237) (lf 8781316788803793485836) (lf 1581237) (lf 1581237)) (lf 140202699579551) (lf 141304224751841)) (node (node (lf 105014032031887) (lf 14899634270) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868501719538221060) (lf 8191246166121964421146) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407277777063) (lf 3391803)) (node (node (lf 10920940896786848227364) (lf 129751768203276) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 7449731087) (lf 140203773452463) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3277185) (lf 1138821) (lf 1138821)) (node (lf 1450125) (lf 90169885884436) (lf 1450125) (lf 1450125)) (lf 51132995624981) (lf 9224480056518695862450)) (node (node (lf 5436219405) (lf 1144040762276560998) (lf 5436219405) (lf 5436219405)) (node (lf 2023609) (lf 130853695766576) (lf 2023609) (lf 2023609)) (lf 16846135515) (lf 141304224719069)) (node (node (lf 18143888236557) (lf 136354475212896) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 8781641047976964751372) (lf 17114341567) (lf 17114341567)) (lf 17248821471) (lf 3260685)) (node (node (lf 88521357631641) (lf 990890334245060628) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486430125394151096454) (lf 882795692287361060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835916005) (lf 3244363))) (node (node (node (lf 4630618117) (lf 11274838056) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155279) (lf 108861986488346) (lf 105015240155279) (lf 105015240155279)) (lf 16443416773) (lf 16980549813)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 140750776959046) (lf 4362543129) (lf 4362543129)) (lf 68725718556701) (lf 141304358887647)) (node (node (lf 10537361549) (lf 12013649934) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664302850080) (lf 8781343814799604269076) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 59930430971941) (lf 3490073)) (node (node (lf 11208532131) (lf 1112496871911751728) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 8707746005082144538672) (lf 876635) (lf 876635)) (lf 7315742819) (lf 3195229))) (node (node (node (lf 11208351879) (lf 1144021520219095098) (lf 11208351879) (lf 11208351879)) (node (lf 11879702697) (lf 127554087092256) (lf 11879702697) (lf 11879702697)) (lf 15101255893) (lf 17249018101)) (node (node (lf 14429708439) (lf 105564391079976) (lf 14429708439) (lf 14429708439)) (node (lf 67623924883483) (lf 129757942218856) (lf 67623924883483) (lf 67623924883483)) (lf 1826911) (lf 70927023611969)) (node (node (lf 52228882915343) (lf 13154803780) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 8191345242015231868948) (lf 1597507) (lf 1597507)) (lf 134705543946405) (lf 3326251)) (node (node (lf 11745435815) (lf 81373255860236) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1071977664975962192) (lf 15906611405) (lf 15906611405)) (lf 200119438647396) (lf 3244397))) (node (node (node (lf 3154370575) (lf 1144030866671910996) (lf 3154370575) (lf 3154370575)) (node (lf 12416622757) (lf 13153894442) (lf 12416622757) (lf 12416622757)) (lf 15101141145) (lf 17114816731)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 2072769) (lf 7231817308207136849932) (lf 2072769) (lf 2072769)) (lf 9371954918371161129118) (lf 1157564759124213952)) (node (node (lf 122608365592719) (lf 15839158380) (lf 122608365592719) (lf 122608365592719)) (node (lf 125908377215173) (lf 8117360113933724549152) (lf 125908377215173) (lf 125908377215173)) (lf 131407143297191) (lf 3440961)) (node (node (lf 128104984289445) (lf 84671925010446) (lf 128104984289445) (lf 128104984289445)) (lf 16040845519) (lf 1076488969238724782) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 1044931881915957412) (lf 107761669537806) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 6510223433) (lf 2056437)) (node (node (lf 927837190347636870) (lf 15033171979) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9002839869819446395028) (lf 15570108458) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1117015867253227672) (lf 70926889607261)) (node (node (lf 85232590957989897477251082) (lf 8412724213885960978504) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1135012671697354908) (lf 7231844329804901122060) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 70925010329693) (lf 3260675)) (node (node (lf 8191210140627843072142) (lf 17181892736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 990879885126402080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 1335431) (lf 1135014318682636312) (lf 1335431) (lf 1335431)) (node (lf 15906152589) (lf 9932767252) (lf 15906152589) (lf 15906152589)) (lf 12544308438262509879316) (lf 8389566565)) (node (node (lf 10403094675) (lf 17047249022) (lf 10403094675) (lf 10403094675)) (node (lf 1564823) (lf 122058944790596) (lf 1564823) (lf 1564823)) (lf 14698569883) (lf 139104664527069)) (node (node (lf 18143888187405) (lf 136354877866086) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 738668409583337486) (lf 17114325167) (lf 17114325167)) (lf 141302345474209) (lf 3293455)) (node (node (lf 123708011454621) (lf 1071955128611618852) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 1153011673150914596) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593) (lf 3211601))) (node (node (node (lf 11074117765) (lf 900827139535339566) (lf 11074117765) (lf 11074117765)) (node (lf 855780697969049742) (lf 129752707727386) (lf 855780697969049742) (lf 855780697969049742)) (lf 9003002017000365523092) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 123155772080156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 15972810832) (lf 12953526453) (lf 12953526453)) (lf 12839492374438441811996) (lf 9445881521099734106334)) (node (node (lf 121506840682645) (lf 16577151002) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526449) (lf 6493992585651732906004) (lf 12953526449) (lf 12953526449)) (lf 128108474425541) (lf 3326235)) (node (node (lf 10773348927599102173218) (lf 1071964475467087940) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1925325) (lf 8707854091473201627184) (lf 1925325) (lf 1925325)) (lf 15906726115) (lf 3162463))) (node (node (node (lf 106507) (lf 13087801408) (lf 106507) (lf 106507)) (node (lf 434227) (lf 96768029491236) (lf 434227) (lf 434227)) (lf 16711950551) (lf 16712016057)) (node (node (lf 1261038683667218452) (lf 123156577386536) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953542837) (lf 140753461313646) (lf 12953542837) (lf 12953542837)) (lf 105784551419033653416149022) (lf 14167680482238421467232)) (node (node (lf 88521357582479) (lf 16577511494) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 8117288053041151606810) (lf 1614019) (lf 1614019)) (lf 9003074083391570215076) (lf 3473717)) (node (node (lf 15503581351) (lf 96766418878476) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 9445732885811436437596) (lf 7449747535) (lf 7449747535)) (lf 1957999) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 10994520702000933650442) (lf 122055320911886) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14430150867) (lf 2023651)) (node (node (lf 3288457229) (lf 1144037463741677664) (lf 3288457229) (lf 3288457229)) (node (lf 516135) (lf 107763951239216) (lf 516135) (lf 516135)) (lf 1794139) (lf 14020102025499227619436)) (node (node (lf 6862900449933387776138) (lf 136352864600136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592287) (lf 999876089398771724) (lf 4362592287) (lf 4362592287)) (lf 70925010329633) (lf 3416479)) (node (node (lf 35736342749209) (lf 891811141905858572) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768226848834) (lf 9445723845626832846880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 57731273498665) (lf 3162439))) (node (node (node (lf 1335443) (lf 878307490923020316) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 129752305074196) (lf 26941189349391) (lf 26941189349391)) (lf 14295916693) (lf 7852433461)) (node (node (lf 7748434236364146507923) (lf 8486204919017992585240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361316282518) (lf 140750642741316) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332555816989) (lf 9445872513900345131228)) (node (node (lf 88521223397525) (lf 139654620758136) (lf 88521223397525) (lf 88521223397525)) (node (lf 70922862534705) (lf 882783597659455502) (lf 70922862534705) (lf 70922862534705)) (lf 15772475619) (lf 3227925)) (node (node (lf 8265006124671624773784) (lf 108863664209962) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13490512069) (lf 107757508788266) (lf 13490512069) (lf 13490512069)) (lf 1117020816129425576) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1116999921649516590) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 10737762336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12618104419007622332438) (lf 2023655)) (node (node (lf 5838725143) (lf 136349911810076) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 129757136912476) (lf 12953526425) (lf 12953526425)) (lf 139103322218653) (lf 9408965512754617893054)) (node (node (lf 10537312397) (lf 16577232932) (lf 10537312397) (lf 10537312397)) (node (lf 17248559281) (lf 7305703368091958116372) (lf 17248559281) (lf 17248559281)) (lf 134706081112293) (lf 3326245)) (node (node (lf 12148088997) (lf 1071965574978715718) (lf 12148088997) (lf 12148088997)) (node (lf 1794243) (lf 1062957271447371844) (lf 1794243) (lf 1794243)) (lf 1126030764565946594) (lf 3318163))) (node (node (node (lf 1155211) (lf 1035937878545055816) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 120957285662756) (lf 1466531) (lf 1466531)) (lf 15101239497) (lf 8389615675)) (node (node (lf 10268893333) (lf 139649252048936) (lf 10268893333) (lf 10268893333)) (node (lf 1532061) (lf 6493920523659648335884) (lf 1532061) (lf 1532061)) (lf 140202833862871) (lf 141304358969569)) (node (node (lf 122608365609119) (lf 2023504) (lf 122608365609119) (lf 122608365609119)) (node (lf 1613893) (lf 7305703371390492999706) (lf 1613893) (lf 1613893)) (lf 131407277777123) (lf 3408183)) (node (node (lf 10920940892388331929636) (lf 120955675049996) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5302181903) (lf 13503584176538181550126) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 1450149) (lf 140747018862606) (lf 1450149) (lf 1450149)) (lf 14430134419) (lf 2056371)) (node (node (lf 5436219407) (lf 1144039662764933220) (lf 5436219407) (lf 5436219407)) (node (lf 1564857) (lf 122057602613296) (lf 1564857) (lf 1564857)) (lf 104576584825608357357961242) (lf 139105067180253)) (node (node (lf 8043618172539877081226) (lf 139652204838996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 8117450174931155845132) (lf 8523341871) (lf 8523341871)) (lf 70925010214945) (lf 3178765)) (node (node (lf 4362346525) (lf 1112496869630050318) (lf 4362346525) (lf 4362346525)) (node (lf 127008023060679) (lf 90165322530852) (lf 127008023060679) (lf 127008023060679)) (lf 66527500509225) (lf 3490121))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 10335109146) (lf 61026049810447) (lf 61026049810447)) (lf 14832804037) (lf 16712114357)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 127556637229126) (lf 3825639449) (lf 3825639449)) (lf 68725987057749) (lf 141304358985967)) (node (node (lf 86322065875085) (lf 9396215820) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 7231817312605183361044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 57731139264581) (lf 3408153)) (node (node (lf 1335331) (lf 130853897093162) (lf 1335331) (lf 1335331)) (node (lf 127556839325892) (lf 7305793455477668479024) (lf 127556839325892) (lf 127556839325892)) (lf 1117020815994978472) (lf 3490135))) (node (node (node (lf 4764917767) (lf 1135014320561684532) (lf 4764917767) (lf 4764917767)) (node (lf 4362477615) (lf 10738073632) (lf 4362477615) (lf 4362477615)) (lf 14967038103) (lf 13872528070710259515448)) (node (node (lf 10671546515) (lf 92369580261406) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 129757271130206) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9298167940976811278492) (lf 70927023841345)) (node (node (lf 1302559) (lf 12013928496) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 990873288056635412) (lf 141300197695649) (lf 141300197695649)) (lf 128108474179749) (lf 3244331)) (node (node (lf 1368103) (lf 135805658841168) (lf 1368103) (lf 1368103)) (node (lf 14832738501) (lf 1071965570347958342) (lf 14832738501) (lf 14832738501)) (lf 200118431989860) (lf 3309929))) (node (node (node (lf 1206980094170578948) (lf 1008922877850550356) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11363716797751741530148) (lf 130852890460196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 14295834777) (lf 16980599019)) (node (node (lf 12416393365) (lf 139650057355316) (lf 12416393365) (lf 12416393365)) (node (lf 12953493661) (lf 9445399575458545303564) (lf 12953493661) (lf 12953493661)) (lf 9371954918371161194702) (lf 1157564759124410592)) (node (node (lf 122606218076303) (lf 16577708126) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 990876586591518746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 128108608413863) (lf 3440955)) (node (node (lf 128104447402149) (lf 130851279847436) (lf 128104447402149) (lf 128104447402149)) (lf 14966972615) (lf 140203773255855) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 878294296514854936) (lf 1204357) (lf 1204357)) (node (lf 1941681) (lf 9932455956) (lf 1941681) (lf 1941681)) (lf 46734814781461) (lf 8389599349)) (node (node (lf 5436219425) (lf 16644595832) (lf 5436219425) (lf 5436219425)) (node (lf 1564851) (lf 140749300564016) (lf 1564851) (lf 1564851)) (lf 14832853147) (lf 17249050869)) (node (node (lf 51129505521691) (lf 138553498501216) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325103) (lf 9445723834631716569100) (lf 12819325103) (lf 12819325103)) (lf 15101321377) (lf 3293453)) (node (node (lf 123705863954589) (lf 882803943590625306) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466154191170060422) (lf 8781532974780047196196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608659657) (lf 3260747))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (node (lf 131404458762415) (lf 10335420442) (lf 131404458762415) (lf 131404458762415)) (lf 14295802005) (lf 16443547861)) (node (node (lf 6641530511650192507012) (lf 9297915703657241051164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 14764703824) (lf 8120705081) (lf 8120705081)) (lf 12839492374438441861204) (lf 141304358887615)) (node (node (lf 121506572230797) (lf 9530433550) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575585) (lf 9445426601454356086804) (lf 12953575585) (lf 12953575585)) (lf 57731139018789) (lf 3162395)) (node (node (lf 15235063971) (lf 1112497972765573188) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519692063621130) (lf 8781532981377116962864) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8255283307) (lf 3244381))) (node (node (node (lf 13355835527) (lf 900827140743299136) (lf 13355835527) (lf 13355835527)) (node (lf 12953460911) (lf 129753110380576) (lf 12953460911) (lf 12953460911)) (lf 14430150857) (lf 16712114409)) (node (node (lf 7895918115861830975622) (lf 8412616109902717845544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909034) (lf 130857453863016) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69825498701915) (lf 70926889590881)) (node (node (lf 88521357615255) (lf 16577495108) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 8560280123490093989908) (lf 565315) (lf 565315)) (lf 9003074085041039229124) (lf 3309873)) (node (node (lf 15503532199) (lf 84671790792716) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 1153042459476590672) (lf 14832738445) (lf 14832738445)) (lf 139104127639781) (lf 3260781))) (node (node (node (lf 81605370723245044522893318) (lf 14362894422) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622741) (lf 13288128554) (lf 12416622741) (lf 12416622741)) (lf 16711950489) (lf 17114816699)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482909) (lf 693631313797922828) (lf 1482909) (lf 1482909)) (lf 9371954918370892693662) (lf 1157564758855778496)) (node (node (lf 7010483411371519295630) (lf 16577822828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172896167502018) (lf 8191147090228696973344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266394310) (lf 3522881)) (node (node (lf 128105521160357) (lf 87970459942926) (lf 128105521160357) (lf 128105521160357)) (lf 14966972559) (lf 1144045712696787118) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p27751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c66d408780e2149461880f508760d4c0d68ca700ba08e40438d2f87820f2c269434180e2058430481b1004a02ac1a0835301061fbe11c82ae8f9f1f3c3f74d2d8a8e154c30e4d2b87ae0d9c21b83869a53019c2e08ca49a4f1acc2f64cab87fe126428d8caa9a4b100412085fc9a470d0411f8264999f01bc1ef8cce9a4316ec2f64d1f86ee347661285d6985b0f5c0378c2c9a370d9c1eb8437009e0e023fbc2930c061fdc3b74d1983fe0aba68bc07100ba090c0434be182e20aba5eac49b0c391e065ea83eb07da2f823b9c2930f021dca68ac66109191d0640787409a2716dc2da852d0b0d33fe03884a502ee33fa38cc80f0e3134460e882069a1f0d9c027838299a701cc6694d0d90c621b436c88688f831f043f6878899ff33fc0884cf98cfa1b2a3a9ccf90ea5342e35f82450bfd342628a84c29a0f050c07a81ac9a0b103c30e4cf78a3a33da681c045026e029c0634d018ad616ba67fc02501090546037815099fb130467dc7bd0f4d1f6e3ed880f0f4d33d61eb8cf48e5b203c3964cf586ce1344221843119e91cbe3fe872e8e7f1cfc67cc80d0f0533de33086f69933126464c4cf587aa2f662e685cb0c390226038808897af0a041574bd58f5e2f5c1f88bd48f5f0f9c1f28bd88e6f1cdc3d74cf380620f52661c521198533c636284fc99df1af42ff4c2f87ae30ba676c3d519d70db430e4ce98a0e130a673c2730399339622280c099c70c9c1244ce18502031266fccb50365337660e87d88e431de43904cdb886e134a3dec80f0f7933660388cd10036021266bc49909f9335603980a70c11334e05384a5022133461ef8071199f052c03c4ccd8ca219342804ccb8ca2193427b4cc98542186c2c04c5f8c9a199462f4cc7878e0f042b985fc998b05340da47438fda1d0a141c28303a9330e35e84fc99831a5434f861c997f19942454cbd81ea32ee21f80c0997319843804cb78fc21f0a65ac34506ae0aba659c27104de00d2658cbfb0bb132be2b983b1073932b634285d88ebf1f3c3af4cab82da13e2654c04d07ae11141c04ca782ce05ac1574ca5807201dc5fd85d68fc31f3c3f044ff809e0e1227dc4ff079613ea651c3cd07a613e262dc64d0646316a365c64d0d95328616a820a993f03d40da4c9d8a4a135a64dc29b052e062264cc51b09ad1e8e3d183be992f1e143d34c95901e1f6a40cc5e504550b8613482e0902f206440b4c93892a05740824785901e1e12648c10517fe1c5a647c7210ef21e3240ac7c7101a1e923bfc77f0f0220523b2c8050ec9323605a8278991727a40488a06966f049459b4c8983be160a643c02b003a03d40604c7d863231f2642cb4315e2047459b4c838a8a1872640cc6904f131fe05980e581ca09e263ec1dd04c2091a63dc64b0b5219a262ac64b18a931e6215861c98ef03d405f47b5864e17f2387c6430c46113432c870f0f691dae4bc82ae8e271c4c3b5427984ce09e2637c64d0cea1b1a636c12d024229023bacc6f01cd1c3e40c87fe85bf1c3c3ba82de98d70b0c3218c6c8fe731ac0f947518fe61d4263ac2c703a931ce3be8803900a200a638c0e918df1c444044c6d83e61964635c7510fe6201a634c7631001312e04d8c4a82ff0ca40bf41858876031a0c0c181054e061257cc12315f1319e52e8a11011a27ca632c7130efd318e0488a2698af315c0744739900a1ce2630c64b0c66317414c86688feb192c31b82cb0cd1039663080e48e6f204c39b47158e2a1fd43014735986e1cd2630c7630e6d317e14c82970d92184c2c04c5d8a5a160a3b1c8130ec5316e33f86ca8edb1c543b6829298b30ccc62bc739100a1df262ac6310cd1314e55883a715852cd60958b3498a3298404d89f68e770b040f980e90ea21fcc39d4c4f8cea1872626c575055d312e04889fe968b2a4c54883a5151d1cf6092811d16891c46388873c989329b41d28a68988f09b4326867f0c390a1e1358286988b2ef43458bba988319bc16fc26905bd30f6038806f187a311404e8c40988b01c40378a05188702444f34c41812e276a61fc38d154130f6038806f141630ee4f6808f152530e62e085d8986f20643da4c358cea1b22619c091141109364f689e9074a27aa125c24b054a0932618c52501ea051c0da492d81721e24398c7ed0e61182624f81108ad3193c0f185310b01158e2b186090ad12406480892d0dae24ba617c147088a134a616c14b009201e2615c143185301bc0228078984f0d541a182ae8faf11541cd470b8e161f5a612c7dd0f0f1ff43c3415187be01140a8807897e701245f9439d86d20e72611c2cd05a606ca106c1df0b09081e1038299041930860388086983f079c2968580842301b41084c1d901a1d4a60dc53b0bad30662618c178e3a30563f687c098270d7c2a1837698230d7c2a1804306ed1d6e385875a981f17141ea4c0d8f161d363e7874c8eab203c3aa4bfd97fa1d52605c4a507a930262e182310421301e02181eb0a7e0722602c4b10bb51fde40987f68f1f20343c74c038b82175a600c753101a1c5a5fbc3290cea2fda391c80d0e452ffe406873e97fb203c3924bfb8fc21f3c38f474b8ffa1d2a5fcc53d0bad1136205844c97ef193427986ed0d952fd632781df055d2fce1ed838297e319342fa8bef83ce161a5f6c45b01aa12325f5c20103f20aba5f4c2b30669) (q (ReplayFast.packedGroup 6 0x4ec05381149c3f0e041c185471b3d38760508013018e09cc0e54e1b82b6386624a81049c2f148c2684ce181ee338270ac5c30421384e20080849c23016c02e82ae9a930fb46a44be182ea2f82707cdeb07a938360268e0b87b210fc1c04e0981ee03bc1574d3386d234ca703c063055d381605180b89c07114420c4c0b80e6302a700c1dd04912fa61fc8be89bff141c25f4dfd8aa22fca6fdc57704911fde3ad870885b70b6c16e87f69bf315cc2d84d338b8a34ca6fbc577073d07160e280ba9beb05744064df38876030a6f8c52709ad34fe2008d3e9bdf0fb42b6838e9bdb323c1bb4deb8b92171c30e4de982ca04423f2c0a302421f926f3c685097d35962e181b91ac9339e20d837119ce030a6f2cbd50c3a17241ea4de38b861dba6f0c5c30f31377e29a83769bbb1e643e44ddb86ce0f641ea4dd98a4a374a65dc04d197537561ec8dd49baf06fc2b885329bab156c68740c988920e42061c0c9003e030a6e9c05f07f6204c6108239194e0d4c6e8c0f90369177e1ec854b0ab20df45ea84d90bbe0f526e7ccc3048233240b58167194e2fac1a982649b9b05846b34dcb87ba153c2a28bd509ae134c34b8c789b9304846c64cbd809a32f26e3c7c909cd37161fd8c209b870e9c6dd4dc1801a0e4a6dfc3dd1b7b1a842f24dbb8a7e0dda6dcc42106e936de3308db58a521c026d9c04f0ab60e1a6d8c5291b5f1c0437f867f8cea1b3a191c3230cfe1b3a641c54f190536b629685809b57329c042808900b608f41574da9810a016c1574da7887e0e1a6d2c743077d368e1ff84fc9b4317242e38d9f885a10f430e4d9d892213026cdc78f0f05366620d80b89b0f361c6c84d978a8606e42ed8cdd0421104e20980ae8e1b1c343c64d958d7a13da6c9c7e10e1134562948d149b23028c09181049b1f150c051835f00d617040dc83bf0f461e6c3a1874f0f0e04140e580b706f1036e06b80db00693636051810497fb01fc5fe82109b1714a40d64d898d1617726c3c73f1ab136160dc82109b0715cc1cc4d818f06124c3b74c0b87fa302a6bfc63f0ac135f634585d89af711541cc4d798b8206e438687a29aef1e8c3ae870d0422014c11680829ae335c41084d758f7613026b9ccdd0bad35c63ae87a29adf0f6c02480789adb0ecc1ce4d6b87a617e2677c1bf19dd35a6294848a9acf04bc6a14d65846e08420dec1bd0069358e1ac82649ac304b46afc03900ed35760268386992704bc6494d5b8a9a157430e47f9894a1fe26acc42106f1355e319859d0a5a15826aacc650c05354e35e86fc9aa332543cc84b50bb134e60258d389a9f1f3c2f54d4b97fe124c6a581049a9b106c2604d4b802a1dba084c493014604226a4c56d0725351e3e787949a8b15ac35885e89a87029c0884d4187ae013422283869a7f09046104d0b97d6099267fc6cf0dfd33c624a880c81db03b407982ae99df15242b7853299870904657c401011107160e28702994b0fec02f808a9927029c0604c91893612742a6861c98bf17041178212981316ec11a85ec97db146c24c83fd09f92fa62b9839c903b017c3ce481387f6017c042481180ce3292407c65117d9203601c8c90900b100468547fd8cce317a3fdc3fd19dd1fe61fe8cc28fdb0ff467847e580d6324a39ec1210e791f5e1fb87d6841f01b4107421580da08521bac35f06e9084e03682128d6b01b4604437986be0de21b9c35f06e50dde1af8376889b192422646578c86195a32dc6430cb5195632186548cb3190c32c444f8c92113a322c6450d690e561b08394821701ac085410980d60422083c06b020d0e3e1b0838e87270d841c9410580d6041213bc26704ed09ee133827a80ff01a403f439186c20e423d7c30b17d101de03380768f031ebc3c047d387fe33fa3d7c3e30f5d1e761fc8cae8ef320143ce470d8ef21c323aec7790eb91d3e3bc874e8e8f1de43a347338ef21cca394c7790e511e6640787988f6f1f4c3db47b18fa61ec23cbc7d30f2d1f5640988108f8f1fb440e47058ffa1c123dcc7fd0fa91e4e3fe87928edf20343b74703901a1c0a3d0c80d0fc91e7e40687c68c071fec301479d8ff2180a24bc7b9092d0efe3cf83be8f371e741df47998f360efa3b8c7a1077d1dbe3cc83be85271dc414947078ede0a4a00cc70700311c3638680188e131c2400c47058e0a0062381c703003134de0988079078a0442644c64f191130d63268c3498f70b5463d44ff86ce13fa630c59d18c131763278c5c8c1301cc3044c1f8c9e307a106c64f0419044e0398112821f01cc087411580e6045208bc073022d0e861b483a087330da41cc408380e2020a045c07101151b1e32686c68d9f193436746c98c9a1b22088c073022110661b584188cd3192c334438186ce0e02366c64d0d9902be13880ae8b07193c2c14bef8c9e2fba2c3c64f0b0d15fe327857e8b03193c2c045858c9e16121cfc369073d0e6e1b4839a8a670db4299437f86ce0dfa1c3c367070d0e161b3838487070d9c1c141c184de0702042c071010901e6037807888b7194422d4d1786ce34da664c4011a2d18463088cc899530d9c6544bf386ce2fca69ec5ed09d234ee3f587cb8fda1f2a648c0670242028c64880769a730abc0798281017d34de02783d7088615741c34d358a4a336a699c3f907a92f5624e8bd49a630da41d78ca899b7) (ReplayFast.packedGroup 6 0x31a47254ec1814e043a0dec36900c606f22fbc45709f117ce2f985f707a91a3e336868f1d8119be33786909f070b0c32a4ebf8bce191262bc0cb057a315c75f4f8188f202fa32bc6250cad3dfe3a687088eff18ac13c468f8efe1a3a7bec62504ed364e2e081b91b26175a7bdc09115013de619386cc8caf31cc32b4d79807e35e2672c6a509ad00ae00e802b19c93dde18084d898b308b413240e398b2038a69bc161026234dc03c80250782021269dc5ef1a7613927bac15509ad1ad60dc86b49ee7115427b4f718d5618727b7c05f00693db622c857d055d3bde1b48ef69ed7055c0444f6987f6017c409839b02ae11242734cd987fe05b466c4b83813e2e0a7aac05f0f5a3d543e783bd0bd135ee1fb8d7a9ecf115479b4f6580aa35227b1c2411b893a1674284089ec3009c2b4839c9ebf17ac3f8c75d0fe13d76296857e9eb7038428181b2998b0d346624f5980be2fa27abc13919a53ce62e18f389a7b02146108157045a34f27aac3fb0f5a1e943e7879f09d213940ab844901160e84116856b0bdd3d4e1f38db9192e3ac27a8c40100be15e41ce4cf380e612a41728cf29e9f17141ee8eb919f20f527a6c493023e04123edc7db0bad3d2e01e83749e930ed421b8f2c9e8f08f411c8e9b194e06ca7a2c6850ba93d0e04281b300b6017465a4f419d3606ca79fc1611025305e60b80769cff05b44094d0f86d20ebc3eb428d87ba39fa075c3b11a1d038e075828d01c5195e15c86569bef018c6fb4d698cc235a2703c0611c0d3cf61ed83809e770ca408b4ea5827e3a9279cc6b30bd13cde24c83f709ed3cd60248386901f203c2414f338816109a798c05f07f60e6a6c1c3f91b0533ce67981149e5f0f5c1c34eeb87de3baa796c3d706fd3cae0a980c29e5313cc19486cc9e4f356c792c04f070d061613582710309396e0368e5a9e4703440c44f21944e203451f4f1f828e111402680c69e3b25e41d5895c9e373c145514f19829a3c5e35284d49e2b07ac4744f138e861eaa788c53b07560dda574cb15012e2ba2787c74d1e1b1c7c03b45458a8a2f52768c6510c96121a621ced11877310c61d469d97aa1a7421c84d49e17281c04b8a8e9e1310e45ea46038e26180a783c05507de01fa782c3ab07522a82621c09718852cbe0478b2e9e0701041ba4e4b8c4a392a780c3d307963bfe327864d0bf13bf6030839c9df7012c05f439788b60e5c2464ef98b760f9c3b74ef780be1f5a77ac1250926041260bcc170981393e24883e50f31136e0368e4e872701541c944d589aa0f1426d4ef38d6613a2778c01f00f13bbe1698208996332c403b4eed826a1822775c05507213ba6252816509f136462498d909dcf14a41a881b48f8b1d1c3e24ee58e2e01da771c3750f821302770c3e118513b7e13f80be9dbb170410a4edb804a127c09f811505e2135a76cc1e70b013b5e2cb8c6a9dab129408941e1806a32cc0f082ae9da7032c0c880e88cef19dc33c83d49c1701341d78e0a9da3276c502809d14153b3e122816b01113b3624887709d970d9c1eb83d49d930f7c0a584d29d8f189432c42e18ce60b826e2c05f1b893b1633686449d8718a415e8c8c9d831b5c18883369d7f0c3c19b4ebd87ca102440a84e49d7719d43654ce9892233a275cc49907fa0f5234bcbd50d2e134273ec04f1cf91e6e1b0879a9d6f14142044eb58d662482759c3290d9d3ac628884089cff148c73f4eaf8d0a1342756c4d309b6123c3428eab8ede1f642ec4d438ea21d9a190c3211a853aa60b681b2810f051c0434341826a0d02753c1351d4b127c2694ea387a6134a750c65518e60cd274fc1371a853a7624f81149d3703e407882ae9b2b0ff46ca4e99877e305425f4e97825e05946a14e9582c206b2749c64b0b5d37a62528de88e0b019c0dc80770e0a1c6a748c3ff02da0212747c16d03613a36350852709ae0f4c2f24e8b845a0222744c35903693a1e2e485c7088610c430e4e858ede1e926bcc0a3092635e2741c5c10a7a175c73d874f8e9e1f8a3cdcd490b761e6a740c6bd09f539fe35084d09cfb156c6954e7b8372072273cc4090f261ea273bc3ff09f139d624987989ce7147c27c4e7182da330a6d1c16d1b45304e02187531825347e1af8d1e9cdf17142ff4e6d8cee173a669c17719a5353e6a787709cd708b41094e699bba139a733c43f076a0e02732c5bb1cb238da009c06b0b821e8c3a3875d0025303660681c89bc30fb46f04e638fde39860bd80849cbf1d043aa80138026041272ec4a30942390a72dc5c10bae39663f087709caf128c1ea4e558086150c1bc4e538b821dba3cdc7930f35394622c839a9c9f17043cc4e3d887e38f2108c5c10421004e00982109c9b0f7c09f8078898f1a2c28a84c69c970ae432a4d1f8a76347a724c3b317d1391e1b483b30fad386e0518e1a86430c8408a4db9808236e2722c4a9094e390e2a585590c39390660a83be8e4f1f3c3934dc78e82371a71fc4371c7b0ebc1c04e3b8aae075271cc3f10bd538de2a18dea9c6b14642684e338e4201da6f5c5bb0bad33b634b8deb19d935d62498e1b0a122ffc6ba4e318b82306a717c3f10edd1fbe04287ef184138b66f680769c57090c12282ae9c531c5c3c7871f0eb6352400686b49c4f05ec0be82ae8fdf0c943f74e2582ae02126cec5091b39388e1168c209c43))) (q (q (ReplayFast.packedGroup 6 0x41a62818408a0cf06e46064c1398264102832c1771025418e03584951bba139a830c2ff03a9417e29d903ea0bb124c77c502fa05e102282dc5bb20a541663c587e10bb9415e2e08c031a3a1f640038c1d042130362a18c0ca0ab150c81f5053808641462a18d1ca09f09ac13781d4978b144c5e2504d8ada2f5a824c6bd209136ee0218dbaa0971d047a650498a3a1bfa823c139022941161ff8c20a087242c2b68f5d121941062e08d84a01f14ec2e0900f000e347266acbe119a940fe2dd8d1ca01f38c466e8210a01b0f9428684089e570c7c1244bd78b86403a0bac2851e5505c6038813b19aa029c063817102ea2f5a7ffc3a512cd38861fd8ffe826f40347108137207b1e2c5628223207140ee0bb8088a07329b42a19031950240b63f08c029fb70ffc0bb8fdb022d40ae2ed83710989405e56190119c622a02806ce2113d9363608d8d8c9c430e94710902a9eef124c81c4e21a022388274fd00d14b9301e04f8948826f301c80b9031026e27b2624c5c11cf61d3c2ed438b846217b209bcac5026e2a4c1b78ab10446312472a841b205a2afc2108a27008a3a7c51f849300d6106c1b78c49029e2a042a1804306be170471b81b9158e3ddc2ed87d90fba1f843b7874b071638743844f778d0a1a2c67b8ac89d3f106c0bb84a51d3e289c2108abf0a323a92755c5bb1d5504de1b7835f044604dc5588c49158228fc2a183eb1502340e24a8e5a826f2a4c1b7835f1562312456080431caa150c1f5841b2076289c6818273026e2afc2488a8100da17040dc876f0e92072a09bcd03026e0f7c24f8f76a077106c2a1804308422afc1ef813f093e136434285dd0fb21f7460e874b150206e410882551cf540e608f84c0a06f01ac24a8e64a06b1af428e84fca04b17048124e6586be3992819c1410a463c5a818d017074a40aa817cef90f4940b628c83df093205542694cf78d7a33da68cc1f71a3140968129012a05703bc814c09f1521409e09f849f09b138de1188e36a04b33746c244e782b61254273502380d612546d28e1a80231d2c00881c8a043198437d501f814e04e477d501d893e044a734c4910a1239a280dc5231e113f860358fe0a0330fec02f839d0aee3e9a71bce1519ba38da80bd011180d405604f8a5ea027150c2eb501187f60e8c02f839d0aee3d647d3c8131f4e3712807c2310bd5402e62983ab074a2ada603d00b1c422b0c59d8b67152606e42e08c1b0e9e301a710c3ab1c42403604f8a98a017402c1d589f3044629ca805c9ed2013088c53650079e12134c3558bd49e13135c78484d49c43295c1d58a5c96cf2a041d58a8696772b141d58adc966b127c710473d8e7a2cd4093812d16cd2cd639e8b351675398602d8e60a00b124c09284c2a007009408b4dab9b560aac02e87eea003017c40981670fdd3ffe327865100be0e827fec16102253fee11e816b01053fe6249849114851cfe6dc873f1b212f961f383e517c93fde1f383e315752b6e282851115b53fd60b58bea9fe70f8c1f28ab4991f36e46478d60970b298c2888a5882f70f9c1f18b8481df0e9452a40df80b605ec22b80a501de037a5c8c5050a222e427f8c6ad09a93fbe29f81b9181938560dc8e149bcb0f746f24fed95963bdc5594feb825636727f4c3dd0bca0f4c2684fe787ce10227f2ca27147e386c5604fe387ca3f8624a876e874f0e8c56183a71dee2ac2717c4910b8638ba7efc27104da04525f3c50d0a2e2f9a7eec3ff02ee0212304c13502c218247edc025010932760a686ad07ba127c64e4f0f807a3c3c6034fd7814e04e47eb4fd9814e3f5e0258285018d3f561ff816d01113f4e30386130ac936a66538da89fa3014c7114fcf8ca203741574e938c9e3a4a7e6c14501da06aa7e5c7ad08113f261ee86ad029a3262693c3f11a4d3f1e2b686b312553c363ad8f0c841f30041074e1f9f261e92606c04318191a3e36b868e8e0b00ec3824d87876a387a6a5c0411b0d315e0358d4a831f063c62b4f3987e23ce276dc3df1db537d624a8df49d1b0f747464ecd87ca3b326f0c06d1bc13df61f38eb09aeb047c6ba4c69857231a26e1c0431b8535660208d589e330ae47be439387de0e4a763c5271e31399e0268e66862b0ae476342e1862a0b82767c4011d9d380e2508e029c7b013471e47f982ca1fe2084c1230211347668e83769e7b012479e4f3587b63cd2677c5cb19dd31ee3198c7a9f8b1f9c2f64fc38b8608527e0cc9706ed3efe24f813509ad093e18c824e9f7b12442734815902a13a27ddc34d03693b7e07b8ede8faf0da43eb47b58f6a17e27dcc0ed1dbd3ede24c8fb58a36134a7d9c55709fd335609d8cd49f6312747214e35893238d27d7c49f028213627d6cc9708113eae09982e302c6043a7d4c165094a04cc0884fa7864a09227d2c3a518213e8e08883cb01093e861f88d4e9f3f11541d98d829f3b017c7244bd7837a2f5a7cdc49109853e6602f8e4699d70dac6754e2580a6389270dc11b1c353e5e09b8cd29c0b046c7024f9580be343a7c9c36109220fac3b74f918bfa17ec19485cd09e61b2a6d3c04d1b4d3a5e2528e969f1f15447a44f8d893e04d469a4f8b8aa20e0a6d9c3d91b6538fe1eb8e3e9d4b0f7c7524c0d981a0dda7c4c049086e3cf27c3c45509093e162488e2e8c030ea46a445fb8c020f342fd4c699efa) (ReplayFast.packedGroup 6 0x34dc6c48ad30a0a124420f87a70f4a1e1426d8db912a6254451b8a1f1b523a6c7f08143201e0ef2569ccc91d9e10044b88973150629046d4806d0b820a6c7f187d90f4a30e420486850a06142c5698cb51971362669b835f044636245428acb1ff229c483ac5431cb536266648ecf080205b428f8e611faa08b4851907512a625445328e9b1822150c0d9878b196a1f846c48a8ca0eb0d7c8129075129a253c3d38e9b081206cc2888cb514f1428e541902514dd4286328864d09f5427e28f816d213b05240d648df880208341c4909d0036011c46f8c20a13b42646648ecf080208341f1838906be34dc61190579a06124420f87a70f0a136c6dc895312a22a1c50f8da91d3614ec0a18373201f106c60880c305022992681c35f159a2a0c520853b1a05308e1b783b7213a31d47ea8c2311bf08b446f4c7586be2b545428ff90a76396a611ccc91d9e10040b6851f1cc2308c4a989511d3606cc65a8a8d0a222422611cfd5045a3a44013851f02da33247678401201e415c4bd89790a6a36a474d8c2318e942765658acd15063f54116900ea13333247678401041a334400d8c21045a4264812909b92a2254c84b509999a2011c6648ecf080225344a790979b523a6c847509594e2409454248df86de0edc2b18207212a150c81288df03d62a1a84aca73201e29926f1cad5201e2a122c2c4e1072108361f1835f1bc608342c28ae321262b3c248841f0f4e3784544509399a2007c023844b14ea291c03584951512370e11888f18b8606e46b8458592fe25f42008ecf19923a6c6d48667211e2b3c28285850f4e10222c2cecf080225f44bf8cc91b521e146dc8a2f028616140ff82c914ea030c021841b06e916161a4827f05ad08366f1838906de2b741db8dc315c615b44868585041a079c470825511e1370e4bf897d08023b3c6648e9b1b52423c567841f0f4e1e146e19091844629d2847c525029642361a481b49bc70f8c1af8ad702da336428f8e91159e006c82f8ae307fe398402e8d37148e01ac249908d01ea28bc6dc8a891bc61e0a846c97f12fa06cc0d68cb502862b947a98a2ea0bf147c0b6897f12fa10047678cc91b523a6c80cc34903653d0611885c31a9d041608283ab1e820e8c82f901913e5422e24a906b8f321f9a82fc36f04993d061d1836f049a3d644f94f0389b61f22729c06d1ca531d663a81b29ddb15b42cd4eb7828e03026b6c0f50a83051429cc2850185137e1fd8d6c820b27d408289e30376414a082c9f5026e0d7c08289ef09be27742a0805f13d60f8c75b853913e13ade09b80f502da147c75ac1450359150674889f107ca14e6248841f02161e9a26fc935127236e43c187870f1e1ea420f89f107fe05b428f8e911cc239fc7ea805300ba27ac1f184090722144422489f909f632d41938f40883f0f9475b4105826e041407a81748217136c4f2410593ea24d449c813706be2774020906b13e20f94082802500ba112c4ef806b092a042c74d8ecf13ee3be43c187a51e06102420d850b1d8e27e2085c10500ba016c09b89dd008241ac4f88525126a24e40858ca7055e06cc7678345063a27dc4fc850b1d69042e09b89f513ba010483589f1020a009422589df092a01ac02f805d00b614941af810b13ee417c77c89f30f06107a225c1611dd9107e33381ff00823c0c1bb841b0a6a121c22d86190b0e16ba085c9f107ca27d41af84010c12277c08587831fc206ee2e089e48217009c00d804113ea3c441bb89f30a6a07fc13e81d4820b04dc4fa89dd008241ac4f883e50a4a0d7c08589f70b76041411689e500da06ec20d83750f161e0c3c387cf1df21ea42f682db89be10220ddc1bb010a0f041e58d2f09a204d434289df092a3aaa0ddc22d02ae05844ef89e500d612540098eab0232422a082c3e506be3084041815702c2277c035849501463f841df87830e863c0c082841b023234ba085c04120f227cc1f28935126624dc49c835f08023b3c6648f9d184218240428da913ca27ac11689df02ae0ac403685c1092a028c7f083bf20ae35c426d87830e86150429c800d03761e44781810b0722107c22582daa0f33c443c587e11c622792835c525126a24e41ff816d195612642fb84fd089211544f583e31d223f5400d802700a601741938391055e3a6c3c88c2303661e14163906aa07b1a943804f75828a0d2413f81b508de030a09bc1371eea40f483c508b8d0a1352843c5bb07da1dba840c5bb07da1e6281ed03d158a304480450799eea27b2836c31d0d9910be217908082eb10ec0ba4171809605c27bac13720da421c83c8f750446299c608878b0eb63714116904114f53dd683c8a51210e2a441f1822314ce30443c387a91eea403454b4f7598221e1c3d4908b0a32126453d83df18221e2c3f085430b82176c3428f74a1172a542898408a1131e943d38e4f1fc22a547268a38a10f41e454d50858afa0e82839c56b20e5420e0538182a10302a4701507f8cc216ba83ec1bf0a6538be0368e2ea0f711446ca5079813e297c1118a4d1822150c3c5902d149d174e2e984fca0bb01ac82e50778a0a296a656c7e1195941d664a806d0b82393c6be85d914e229e43428cf6a0e711541d050718b7617622e9c6b1045a17b21dec3bd0f0a1ef41b985d3097d41b683689e6a0df01ac7f1506d813e2782835cddf03a9)) (q (ReplayFast.packedGroup 6 0x1f3c68c4e1f8c72159a6cbc40f08b536263428c389aa309f416b4d1987ce37ea258c66120910e3e02283971b122a6c1c784b1153a16ec02f803d06be347c54c8f9909be2a5c2b58539902637140b0822d041a28e2258cf9d153200f478887870f521e343908d1f0772365c204438f872e01146c48a9b1522387c54c838f153a16ec1f1803d00ce0d7c68e854314ce12c47a5878b0f061e343c387e1210e1c843d485d9091e01dc2048685097604642818a9509aa135c21d83c1144218240908a38896316ec1f18067083614e403b8cb10e2e1c6434290870f4e12c42048a950a06340a29cc41b00ce046468c87a70812140c25c8a951a5e182451c8121144203d429c4d19823232546a885d9152a1a1456dc52509a90e3e76789570802256c6648da91d360f8c01e8adb1e9630441bb841b14ce14d41c74adb8f1a1e1c39087a900ee102408c8e370a0606b40da8a9502da0d5c56d438f9d9e256c4ab8401199236a414d8d190cce3a6c1f1803d1e0601dc38b87190f1e1e9c2048503090e11241c8838f00a615ac748907f152e142c54f4f03823238dc54a8c8f024a28847ec8a389c6f0464292908c9c3f0e5c54883e3008a362454d803d06de162429d8f11076e1e343c387210f5210246cb90431539365e4ab895b08023b3c6648e9b1b52140c03b8119211936261cb80451a97026c5284d03829a13521cbc09d008904de333848a808b011409b8a92841b01ac24a8fa0826f0e5c09b820d008a340a569c05f15a5340e5638a811c6e4022569c3fb073a237e6e281e71f4d04de09b820d1846011451f8045026e08345628cc91d9e10046818d8900363a4404281571a96100409b820d1b12006c610822d1a06011456285250296237c56985430b82365c81686850f1613546f1c41b1ca9362609b820d19a2340c0228ac519923b3c2008d89010a022402d822d14da2a044b7896b157e17046cb8e9b077a1a2c5644d89826e08346688d03008a2b146648ecf0802055c0b68d4b829229b4560896f12d640e455f80430a8612546d48e9b0f160de46a5841b144e34de13f80c29a07088c1064cab8782135a611cc231a6d2f961f88fe096771ac4294835120412b4e4d989b115a5237e4d289a315a50e5e0228ac485070ffc0b6808a841b01144f6410580ba016c013851f02da33bc2008cab0932114427e87ed0d860abc68c861d0aaa0a0a022c137020a083468183a50746237c00d8021008e01146118e9117ca0e5c70f8ab5157628f481b8a6a872f340c5f28e91074a0e8c1af807115c6291c59d8ab912fa25fc5178ad700d6125426f85770ae20fec4098dc5073615ac653815702ce08b422980f90cce353c2dc8397159e1414264c5850f8a36421cbc3df0a4a052c78483d509920e5a46fcd03074a0e8c69b8cd117ca378c6c488df00be387e1fd88131b8a0e740b581e7049137ee2dd85ea91bf2acc55d8a3d1ff201ac73288de9bc7340c1d28b3b1572017c4098dc509be05ac6fd4d0387560e9468184010746378c00d8047184208b470f902514d63e745394e1f96ce3e7453f4de39a6e33446f18e1f1ff23e8c1f28cd11c3e14141af8f03201e29fa65bccb70bb9403e1af8e5b0a86237a781cf9d1ed23c0c5434fa3956a3e7456a4e1f959a3e745594de399923b3c0b68e7f0a3e259c4b18e9b2139340e59d8f9d1571337e6dc87c10b0931d60ab88129847006c00f816102623e8a569ccc91d9e100484b45858926108409184c0877b14a466f420d826e041410683bd15362f9454e85bb0b0a00dc023905114cd16161af8d3719a228e454a905d0f061e946dc8409083e28842818a9701ea050c0b681ac877b10047678cc91536256c4ab8e9b1b52423c54a83bd003601140428a2102ae058439f8a38877b3b3c6648a7b1a6e28e4035895712b63a6c1af85c1213e2a5c1f2850521121022106c20d077a2b4c2c24be587ce0f947fb8e7f15b12b4e5f2801b006e011c85385c120a6347c5358a731b8a2b4c7d34be586be34dc6688d8917ca3fe461183e52131308e80783e715b12f965658ab317ca017c6e28fa71a062b4e0f384de8b0b0d7c55c8ae31cfe0f9c56b9093159e107c3d28e2f15110ef6106858508020d7c1de801f003600dc0238e91184208b484a83e515a60f946648ecf0802429484d43bd841a16141de83b907ca414c46f8f9d1cfe37141168de291bf088c53543bd99a234dc106858519923b3c200835f077a237c82b8c751595237e106858519a20ef469b84dd1cfe308a2c2ccc91d9e10044be897f1572417c6d48e9b1f3a2b5c8478add159e107c3d387851b764242106c20d11be0f8c2c2801f003600dc0238e912146429c03685c120a642945378e1f083d42961ef85250296112c85250a79516416c53250a586be01b42e08ead20a6106c51a83751fc21e0a851d09515b208c4542458587c60d7c69b8cd11b12403c2c284912133107c3d387a509b62a2c82e8a368b0b0f8c5688a83148216ec118806d092a3f843b88d7121021e943e7800d0f2210242c28d20a01f0d7c56c8a43150a2b2c2dd823100d6124c82e8d710f061e947558007081212dc1ba4d8982da147c7488fd500ba092418c81490361237e84c8401041a0f8c1af88df077a006c0238e91184208b484a8ad3a146124420f87a70f0a136c6088a64877b3324767840106be) (ReplayFast.packedGroup 6 0x1c8c84983a306ee17441b7835f0ae63e7c72483f91b063bf401280630ca22e5c0f48201141625ac5408ac1055e170473d83f3047e1ed43a48fe10bf60f4c51f8c5b02292e5e6c186511c92018c1fc85731dfa37e469185b50cce197c81c82ae964f29b4391c723012240747184723812238c41d28101007a019c1af8a011412150c7cf8a03141e17041f285d70fb21f743f08c1d1fc61e1c766904113fa0de4506822d026a106c2928cc71d59040610b9091158e42441bb803d06be425408085bb1502282c6b98d64820316ec0338b27174e2e5c1fa82370bae1f643f18723183a1e843b787210422084c6938077001a0b640808ba3023201fc5b581571da9425684890938a8629b2848d08f007a019c1af90890a8637ac3ec87dd0fc63be43a587870e420de403b80910966280c50681b9069a30c40e580b713f5423e0488a14a11302445004da5877e305426247e580ce12546d287e48657058c19544f982de13e283fc68b0b76019c1af850709223e1474c87d906e241fa6c0cd811b711dae4bd876aa107051c790507f8b76175282fc64d0bf541662a1853b14e5405e2928d029c63405c10b809114da2a040dc8e3103d2303262cc54318221e2c3a6875b2082316473d5017842e00f45008543202e347281ec54320b230426fcc3b31bf1405e2e08a029c6330443c5875b208208b41a682649b37366c1c94c9f8c96193437f4377a02e38c410b837718a60d645618c9f158e417c83f4c9f8b76327a1bbc529007a14e41bb878d0e4201dc08c8359036a40f455f812d01ea289a81ec03d0a720ddc3c6872100ee04641ac8f17836a1a9481e4c9f8a7614a401e8c1b0fba1f8c64f87870e423c5c55f507f957e323c294853b1836327e01e87dd0fc61e1c3908d5900ee327c5134f1786f201dc20d81191e2d417e29483a312de25ac1ac86a51edb0fe438086fd0cca1afc703839b1eda0e72821d043036940f681e84d4a0af381c3eb504381a206c281ec4790e0140de07a81450369327e08c8c9e9c630244718501d87562842718d017203a1e2c3f08a111c62280a80ec03d1e22284280bc217206e40f4294901720ae0e8c56383f50b7629b480e8abf2086395420d8ec6a03b150c01e835f096a356472a8a270836198480e44b580ce1e2c3c1878d0fc21dbc39085db096a01da821c78b0eb6410a82bd01714da30443c5875b158e410e6b28a80a02f0d642e8836f20860e8c4b7896b0a52198480486ff03f21afc5f58e9b091603740d9500f87f215cc80b8efd201e2faa821c03d14da150c608878b0e9a1d6c54085c11b0a39ec11681e91ac540f65059037812240da804c5290cc2402438050398c36159a81bd0370746085c1ac85d1007a0dbc50085430a5219843808685201207a46248a02a06f024481b81e9042e280460681b9140540de10b835901222804608878b04ca1d6c1169041140540b63308daea043149c1ac86612079407e22a83f709f1402680486390b6d407607a848ca02f0fe42b98be90b6a3bf40318663055e403e11f86bf0bf540262db85b50a5a159a62cc1e918b13ff608c81b098f310e463c4fd980be0e6a684c68b1a113e6e33085b69bdb0a1480f46c18d821bfa6c5c0770a6a37b2680c12117ca3b922d9c56b0b6532ae2848f9a871f198c68041758ae617ea022c1531e2d004e1c78a93071e0114033835f0026017c1fd8f031cfe204c6e28ac5158205841168a3f2012125407a81750b760fc45f287990fb21f9c6c541759b8a08b401e8cab0fb21f8c60e8721150201dc820812514da05d455f4fa78a521bf2740c6610a521bfa71cc135203906be1a88133035d362e60d805f1586137c7cc856b1c722b02052c0a5210532ae5638f9d202d17662b584de80270e3c022803d00ce0d7c74080131e062ac456385bb1d6e1f6438b85d900ee1a1408c8cab144e03d47908abf024a35f451f8ac902c2362a790c52508761352655c1191ac2048455f8a3f0a4a182424f8caa9d6f0fb42dd87a1210e123c2e98ac11f0a2f9455f8a3f0a4a0584304813502260f0426b82eb85d606c22e9c3ff02da147c2e98fd49a73051c26a4013808a3a041c7806708023e9c0098ecf199225bc4b58e9b1b5229b4558835f20722a043c585c1182239541d18c530836199c24685250a3e2afc560849107d61dc2140c0f50a4a051c26a81af05f2030a040c135093e3ff2009cfa708023a041c7804506be02047678cc9150225ac4b78da905020a6c5588013004a051469c401381ea3a440428c211582055c0b0822d07d628fc24a801302320494061843b157d365e33382d6820b03d421d8eb681033e9c20080451d020e3c7678cc912de25ac5138da91d360a6c8048d9701020ef45648105191f1704540410585362ac44b5896f007a323c1d18c530cce041455f8ba5825a1a2c6584105803614940828ba49b2f3f547908088991f009401e835f191e347c55f8ac308963f646cb8a3ea0133a440428f219582055c0b08f21092a28fa7ecc96b12de006c012844b020a28fc7d08ac09f4f01141c78f0299c3012c6704fa187d63f82781c09914ad3a061c78ac49b2f04847724ba5891a365c24541bf86da06fc01a45398a8614ec5d243978a3a3a021c7c04506be0e3c1d183ab074a0e5c5488a9b1532017c1fd839d0fae3e742b58a97153a16ec29c8d4a9c6f)))) (q (q (ReplayFast.packedGroup 6 0x83408081fb1b8a08f41ac85290cc21c043428265040207e40fe83a30ba200f41b783a513ae258c2dd860f1ffa32c211ecac9074a2af20fdc723020208f41208239041a0ee433183a312160e9c62983fb1c42204c02f839d02ce18442c082af1d36184c1a981fb0d9e2b2429486651ba61bec18182d68cc71c8c080823d048208e4116820d07460ee4331835912160e9c629852907f63884409805f073a059c30882af0cca36ba391c21704ba08341d185d106de1c8c1ac90088e4708b41dc8663951a409453c45398fb2175a259c161022d0e3e09981aa841b0e3c080872304190e3e080820d04823324661803d071e0d646b181fd040214e44a88c5912990e3e080820d080209047ea8ecf077226cc2e686cb0bf6193c4c28dce841b00f4106838f1516170468f8ade871f08341dc838f096607f46b18ae68a731d4c653438f841a0ee4080823d09662b9c1ac86630a72260c4c08101041a0ee41c78ae6896708341dc803d15162b9c1ac8c5914ed08364928217020208344d1835904ca07a40fc82010a52327c25981b1060a32e2259cca70966419c4a6460f82d6059c6538bf50c0a183c32585670b59268e1dc803d20aa29e2106c20d124b085c2dd803d20b23472106c21704191d4e2948c9e8cc70d640fe803d1d2205b4290801b0362174c08c8d8b209d14e63318db0841b08b41068539096508361dc8a790202097c12e820d047a00f481f8535129a174c33085af17de14a43098cfe871f0d642948f46841b040411e8239045a16ec1dc803d06be39fc710881302c2059c259853914f2097481f8a710a6a253451a82af071e083229ccc110ea63852259c03d20aa29921dcc92507460ee425986d102020e9c5608c5307f6204c6e2805f073a05ac1208c1f0d9a268c10b85389347248c3598ac6924b12cc49281010e4709046e282170e4525e629d8c8f1a391c8e1b78722924b12cc1dc8217007a14e481f8ac6877312cc08083b912170e941d583a306de0d7c78e8ab716ce174c1fd88131b8a017c1ce85c115aa058411682410ad629141068ade8773085c259810106de0ee41208dc50e470edc4d143b9896617441b7856312f200f44928d1d12160ee42e08723076d25e62598101007a0d7c2dd83e71a3e348c4bc897b159a174c292808715aa0d045168d011489268e2e8836f0ac6416448547238966040473f803d150e2a147888c97172d12ce08084b30e462b1c4b5896f1b9d1c8e25989a50746162408083a513461c8c1f289d707f63e7471088131b8a3f644e6898102d608e47e781fd1d360d4c3338d5093af0e9455d8fff12c6373a4e6c10100ce0d7c7ce88131b8a2a2c53b8161045a17040dc8a49092a35c24d1c51f13ad1c8e7d18ad88967085c2dd89a5020200f4033835f096629bc56087231346150c2eb87d90f422f94693822d1b8a3adc4e689cb16e62de45e94a6f92d6174e7ea823d0a3e05b48508e9100ba0ffc5ac44b38b76040401e83a509661c8c2e987d90e2e37ac03b8543023229ac4a7894d1bb229ba2e9c3a506be1e845f28d27045a37147ff8ab312c62de451e44b387ce0e942dd83a3020200f4033835f17463fb4345907119621f643ee87a11df21e1c24784b30ba639545384ba3874a040429289d712ea25dc55a814d1ba5275e1d28e911f320ffc7ea8e6100ba3ffc4b1823d055e3a6c4eb49a5842e26925bcc52506812d6674d8da913af0d4c75449a5934a1a2c81e8101134a339c5d48a76934b1b44080803d134a10044d985b920a226945d48100934b26945d38ba3020200f43c08a7718221e343c387210f5201dc56c8b9717ba27544eb8525010e0d045ac812116f12e9e080816d1faa330c1168a8b182629da4d2cba3020200f41af85e70b762e9c3c0903f0a8629c44d18b97129e29bc4a687a50a4a0d045f28a3493472e844d189a50a4a021c1a08b491a022daa5d3c101007a3a440b6851f07fe3f5402e90a1047a40fc2a18ba706a625346d44ba78366253474d4ba382023e745d38a8b0b822e8a691c68b007a019c1af85bb20e232c43ec87dd0ede1e1c259837499cf1a2c01e806706be16ec81f90710a8632c43ec87e1023204947c287ad14e23df43e98b6a936709047ea8ecf1dfe339c2ff49b1936626c46e74ce79b9e185c3654cc7934a268c6e74ba9929e25346e74ba7807a40fc2a185bb0da204041af8e7f102637145328a7102c205ac116825f07e21acc3668d27120a1f9c3e78c9509b61eb483884950dc610245b54ba3807a34742a18a76972f142c2044b2782ca407a492c5430a762ea23a4c3f30edd1c8e1f8907e8e371a2c8384101842e04021bbc5731c920fe46c18df90b6a114c2aa866717b21d22080c72306ee2b240808723158629b429c85d106de158c71883770e3639543c587e120211c6e561803d08362e5c2ee87dd0fc61d2c390807702321c6c51380b7039606e4540471b883603d40618ce70fea165c180892482031c8c1bb8ac90e46424c59381010e3e1c6c3c38e5508361f8454085c10bb62e5e342868b202e2afa3a4c7b51c0d040659381010e46424c01e80770e92282c55883ef00aa2e5c0f4803d1502312473d86850d161d3455f878b1bc6405a5cbc1191a4625ac4b7834d172e099411d8e9a972f0d3413281ab150208b40ab85c103722ff23a4c03d00ee04645938e310202) (q (ReplayFast.packedGroup 6 0x38bc4f84efd8b8601b41b08de11c9e124c4f88f5713bd3bb610f89f48207040c10f8eec8a8b153c2a24eed9dda026c4fa4eed8712085c776809b13d2416c4f14ef3874a0ee2776c09b0499040e10b81029d6f0f6c73346a780e20ffc3534eaf809a10fc1da83848bbf0f641b381530d5a32a42228d410bbe0f2c26c455b8ab60f646d34ea9850a054c65484451a820f5c061854d08fa401a752c14119db0ed465446a789321464665849907ba10ec2178e350d4e33b273bce4f1cd71e9c20f4e6388363a92730c2d9183a39aa0a0c21d02812de621b83b51e7902b60568b789c7316ec1b087171c723e141ff8ac09c7316ec2b683ed06c21c7c38b87cf0f1e421c7c285eb1a92124c560822d00a628fc0bb808a9a57013c6954e318a6a34a45404141842e0502701c3ff1cc537e625281771ced378e0568e028bab0f5c68b804f1e5e14d42a685d517aa3aba6ecc5571e91348e2ab83b50b6d0506691814106de040c6ec8141074a087c82d89f49bb3026c0a083a51b170ee46bcc21f14bd05060a08d2394da293404d89e2921714d47a245b1876a16c23e3c49b1f6103ee33085ac81ab2f54291866109a21234241869301aa187407d8e03052e0b3c6d745019fce1e9c3d687a50f9e1e3c6f7844913ca0fb41b085c31bc238bc2f4848f092627c435889df07fe05dc28041419a4635e410f8141121627844ee89f513de04a428983ed1b1610243d387ad192a37ac29e89f3076a1f1a6c5c5130b760fb41b083a3075227cc3e387c31bb227c41ff8de313f21c6c68487d9091e124c60e8d8b13bd378e1a786610a3a231c18287009bb33b3403689e48f8f16ec3f087cf20e237ac38d86850a6a27e41a786610f8e1be2485cdc90076019c1b085bb0136286c52c812d1ac22e946588bdb0e2e298c3428a5d1f0a0d3c3308a5b0a3a1c020a0c90b13c227744fa836107da0f5c2dd84371bbe05046ec4ddf9c6a3ebc4f8902313bd376634286a520e227e43f085171f95050621b893512720f5c1d183a91e5a0e044f985350aa6151c00f8deb17aa1f645ff81411c6a380c5e9414193e2386c4ef81411f5e371e17881149b1705dc6c589e49217372421b806707ae0fb41b085bb1216046475685190a46371c1b085bb07ae019c1f681191d5a140c093812114b6298c51986b31f5e1a1483887d90fc21e7c3d087ad1a4e17a4204822d071a0e8c275838102ae006c041490b807601dc38f87e11bd614d429e8f491215372604d8a5e9b8f026c50d4d799a4635e43744dc187b20ed42a8837e9af3295c4f68a27024e019c1b089b10e2e421c6e08d7917b60ed45614dc1891e289c4f68a5713621c7c3ad87170b76019c55f8f851b63124c5608a3f07fe05dc5408d8b8372410476e822d05b2400c0454d79944e295c2dd8127086e3cb46a2c5351021348e5518a5319cf026c4f447c79a8a16b225aca8100ce0fb41b085c300ee1c7c38b875b0ede3034247849305b212d451f410382061ba610f8ac48207040c53644b5814e411a081caa319ce295c10e8543008616ec1f6836113da019c0818abf025612d403b8e550e3e1c5c3f08c05210d040e1dc8a8108761ba4033804306c21f1c51f811d00ee1c5c60e90871c2a3f4408147c78a8616ec59a82d91ae63032374c38907820f2c1ff8ac10a86010c2dd815309b2134c34286a50a06176c11e87df0d661f1c65881970dd133fe71987e282073034081870499cf2a8c52b8a6d043a289c2a185bb13da049c40847e980da35e23c9c5bb07da17ac3f387e90eaa1e4c6e08210936300e44d848158d662052663c06706c214f484387d91bd532e63a785d6992f12546e38dc88fb7170429e87db0811045e1e5811689c337bc27085e891e301b447847d18e8e1f4216dc3e70e3e1c5c38c87cf0ede1e9c16d85e898b3170c7af8e1498a70ea47764bdb8a7a2f6a606c1b91f852fd61ff8e6096430f9c1f28b20871f05841c74be78d66142c5eec52512410a3621d828c97b716ec4084bd38d363dc25d4c51317cd145628a8bda974f10cc05480c097470bfc0624b79885610625b9c16305c638e239fcdb90f12305439884210e7e028c2c281571eb602e20f2c41b1a5d07860f081e5055d2d9e35085271fd1094614c829704a12d661d989d683f702440fd4a8d8932051c7da4a79828a3eea537c21f1345275e28f8f86939b10ec0a385251fe1268e1dc89b313450bb617680c69367024456249a38772284a3f6c3f5092a0574779417982f21fb211dc23b134526c60938076934b193c32585b4934708fc15749858256049c5144979868e09921dcc03d077226144bc8ac2930b0ee4080803d1216347c04d85c1149d242e04d8a5c87730ee40808a57121600f4608878b0f1a1d6c3908077023a04ac0938a3f157e289c59a82d9150224960dc8edc9217085c53643b981360ee4080890b124a07a40fe8a4d181a06e45274925880209040808949129634fc664808904ca016c18d8347055d242e0808a61007a40fc2a18753842e2932391c7851bbd183e22b8d948773183c1dc46cf8136298a331c091142d183e0808c4a87730404106ca0b03f7023452b4101820207ec6e2820d201604040fd8dc5041a0ee401e823d06b2198429482650e0207a40fe86850c1e198c84989b11892331a331c3590dfe1c0433a8fd51d660c140d8460f8772) (ReplayFast.packedGroup 6 0x125e0378367009232ca234c43f1e790e9e1d289a286e70ed46fe417184de09ac71d41418836370207bc3dd1a65035612084010b8a17f202cc4a51fb5011624f8fde8007000c022801581de1032001c04501aa017c00a80030282343c4f989e906be0eac07b89ef1eae144c4ef80591fcd03de49a805f07f638842f384550a3210ec1d08f371c0603dc3fe84868283026c0224003802a011406a85e70136050471085bb13d224d44f889f306be14ec1d5900d0f4e1e943c28be518223c441b989df13c6000c20d81711c9e27ba09dcaa707562b5200ac05f07f601141f380d50b7604ec1d88ca9073a15ac04d83a720ca27bc4ef849300d6204c6e28157045a34646a787e7002a412a1d3c0d5008a04ec04d805f07f60ec41ce85770ae23f642248ca906d201c402683e70b7627c44f784e708d2277a09dc05f1c8e0354022809b13d227c41af813b13de0ecc1fd83e70b763f64224881302ae27940368e68827727c428683e70b7627a41af89f1126a017c1fd8e2109be0ecc21d85771fb2112483189df0276335407b8d36808b03bc55880d500be27b41d385bb0bce2b041f88045092e0506026805f07f60da4038843f075e0e140a0839c892f013402f83fb06d201c41d88ced1fb20e7455f84490ae215dc2738a3f08d3029c24b8034808b2b041f883fb0b761744551835f07720e8c7ec84490bbe2afc2348ac30a7610ec25a8a3f20c6140c2878045159112d621d8ac10bce2cd47eb90330646158c25a8ac88bbf0d7c1f8806718ea39a2234c05f07f62a8c1dc83a3073a15dc2b88fd906be2b041f885bb02a61124560896b1c42114c21d8bd309aa140c2349063018628fc13f8cd4874f0e9c6878aa2874f017c72383a68bb31f643dd85d7098214d420d838489cf14240ad906309ce005482587c8896b1acc4914497842e07021d3c3a7077105067b08dad183e00d415280a51949035607784b5081a050402f8d0f096a050424b805f07f60ebc1ce856b07ce026c4f8850d01aa27bc2488dc51ed208b471b87cc81ab27c41fd83af1fb2114c22c805f073a38842e885e700e20f5c21b8d1b1e5a14b406a8dad183e15841528ca50c723ebc0c140d58a5a10dc1eb893506ce16ec2f380d50aa627e45ea861d0d663b2c33b867b114a377a25aca27096a050407789ed1562017c68780ef156226c438e8c151586049c5ed8a6d1582166c55f8feb08360ebc71884fe8b37013c71f45018a02135a2ccc52f0b0112d60a080ef144e27b4558812707620fec02f89b11fb20e7438b871d089215ac3cf8c150b322afc25a8d0f158112d61f88cab0a12124425a868509ca2b24358834f0cc21be22ccca27024e289c2dd8d451e91140622e84d889c7190430e44b589220fc42dd86b31a1217a43d087ba81ab0ed41eb8f49086e151c2a98381003e0352146cbdf0a122f8a0a0c0ef051a050467384b513ba28b41d583b8896b103402083e70b760fec02f809b13e60eac788878b0f0e1f3c3d48dc5201a08b44f890730bd5050614680ef0282339a24bc09b13b905060a0840d813627aa0a0c3e70b76017c04d81411b8a08b420687ad0f9e17642f5440da01a3e644f84141926a017c1fd8e2106be0f9c2dd85e707463f641ce84490ad63e644f8850d102637140ab822d13ca17ac03687e70fd6393c3aa87cb13de410427589e30d6605044fc431782522c5a146c2170b76289c4f68aa314da049c2a188108283017c1fd839d0ae215dc7ec8f9908b2114c0fe8c271f36198429185550dfe36bc35d861c81df087402b8a5713c2050452e80ef042e29346bc803b07520fb4663853d091e37ac3f187e10e421eb403b84090232140c2578cdb14b103be02b838914ae27840778a528283015c4f08a5702820e240778a5319da2964527838901de294c10f8a5f06c23abc29a8deb0fb241747178a331eae296a077c0ef1b15040e1ec8e6680af087402b4059a0ba1e9202bc1410206015c1d1805907520a3404d89f2851b0d8404d8ca913de38344fa85bb1d5e14d42eb87d920ba277c09c8cd31e3a279202cc3a3195201344f68abf00b22b0c2b68e0d087e2b141c08385078214d42dd806707da0d842eb87d90f42421c7c985eb09262b04116903b147d01660268059158a0f647c540598b7632a455f812b00ce0d84757855714da00ec03b8717210e3e4c2498f451581015e081814100ae016404d89f30ada0a3428089ee851b27cc6a085350ada24d449c831713ea152c2ac86a717aa27c4146850d13f210343d68fe6881b1f3c79c89e4862f15b41f685bb1bd61f643f0878f0f421eb46a485eb201a014c116904513e1016604d83ed19da27bc28984090f4e3bf44f24057820605044f686e91586015c55f812b00b22b1410d8a6d13da00ec55f84b5028101660338e390b7604ac2b683ed00ee00046a4879b0f2a124424987cf158228fc2f583ff02ee3a2a02bcac312d225ac4b6896f00e212b46a085351b6229b402b85df1589015e01d856d00ce0fb41b085bb0bae1f643ee87e30f1e1e8484387b90e4235246f785e90bd616642cd807700b2015c20683170ce2138c161811d0ee6125a6d8c96b12de3aa2374c9ed020605047528abf02563d1c53686e90076019c1b085bb00ee1c7c38b875b210e3e4c2478db09e8f155c7574ea59d4a040a280c5130a013d167ab8a3e9e3b))) (q (q (ReplayFast.packedGroup 6 0x9b413884b2919b16244e5896b0b1218447c5890d12c615b44c047cd8c36162415089571c6e1f342c1804504d609c478f806512c625144a18121131226042b6814d119926267388cc312ea24f60ab8cf08f9b017c1d78d3f0c222522032c065043a2642032c21d00ca12d44c7893d04de017c69f8e911b8a262c027899313962c84116898907623e6c4a4406580ca012449a40659f62019449a836700e232cc02984b507c60d843dc8c2319a21f344a18951128a25c43f4894c80cb0e240324fb1843224d27d3c1a301093e8e2e88fa18f7225aa7cdc56b18b1335e1ff851b02da335a7ccc10112693e2e1d489629f0f14d46f549cb8c22125a4dbc9cb092f0ebc4a4406585420a8c03284971279180602a8600934f09bc6e289b7009e08b482089a69f0b38ec38b4f7f88c60e020f8c1db03e13dc62e085bb136d3d9604c899099030d841f78c80927b24f404889349e8b255c6c1c96b013a24d227ac4f506520374365861508b5103e3ce801b0762360c1e385cd07020e0c2078d2c89f3156427c4b7f8bfa1b225beca9513ce04b4510450996fe14245be4b0986d60d9c1e184d7088d2c060ed81f295e70c743654af1841a3d12575c31d0de20d6a18bcf65160e0c5c578473d8e7a2bac5808af302362c2278ec3ff1ebd2c5e57e8b1702462bc278dc01318852be604e89f895db3c748058f1a95d72bac57c8aec95d704a408f8aea9edf048c57d4f659eca2d540938b809ecb04ac0968b429a97352c71c8a928993057426447e587e61f9258fcaf316ae02745a84af7963e04940918af6963f2c7c0908b649ec30f641c34f5f80ba02127adc3c500f12dee4f08e391a962dea2f8c3d91ab91426284850516f50eb62f883ac9eaf283404b8abe9eab28fc04b89fc9e970f041e284fc9c27091c70982489897018c1fc908491a3234436988d2841b312c1064f4781de29527a2c9db13da02544f04f3797d616da796c89f0b2a20fa43bc4bd097621da790ca11012227ca78ed00b15512cbe02e823901051c1e3838ae995d20274597470796222ee40488b2a85bf0b7c3834f0388921f42764c4910a0a3b2273dc1b91efe39ea77ec7870f531ea420f4ce98d1633a2754c4550fae407c0b78ea89d9304b401c83a508423b8a75cc047199d3aa66fb8e07026f3a6c09b4ea38eaa136c11880170421350e33d86c68eaf1d5c20d87871ca9303e1af8e2e839b01c42008c0e830f048c6a1417f8a32126422a87d7203e3cdc030817e83030f1c75140d798b60ca40c0818719f2035c08a41c7839a001c0e34d03846e340a752c6190c2612aa745c1b91ae139a630386130acd168e2d18c889c1f30543ac41e383c614c40e04b59829e3b823a7ce7b0e9e300a27cc3671cba383a220c45507ee03d428f842f0766391c5ac8d7b091611042b886670c3a381c25184f89caf17141fe8dda964f147c2528b268fa336443e88fbc9b17012425483db07fa31025efcbd917bd24b60518041024224b47a54c8180aa1fa2639c3c518830d9c72b8d8689530f1c6c544a78952129c6964905829235ba33fc1d904aa07ca19ec59d1b590ce6193867e86270c4c6204289867a0a2419c43cd87960f3434149038c4a32047254901866a31cc7254797920624043cb89049cb30d9c2a58de4951b0f5c54643578a520d5a481c6b112051ff61ee87fc80af062c02b4e3b86c23e8271cc09d1e05352e04e8d4a850310ec1404b918a262e4271bc4b512d5273e71089ce9bc30d846f04c0987ea30226cac51b1b290c86053832081a718bc06940ad893602b24d0c4b51341274e3dc89d29aef01b46bb4d9380da364a69ec3f11a79071601f81c49b1f01046c74d7180da35c269dc3f11a7538c61f88f548f370fb43cd4e1d800a3872701c67b07a937f61d780f5087e275a6f9c4a502ee105a649c04d01ea10fc6494d9589323b226b5c56b08921af46ca83fd1ad537462008cc91d9e36a21abc3571ba137c638b879f1ed1379e1b090869bbf0d647d34db18cc20ed42da4d8b8b9a361a6bcc3b3201d354e0988d6e9a9314d47a44d478b7639646f545618c3215826a2c3cd0bc915362a68d9e9a87010439f4c19825a30646b04d33800a3bd2681cf651a8e15b42dd83ed0bd5339e1928f2299ab0c6419281b29207240448187978db61e5a481c6d312051e5e37089308be31e5c40445998be2079c2cc42ed85da3eba3fec6a11be10be661881470ffa0be47904cd38836379a663c2411ac532ae296839c98ef14b46cf4a8d888a2a32615c13d0fa530a60a78c28984f006c71f4c078a42354a5f2c1e30a62160a176c153014e0bb459a427b8dc231a20f8c2771a8607c2069c2b7016a09ea068c0d101a602125f1c5c70a65104e2308475073502f606b810d017a104a5efc36707ae3ae2278cc21064a0212276c4f109da0f524e7c3fb2001105e1fe903481b3105c06c80ae91b7236c12b88dc92fb12d44e04171809e07f40b8496d812224f24b4c3c91841252602f83fb07391ff60a380f51be51f361ed8c2a8f731ee404e897d043e255a3dcc97d045224d23d0c26b04e231da3b9c3b30ee51e563568d028ee715cc2da46e983d63fba353c3e1185519c61f389ce84df01c4137827106d23dba022c1350089177e2e283dd1d71139e1ec85510bc9137e2f08566896b301c25a8949013624d225ac21d12ad) (ReplayFast.packedGroup 6 0x1b3e16589f88c831b3c4fc42cb95920b2c10e8a9e8c0b0f0c01082fb00f10b2e0e9809f14c5074e1b38aaf1ace2a7c10e89f903a6374c1658ae106d20db42bf8367076e21bc55e856d15cd0b2e5648d67153e00a469f866283a70f0c70881d31ace2a7c6e98a6f13f1074e71b8029079230841168d67153e02140b38dd30966074c165860513b226a460989b88c0b00a41e48c2104720db41b48d3f0b0e13c43f78beb0cce16ba165c0290792308411c836d06d234fc2c38033004207f474981d50b5e0b2c3f741d39c6e2b246b384b3153e0db41b383690c0a159c10c81d3132a274477989d883a700a41e4808503fa308411c816709e21fbc1a981d31d36365a302c0290792308411c808502ce13c430286410c661fbc5f583531d360b5a71bcd67043e2a7a6b3cd6713f20f0c708c0211bff052403c4dd386ce0da411e8aae9b973c4c20f4d67813a2b2268fc367155d13e61ec84f89a370f5c21b83af06fd03de039849f01ed33f60998b9782ca3b525b2c3e5172d2d765b2850b16b931b65688a0d1a7e2a5259bcc6d166e2d52672c01b003e114c20c83cb07352cce5df89471665120e32584828eeb31b47b78b128e6f02d43bf4429858a1dd421446238b3e3d72214c6230cb1039e20580e70e6e10a265dc31904c20d6a072c2b7016618ac0724cb784c22352648c3e7205d3216186833498ff126426b4c71886e1352603c6350c352f966388658960f3844045477f856e1dfa57ecc85024e2c1c08d8afc976702cc3bf4b218c4a31fa525c64f03ce0aba307c5f903ce17fa258cbe50b060db401a43558d7a12c428e87fb0bf60d0c1aa83d30aea183c1574a198b8a17e24dbc0430b82347a4a3c22f046a2eca043c087147d25166a08c2f1a2e3242025cd410096356a486c49d0cee1362043c087013628ca043c087043e2c82043c09d1472021c0938a19148e040451d834d0232251c4a2809113fa03d421f8e67035632ec06183c102ce009413f87ee8a0303d421f890c810f021c5208a47148a14044db80670a7a17743ec8c1d012227f451b85c1208208b47ea8dc514863e4c51e4501810e290408c868b14961a1452285010a7a26de51a82171641140628087d90fba30743a58b2106a2085c51a803b146e17040dc821503960b6413983068a03175c2e08a36810f251c4a281271432024404e89fd010e28e2093c119024e04845198c6d147e26dc5908c070d0a1ab451b8a47020228ec4a3894500ce30e43ec809113fa373c2808a49147a0d848438cb3891e34d2603c21f148e04045d18a3a97c7247448f86e111f92e8e21b9016936f04846368127146604644db821f147e2c8604e8a38936f291451f89b7148d275675981b09397149c67249b7928e2514292809d1472040451d83d71a6a10dc24c849b093a405c7638a431e4e1a1452583e5146a14f42ee87e10f5a02445cb89fd0752374c51e47fd8ffa151474649b58fce349a4d7cda91d364232215cf09200e10ac5e949a78ca2193c1cc450187ae0d9c6e7807107f60ec401389491e620f542b88e6d0a01264e1a886a31b6d26466968f48804f0f5c24d849d1a5a0dfc22180268a67149424c8ea8804f0f2c1e98bd50ae2009c299498f87ba1ab46e58f0909ae15c41e58be3004f009c1ce443197aa10c45ec8eca84f302dc13c498b97460302176c04d07ae111417649899cba395a493c3890ada3d744934903858e0b340ea42b98572240a354c6990d5233aa4c0c4910d1637fa225c44b02c20094041497589220fc474c417f8a3205fc76d8e4692e31a2c65b8ce892db2f6431c8cf4894f01346b383c5094e0e0a4b1c6f10d91235616681dd040510ce6a589e6879b155c1da84fe8153128c35c83cd09f9012e054804b02a60a1421980c6919713c412448c99196235436e88c891971b6c37288ca8a9b2fcc2a68f3c92af13c40c1457d80c615f41ce495199fa10224a6c56d128708c462c47cd8ada08c43c9452f8bf617fc29785828ed70e8c68d4749807a04942498ee28e6b01a43a446eb917a096446146718dd63aea30dc2d10cd109de31582768c2f128c27b42878c6e0b2c14340e7819a039a2f5c0cd081602d4227873501cd12ce032817112b90a8e1ac8c0684e301b42e183ed0f4505c60b88fa0841316ec1fa87a282e325ac4ab821d12ae3e6425a406584120a8414f829505461dac4ab8171129a255c032867112d605c43e684b50f7212cc4a282710e3e1d6c3e7861712c6017c1fd8dc5076234fc1ce822d134e3dc42b583e70bd509c625a826b04e201dc09289431e3e25c230bc3e306c21ee42e884b500e20194033861b0c2e1c7c38b875b12a20ffc7388fd50b9e3dc4116876f2082123c2498ecb136925464a8871706c21ee403385c11fc625d2259c06704da09c479f8059096605841e5848f1986043c0448781023208b403b8f710e3e1c5c3ad876f20820d844d746718ce2255a4a1c9450242250a486c3b51a2908264ab82090ce1233628e8f728f9b00ec4a6467180ca18464b6896a841316244ab861b0c2e0a8414f82950c22090471b8e711b8a160c2fd86cb198e085c104461192ae19c425a85890c22275407789b68ce33e8c4ab88cd0b12272c3e680650746274c4b58971121a19c44c089630b76019c1b0879b1d0a014c2828e9112e919c61f18670921b123c24989450967)) (q (ReplayFast.packedGroup 6 0xdb41b3836b00621aac0fa82770c9a2fdc6238bd30222267c41b80ff10b509de43e80b710b107d61b6836706d6266c14e41a180f206820f8c1f10d9e07d441a808b03a609dc4dc86e5099e222213bc1f10d9e07d441a81d304ee133c422888a84ef1c1c0f8c2770d9e20d431a83030e2622840e181f501960db41b3803300420da4830863318c2157c2688589104a214c41f8899057a18ac0f8427798f61b3c0e988350c6a0c0c38988a10dc6070c0fa84ad10a62224448862d04ee1334233876910f221fc3d8840b08491c4e17f8834860707d441a87130606054c14343038e2620d404581d3060626e2389c08b03a61c4c4dc87130d9e07d441a81d3099e21a644488458dca227a36ec6dd111e1b6c44546dd8dca1b7445547138c6a1c4a416c8a70dba22223d9c36d06d62f4a389c8a1105a189c36781d30dc607d4256883510a6222423384cd10fe21e420584250f661c4c761847f104920b636781f5106a022c06581d3108a20b44dc484586da0d9c267882d1c3e220c3728892905b159c44846d98db221b2367c08b10cd07d6367836703e91c1e04586df9372074a2b3c36d06ce159a367c6351141159e31985668c6b0c1441a45a792fa2f4a2c7c89f114e1b4c450454f879e18d4584429d93322f4a045c08b069a0f3c01882f505f60ba417e811509ea181441a83cf07860d9c0d0829d09ad13d60e98021006202fc06381a908f221ba045c08b132a13be10e8af086371814578408b879e0d9c010803105f60bd4174811501160d6c1678835017e181457e408b87a20d9c01483c906320c7418d85ff01162114426418d81fe063451942ad98422bc2154c4f318b50a760728706851706842928afc8417008401880bf08e6031a0fac0cb03a62aac3458aa483cf3cb444841ad86da0da414c82cd0b062cc20d0cb37162d032e0f3836701962aa2072c02907923e9a065c5d106ce31541e883c3041617942a780cb03ea0b442d3864b09de087c1e7836700520f2467582f505f60ba4114868315d60a2c0d681a101c906b61e7802100620da405f8b09090a13d40d6428b85a20f441e7836700520f2417482290d062bac0d180e5810a2ba2065c3d10786082c2f2854f03ea13bc10f836b05160a7406580e519050a761b3895c81cb0f441b383c905520ab44d68eff1392092441640cb87a20ba417d82f503a621bc1e78683063a0d6c0c581a9034622844298825106a20dc06580e485170f441e181f506ce00841e48031053a0a5416782c719d60bec114834919e602fc57e883484170bf40fac20b10cd07be0fa828b03dd13be10f8367151d09564dc85a710e1082e10f8367151e09642e883670dbe082c32589688417082c36f858f04aa079c0e9836d06d221a43678bf1064e16b475d84dd113e0afc372888917ee13bc41b887f019e1c3c454c46f10f11b3e10586cf03a521a610581d30d9e1b7c12a85d106ce0dac326867518aa320a105c20b10cd1b7e105825503a620fc46a89b88b1f20fc426820b043e074c1e883670792163c36f89d10c961aa42ff89bb135608c44e346df8ba20d9c32689688b1f082c12a821f03a60d9c01483c9132e2354422808b0dbe163c45486e50db6223479488ac8b1f074c2c786e10dae3ca445546df83a621ac43486d30dbe21b4794886291ab0f441e185a90bc921165998845128e08dc5d54845965208c4595420b84aa20fc17e821f06ce08941058b99172a23544cb8b9f105b08c4426420b8062095441f82fd05d20f3c17d8115044a087c1b38369131a2edc5d58b6d037223544cb8bbf105a082c595482d87da170c02a823717fa211407f882c931b20fc1148225043e0d9c4c68b0b11aa0d9c105808f1651265e1e883c3079217f42d085e4931b263412a883f05fa0ba4166821f03a60f441e783c306d6265c1ad829f063a1a0c64185e4932f0f441e1802907920cfc4cb85e50b52168443785fd034607747094997867e0d9c700820b13b221324c6c229043e0d9c1e4864f05520ab432689bd143209244c6820b011e265a4b4cc550d51164e41f82cd10cd163e37086e3111509560f383671551082e014896883cf1624105821f06da0d9c1b488991912160c41f81e7109a0954547420b8b1e164c6b3820a8ca70744102420b8b1226fc2c785930ca615ac10f8891113e219c1668ae10d520a841054ae183a60f441b383c9114207443698fd3040a229c15281dd16fd26fe1e883c91dfe26fa329cae1113d164e2c48a6305a2219a2c7c58903a6194c68f858f112220fc2f08593114221c4371847b1111163e2c7883e8ca7194c6b3c58b113d194e329889e9a3f0b545314653865a074c32989b90bc2224262ac7b913812f46326867519d509de159827697630adc05a80e693b308c459949c38c6615924dfc36906da15fc1b389bf138627644e44b31913e2264570c591107d2af65e88bb1046e2cc2531c3d10786315433486330bc927662b6889893a3229c44f86db10cd13461e783c308f211fc26849b99142227c3708866932b00a41e4825f184121be44488a10dbe227a367c8a70db6227a165c8a70dae22820e9c2cb13f2074c367886f153d1b3e367821f15c91b3e68f86cf132a0da411e83b89353161470281911b21169618283d1078600cc01085a50b3e418440c499583a62a7c367886f8132298a3f7c47d1049) (ReplayFast.packedGroup 6 0xcb436881a10166098c435432d83a60cb40e9802907920aec1a08c2109dd0d0612e80e8865b03a41b3802907920744131825d0ac60bdc3808c21044214a463342c1990a211a15dc3591b6d0a462f38ec481d32284059834f01d1066e160829103b22124427819b17c906660cc80cd0e7503a645080b3062e099407485890da2094c1b6836906361be45f88867113e226415d861f1f06076c3f9431b914202cc330831681d322840598317063603a4196870081d3228405983170636099433088390b1202cc368836d06d2210437c861f057e2fc432a85b510121194388847d1076207c066819901d10cb633080b286370d3c059431786ce0da4181caed076e21c217bc36d06ce270a173c50301950b460a689ca858f0eac4db42798c5e09e2138c36104e10ab62a48dd681d7155c07542a9863a258a145c3f90af90a1e0b889ba81671a14059427782461cfa133cc9f1ed9097e4d28376835b00e4680418d80da370a088c0391749035e4d28d128007062c00140c186c2420205fc0f51ee901160228340816b0db41b485a28167074c05f886f01660954060828b0052229c12f81ad016a214c17382f710b620d4088847d104a063441b8f2909e634fc06b40b581661fbc12f80b303a60a2c453846510fe06b40458255043e187c321836d06ce033413b87610ed21d8c61b87b110020c542c4846f10f2102c05a844d084e13743438af304ce181c2af889084ef1cdc45441ad84aa0a2c05f88a7063a03041ad82b1059e0b1c4128853035a0c5440082fb0ec62ecc41a41ad8b1206b2059c0bf0166227a12fc0bf113d02ce14580bf114e022c1b683690c3e21c4059883f0586165c32c88070ea219fc4268bf10b6a402a059c25501820a2c45381a10c3e21c4059825305520db41b485931dae07640ed884d03eb2fc444c40b384aa0a2c453831d018206841ad82cf058e164c41288530b2e0c5440082fb0ec620d4059877e817f02fc23d80bf08e20954145808b06d2097c13b891303ea21f442c8c7b18c2119c23f8843113a220441482b5050d097e12a8605018209541688aeb04be00a41e482ac855300a41e48cbb18420c6a05fc255055202fc17d854e817f0954154847905ea008401882fb017d0aa6154887101820954168828b114e2bac10f8303042e159a181c18501150aa6240825508ea0aa417a8852855322243158879104a12dc39b80b50ed21ec42358f3310fd03960ec81db109503060d0886701820d340d3802107860392060c33f06060aa417d860d04d60f3c01087a11612222441a84bb01822672181c3cf0786053426b42a985520f3c1e182fb05ea135c27a854f06060b44045861b14c618cc41a80c1112221dc5af853b16c10c0e15482fb05ea13d42a783cf0786135c14588a70c960c0c32f8ceb0d86222441a80c110ee2d745ab43038516229c1a680290d9a3a4414942a985520d3436f42a983a60aa44dc42cb839e080a154c1d3055221bc0d388348553074c43783c300420464072c07901ca310a145c1d30d620a2c2c742938c0a310a145c6b104aa0a2c13bc26b04ed0a2e0e9828b08e221e4045836910a6119c23d847f10fe21c44128185056e318414388988517228436a8888850f0e342f542778c960f441e7863719d60b9c341426784ce14fc29b860301a5095643381a19142074c14381a108e2095404581f1830a07c212ac1d3065a0db41b5836918f618cc630847f059621e441f88251132119c62386290576191c0ed887f10b6102c066826906161db414987610f6e32342278853071a09543fa41f590ea225c1b8887c83e311ec43841a183a60cb44dc4195811631ec0c2c89106e221e2060c879016e214a045c1d3030a022c16586ce8117061404581d30182032e4168866818303040fa864b06da0d9c1b585a70a4a03060fa8631018207c408c80cb07a20f0c1b3802107921abc67981a0818303040fa81f102320084018827681830c040e98185059607d4325826b0c6e33ac0c281f10232022c0e983d107860f24436886b0daa218c67980c0830b022c0c2819510cd09de7c080c6830b07d40f8811901960f3c1e18367004218c433a8bd10d5e09ac14f8671030a14644cc84d308f20c5a0cac1f503e2046406583cf07860d9c01080310516065423c84d9018e0aa40f8811900420a2c01881f5032a11e406383c3079e13641b3885710f602dc5aa84b9111a044413b4195832a07c408c81f50516008401880bf0606032c1b382a985522aaa18bc85301662092181c3cf0786135c23884d88553074c34581f101960d9c1818317170208741988c44832b07c408c828b004200c405f808b07860d9c4138857032a02cc5a1830718b63ea464c8276851707d40f8811903a60f3c1b6836b006218dc623811501820a1e45086e3111103060fa81f102320084018847f08e20304143822305150a7636e8d0c83eb074c0fa808b137104461e78031022a0aa408841f5913e0c040fa428b86ce0a2a0fac1f10232008401881f5018e10ec0f88119004200c4063863b0116032c0e986af041619d436e86d910c507d636781d306ce0dac37286db03ea18ec22384cb111107d60fa829c860707c408c83cf006209dc08a8fa918b50a760f8811907860d9c01081a103e204641e780311b8d09de1b38119078600840d041f583e20f3c1e1811909a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3302063c0d70066008401881d70c761a7c318863d03a6031c4448845105e218442884b9016e28a20ebc0d70066075c4318831032e079c0e9808b03b23d143548f1a83cf035c431803306da0d9c1b586d10d463d146608bd10c9e192c447888511160c4415f83370efa200c0f388830abe162432d41e78c42162c32a41d781ae00cc0eb81d31e8a2f4417341d98c96193414e41d781ae00cc1b6836b1e8a068664f8cc083372bc44f1810114e904563188bd081f702444fd40d381a61d9c3a881ee81d30db41b58b3103ce193c0728639189d03961b68369034215fa06bc2fd006502d604f8a528167004c1234033816a095405980e900661c0433080fb049100ce05a8255016600cc07483c3004214a421982ff00f103461868a50816b0bd401940b3806602d417a819e806702d401988a1062e162418d889f05ee067c302885305d202cc1a882fb106a00c41e7811501661b441e18e4b0572200405887d50e7a12b426b86910cde1bcc336885c806702d441f831b113e092c01983170b120c6c1b683690586093c0e988a105ee3e0c3ff8807102e1d4406881f303b2076c12c80d70de607d40cd40d783ae00cc18b831b016a03a41e883c901ae167c2fc820501c909661b683690df222642cf8bf1108d034618b8589063600cc125824f11420bdc7c1880b18ca0b0c05a80d104b2098c18b858905860c6c019824b049e228417b8f83100e1d440f9825901a21ffc40b81d3016a1bcc23e80d7851e075c1b488750522035a131c1d306da0da437c847d0b6a217c5f882c084b30c5c2c4831b0066092c12788a105ee3e0c4038751058620842cf8b011045034618b831b0066092c12788a105ee074c38086f70c9a0c7441285891f06201c3a882c301d20d9c14383c9059e18140f981d7055e0344621424f8b121b44059885710e618942cf889b03b631aa125c0e906ce0da45a241d595220e945494159807a38b2019c24b023203a405a831b062e16bc2b585b7074600cc01081d507a20f0c2f2836d06ce00a41e4836905f6095437c870117e2140c61085a502aa053c09e8149049e05645b78b6d16e22c946cd8c1082b30d9c1ae836900d605645dd8bc116a22f1c5d68b2d0086304405181b900aa1c320acc36706d209645a68b4f16a62d045a58b23182217041f7815918ae1e0a12cc36706d2337c5de8bab176e3204595424f97322da45cd8cdf168d092e07480b50786008403c8033004207541e883c3103109261818a92848f2b140e7c097142506861e88021005a00a41e4803106d2183c25885f8833f20fc12c8866816b03a41e883c90526077445080b30342073c0e1819f0632074412380b50de217e4124424781661b441b6836910a6227c634858904073224196419f839e228414981dd01d20f441e481d1040602d410285f9052622840cf81cf040602cc377832705aa092c16685d103ba03a41b383c9048e004c127830313822c546d48d4a849f0a4c45081cf0406077407485ab1941092e11181ce840b00a41e48262840702cc1b683690df22fc41ad41cf852632dc45080b30526077407481cf05aa198410241cf839e0a6c0d08293114202cc37c83270e02067c2e881dd01d200a412741cf85260774074820283430a4c0ee80e905920b2a0cfc293114202cc12583d1078609ec2f281a10df20c9c38082cd039e0774074836b0052384c70086b7033e0ddc183826d05dd0dde1b6836b04d6138a0cfc22906ce0dac0cf8377040a320c14389a10f723d921bbc36b052a0bbe6418d1084f7092c0e788a101660a4c0ee80e9005209ec14d829705aa0b2437c8701049f384c27980e9049e08ac183813d0292060a13dc29303ba03a40e78202849f0f0c01082ef00f208aa125c1cf196e0a4a0e7c1d1114202cc12782cd07a20f0c2f281c30526077407483c90496073c13d80b505aa1ed41bb824684f702cc1b683690df22fc413d42cd8c96193437c424b86da0da45f781c303ba073c125837705aa09ea127c3d10786179414981dd01d20d9c166840b049e004c4e2837688170b341e883c30bca0a4c0ee80e907923bfc63e837793a60d9c01483c9010a004c6538bbd17062f3a1adc1c3039e09ea1a0c89f065b22642c5889084f72264433889f112209ec42941a18b520682181c889080e21c2149c30301d20f240148c2105250c0e12b830301d2294454983c900523084186c0951409095e426825710cd0c0e1e48029184203a41e180211bfe310a17bc62b0c3e215213dc58b04f5098e465824a84c3004c547425d86d2402a0d0c1d105ed03a61b480e90b120d9c18140fb86ce0da41db40e981d2094c1e883c9065a098c12e88911142189c07d85fd016a098207dc25301d20cb41a081f904c609740d088911142189c045836d06d2161c07d88a10b56098605986d110ce213444f830d057e3a820d0c32d03420d0407481fd04c60f24014825d18420874578810113c6150c44a8db7016506860748029079208740d0826118420d3457841a186b60d0419683770b5a219c33081a086ef0874074834107a20f0c19685e50b5626e40e987010a52297c4fa809b15890d6e10e80e9068207e41b6802906d202d42c389b91a7e074c6db8af086830f441e1832d0bca2b74074832d11220974426836906da32241e483d10bfa00a46108367157a085c82c432d81d2) (q (ReplayFast.packedGroup 6 0x1cbc0e24369957e295c0948a268557100477f8dce853300ec01c8b48822b01c4120840101aa33247678e6f18ba0a1c12740e982c20452045c401048239bc2e28eff07b2073406a807113120db41b480e918ba33e41558299198e022a12ec25d01950db60398e4504150dae5618a9303d629b21b4c2a518ba1ed21b3c14701ea013c1eb8445174e00ac2928ed11a5e0084793435d8482112a19bc0f5066d0c76291831c86b70494043435581ea37b2142c285028a3bea177c44908c20bba025c4450042012a1a1cdd508de36ca1a0cd9f06771b0c30b428787ba0a1a19bc43f0a810cd64f789e913ca303c4f842e582660b9408943338b860e2a196c3b51ba90c9e08f84931a110c862948e88863b1a94638430f8a4e0c3a18dc3b509190c6607a8a78862f0d5428e81f4862b0d0c360431186b214a481640c584fe0312187c55104a612cc1ac8b671b7e327c743430d8482065c6e743039dea055c27d42f38d0a0bca17fc3d7080201c41c083830886151c21842f78d4a0bce1a88db685df16cc1ca42e787b215442738cd306fd0b3e6cf8dc0859b116c6b442cb8b822fe2164c525135d0b0e3428c99141d0b06294840119923b3c74d8f42857f144c0bd42b999a2281a159c1311bd10a8664a85c1180a136a14eca03002629f214ac3fd09461734105429386420aba148cf1d1e550a3e3058439101d064e20083dd0b8a073477f854503250a1e2e28dbc84f70f7c356815518fd09b609e8d6e8407106c4c041f587fa3c0466541f1846208420f7c06b1ce905ee0bd8a5483271ab42f2417b83e202444ff81f503de05ec52e83a9032607c40338203096a01c42008d3f1296297c012801b00a609b452785c1086e0f5c1f18361070e14d42eb87d90fc21e3c3b787ad0722123c20484490416140c20c896c84db07bc3a98a5903ea297c0bd8a5d075207c41f18361149e09ae2e0806700761f6c5fc87d90fc61dbc39084af00ed098e35b86fc82f7252c0f78193040605ec25a8af1199209042008d3f0112006c02d84a90bfe0ca40cf82ae832707bc0c9817b15e10086010890c81b7008406d41e1804207820e6c0210399097601084ec84b300842ef42578042379212ac0210be5093e0108f4e8497008433b42498042302a105c02107a900d60108034840b17048208cdd17f1080e10181f114a63bcc04e8a508407297c0fac21f03dd07ce5c88b8e83e305ec4f041ef96f605ee10e817a83cf359466e907082f705ec0ee41df892225420eec9ff012e29420edd01b0d3a1a4c63c84d283b308bc81241c9802e0eec65c81c883871084260417b843a070c6b7815514aa0f8c1b081c307b605ec5278d6f080229641148223185204f452f8a4d143628cc2e081b90fd2124c0298e231ae1075e2488505098506661d185d882f7070c6b7817b14c229541b0819901ae29620ccca51149e0664249818d03a7088c52641c3838617440098a5283a30ea43e641c38452297a0d0c7e717ad067e1008978833304f451941978c9e417a056c0ad17b1065624680e50915064e7a38a60830b0084053804d006905c62fa8338822b04bc76040e983be168462e40e58c7e341206bc1551add034e010832703c1032e0108cf91c061b2a063c039024e01da045c183160d00ce56f81eb14ed00c63288482805b2ae41d28ac48053395461290128043035c433803301a6031c44f80e50b12032c04581d301ae0084016802900620da436d88a717a20a5415081710962094c0cf8653068103962c4836d06d2183431c820301d1031e06985890196022c063847b04ba21c2069c0cb03a6035c019836d06ce219c069889f0db6229c072863917a212cc0cf81d109bd039606b88670066031c06581d301a6227c36d88a717ee20dc18781930cea039442982b30116045443c818510e2119443f80cf0e1e0c5426e880b0d963194193825706650456063803306ce0dac31d84cb088e0c1410540d38196022c063847103e200cc063847f104a032c23888790c62192c07288530116035c1b6836706d631ec0cf883f02e2034c30e81c30bc239a2072c0cb0116074c06380d700660da4135863d17a2219c45386db113e11c423f846708f6209443f8871030a0654630883f1132076c0cf81988197032c18080328197031c01986ed114e00cc06380cb01ae067c12983c907a21bb4072856b0bf2045412b40cb83ae214c065831103420afc01986d110b6065c32b833a832f065c179883483af032c18881a101ca15ac06380330dea1b4442982bf06da0d9c3d789010efa16241a087650c7215940e18f188343031c01986f5113d039606380330dea227c06580c700661bb4368836d06d2226445380e5062216240d088531c961ffc40b81d704da0a8442d85870ce63afa0ebc0330c9e075a0d0c033018e1bb407285890196229c188864f057e1b4406b836d06d60da4135863d0c3a19ac32d87ff1016205c6328645066a179c5f78256818f031c065c0d710cd031e0d086d10116031c19881710195031e0ec81a10196031c0a689a083b30684368808b0786008403c81d91b0605c20ecc033018e035c0d081d90f6506860e980c70d4a00ca063c03307860084063830500f104560ee8204818f031c12980d700660db41b584b3019606840e940cb81ae00cc065811510d2219a063c0c7060a00ca0ebc36d06d6) (ReplayFast.packedGroup 6 0xd5e48e8357123d00661128018889f010401e89dc889b0fe414589a708150a360f9828d1715110e2878507170d10e628b8b910a162e3221acbcb0a0e2f32219caf7160a049c59f44318a1214345e2442795f22b22212c921123e1b5c47e440b9c0e394415743578da62482065c32901950c9621289f285af0ca419285fe85ab198c4fc427f9ec62bc20f9cba903e509760248e3e84af117c80b4019845200620f5c513170907765108a511c3628e2068c0d1013e07720e6c05f129211941d04193951e0eac54c412182de1b1427d40f786ae3742045c51320ed00660458a6d01ee022c00c8ab081ef03dc7ce81ea81ef022c4f680f702421ab410f8ba31a95048604589ed043e310c07b83d90076087c04583f900be38840e6848f12d62afc5498121147e049403b871717fe38e4664881309e236a40ab880d1dea289c050804d028a3ee2090c08b043e2a4c79f8e3881ef022c551808b13da048407b808b147e087c5498c43187a38e4409825902ae2b0467882f9144d048604589ed01162b0c55f821f1526310c71c881302c22a0416b8a3e811700640458a6b011604844f1408b8032022c4f5821f0555022e04585d10f72095c0c981ea84af048449c83f9011617443dc89f304ba0e8c1d5825684bb087c62181210116087c4f389f304fe27a449c83dd0ba21ee40e6849d0936097213fc6e913c9095e12b89e88243087c621808b07ba17443dc8e21039a3d8c24e849b0242027412e8a8e8243022c1ee81cd091e3d8c07b83f906be0274219812105f20f0a12bcd1b1c7e10dc2ac854b003a339412b425d9c86346a045c019011629ac4f182d513c63d8c844408b8116097413f85e7013a0244636805f141909fe0f5825d0076022c1fc85d10f72017c710840b0a0a12447b1809d0866332440984f11b52055c0b08a39024a203403b83c30e3a03cc0a2827f182a35340614425813a2a62205c25d01163d8c205809d1cfe10ca205c09d152d097612e89ee870f051469b425d811607ac12e8f9d13e5097604581eb00be34fc1e48e7f13e214141f2881302c2277c4f3815704ba27a41ec83af1c7a3cc478183c280c33924030838687ab0adc59043879c0e2fac33387728117006455983d5070e022c20544199bb6123c173440b80320aae04e8a90811700640458ab51ce20562045c5c50ba21ee400c808b156e0aac0acc09b02f5022e2488505048210042e887b9003216240458aa11e0a056404d8125011205ec0b08086811700642e283d9011617946d38685183228921eac01913d50eee1298c42870f00641b6cc3313d50b5e09281b91e1d0ac64ab808485330f94143c5050fa109761d58dbb0dd21e1c3d48b0e84b7078c1d041c39ab21f040e140198032093e10f83ce841f024c5054019844a00620f5c21f1885035621080411dc5006612e838901aa00641038aed076e07ac1b588e083d7097400c838915da08a40f5809d13ca27cc4f186e913d107ae06a8229071209741c584011d9e332400c82071e8a04546d481eb07862bb41dd8a8f041e299a0f5c349028a03b40f5420f93ce049c0ac8a98803303541c58cc91d9e100412e8229003205141038f45022a36a4076834903d709fc16b81b508e2030a08ac11512dd0066114801913da00641c584010b8a01c46ed822904ba03547678cc91e8a25bc1b68da90562289c1a4836b040e062c1b085d1024e0a6424d849d0d5a05341438e43117e22e412788bb0c4e1a3c460401981aa08a41c5840104ba0d841f183c3041e0e1c04e89e313e6277c4f283a9003209dc4f740198032055c0b68d911b9627c200cc1230372028c03581eb007e0224042822d0036014c3848703003239ec3af872b0f4a1d0c29a825b1d6236447b0818f1b310e1e11484010b8a01c46ed848f06c2048213bc6ad1745048651c89e714f6299c09080a304ed083e06a82291e8a0e2c6648ecf080217141c3816102660224042822d004a043c16c836d041e027449c436d82c2021400d83d91b520db41a483831ec211dc1c7420f93ce2a5453d8a671ac206e410742d5813a299a08ac939013a256a06ac38b19923b3c200825d07121714129824101aa39c4661811509663bfc737858302c236a43098ea506a61b2c0e682650bc60b546da438b843e0e2a0acc53f02b10a1e1ec82870f8e0b4212ec22504b90f4604e89e884bb087c12e83cf84520f266a58b7b0866027c4f6425d84ba1a9c12e8c3d071217146218f4508023b3c66481931dfe03b46d4827f06920514061838f035606d420d816d0a060f241f183d1079e28e44f38a95151e07543a443cf813a0f3c4f143d189ce376c21a869909550f3e04e824d13d2010c7d683748793140c4f68a6d147e2afc01d8493024a305a12ec22904ba17146218f4508023b3c6648eff077636a21e1ca21013a27721ddc34901f20e3a12ec229071617142008eff19923b3c61e83611e8a064c6d483c304ba28843ba89e7147229ec5338a950146124c13bc3bb0e0909762e2809d13c627744ef89ef007e048c1a4827713d20f6427383050d461bac4fc82d305aa06d446788c304ba1b6c4694277874a09da1e1c38b08023d140c98361144e27b414cc067053229b451f8a81157e35840dc80a309261c5c38183bb9c4a20321c5c22918850e1e1ee849f0399024e549809314ad0dde7ab8bc2838b))) (q (q (ReplayFast.packedGroup 6 0x3d146218a27076a0cd42168301059b0a6c07c82cc866b04547a28c431a2a03e4180cdd1060100466f58d4700221f72180c9ed15622afc1808ac6865f367c68a43098bfa0b5c62642df996a0b7a180c49100ce379c38b8d6085bf1aec37f42a5952e2b0404b82df15820a9448282aa85f708b410242f597e63cf44a4852d1afd0ba61d78dc51a36307c4a442df954e004c50742cf876603c422c8d68855702744f842a59582027c52d41a980de0f6c1fd83b11e7a2fcc02f839d0ae23cc407284630aa615dc40e833d0347092c22e86f70cf6104410540cd8d4a2e8a05bc5c70b920b3a019c2330032087c01980b703460a940d386b30da208cc232818b003231bc6e0847308ba11c418288b7123624bc18088d3019a06a20d1c233016e0064368803318de087c0d140b7843e00cc15580b70da208cc01982ab054a087c19286b3003231bc1ec8343040e23bc16f892f0b2216542cb892b1246244c1d78f5c85bf1acc368842507360e247ae8fc6816f08cc15280b6855708a400c850b065e1acc10f81a6854b17840248f6108de2fca0d4c3d511ed00ce10f85d10f7208cc368801900660c2427384090347142c49086b306e6069a019c21f0a16006401986b3065e08a41e485d10f7208cc368801906860e2c1038325022a06a4152906d06920cfc0d1892f11de0cd44098591095e3d7449542a5864a1b4400c87970d9a3de427a82a51b8a36b414b84830ada23fc3708928852f0aac4f541a9852e10a44984033843e142c01940b78032069a019c3cf016e149401941a789c62a72019c22904661b4400c83430716081c56f8115034e41b47bc8a9d0066236a0d3c2290ba21ee417d879706920cfc0d181a70352204c25a8abb096211bc19a83cb05d20bd408980c305bd0cd67af8da885f70f64368839b08ce11ec2ac8f310c362aec1d484cc816f08a411983d90da200641978335086a1ac41a483570cd20bd460382fb0ab2357405b44358da2247c19783350da610d448e44659f1e14aa21acc070c3615647f4442986de1fd423f847108ce23dc45b8917123618ac5d8432f8da224848368c6f065d109614b87f508fe11c423388f7116e245c232891a881315446e083b508e2368432785ac873711c423d837e866b1b44212832f852e2f8a191d08f13ed0c266a18c6f09cd0b7e16f84bb15e90b7e0938b1d02462c0a15ccd430d8e19f41054233819e093a0e6c09b14a505ae04d89fe819f033c56080cf02d608a44f8416b813a033c10f8a96819f033c64e8232819f0ae41af84d3039a033c16f822915fe2c34035849502d50b7e15c835f039a033c2698a8100ce0fc4359823102d6134424a822516d50ae606784d3039a0fc43598225173a2ebc153c23109a108ce11981cd019e134c1148b19162a12441af8b0d00da05aa119c4d3039a033c119835f1502019c1f886b3046205ac2688491044a2e820b5c3f10b8608c40b54233819e2f2c21a80cf0716134c0e68491175e08cc5e482698b8608c46f089b484670fec02f86b30b8634f20e6c0cf043e2a4a0b5d06b1a4d033e26986b307161b4400c850b09da073411986cd06461b1c7bc82a7061205ac30a866b194a116c29280ce846713cc0e6c4ed09a60e2c3688019039a1b347bc816b194a0274114824d066a1e945b240cf8da2135c47c88f311b224641978269046208cc32480cf05bd073615c84ed09a60e2c359850b12420734114809d049a27bc48984911ea611f423d846f076e3af445b892f122e162421441cd87e2017c1fd81cd0a1230842b58409045a0e8c2f7881307361fac0ab84490f9613aa15cc4ed071601ec368801909ca143c3668f7902d6027404189e900360ae2287c4e509e72f9c26944ed89a60e2c368801909e613b4021850f07ba145c5f386cd1a8631bc7bc816b0bca329429a81d50a29145e28784d30a161acc1c586d100322f748368c6f1ef213d41328c7b0a4a2f8a28acfc116c9143e27984ed00860e2c3688019043e143c3668f7902d632940ea8b650f4e1c8c27a450f843e13cc27684d307161acc54a88a314f612441af83f10b8623c473b822d1b8a0752214c0cd08511396269838b00321acc3688a7d154a13941b088a515423de46e244e58922170c036850b07e21acc25e8e771c9e08b43e487e71b8a139461f8f388a1338c42b581cc89eb1b346378f7902d612bc04444f3844a087c53344ef87462b4c0ea44ed843e2a3a269c4d30032137e26f822909c702744fb44df8032087c54e44d18b86134435a44d7924241b447e449d829a149424e44d380322b1a268c7f10bd9133e2e189e4897b393c7e240b7923e23d44638915097a02dc58f44cd922223ec36b89128733114c1cc44cb927202444a044c38266044a25dcb63024a2cf225ac8d1119d12c61d4890f12261b4c48842978d9a1b1c14b86070cd112be1e08d448957147483d441588a210520f5c4ad03d505fe1d9817e88d701ac235441587fe105224fc3f71199039632880e4839b0fec0e6418580e6061224ec3b3131d122602089a88907179c4934481876614ca0bfcef702fd11e60378d8a88d70d7c6c0425f8766097a013c3b1004d119615b85ea841301a4104418981b60622221c36d15610c7e62d831f0bf510560b68e728823193433e861d082a1044244443987463754576428d851a10e422185151711) (ReplayFast.packedGroup 6 0x299c77e8c1080870d440a4852903263a046db867513aa0d446db86850cc207fc3b98a6703d2010c2a18c4914f50a7e14f82ad86022a5214fc52906a205245498505053e3c2c81b8c23169a2db409188c6853f088c1af8a930a0a12441a88149168a14a41f2829f1d021ac40d8815709d21f243c284db18222e4a14fc3b70ac64164483425f9ca61e0a117c3c904be0a940d183e500222a7c2948301045e2c4c2828f1b16220ebc14f8aef1886204c798815702c211243e88afa845f004454f852904be0a940d183e5045e0ebc14f83c31886204c7988a9502ae05842248505192e28e214fc3af028a38f402680f5066e10fc65e83c1070a12340128d57073908be008822e84bf00444f382a50346004454f822f019a019c54f8351031614a414b9037152a25644aa8b7d07861244282825f064a36dc3428c1884bf1414248836107ca0ea447e8e7712a20a242df85bd084610746aa422f9e362a3a0d1c0111525044e1d78ad281d70f041e582d08167193c1cf401181d6004405980b5002203ac55140b3816603ac0088301155d03ae009824701d6004c0598f1b02263ae40684113822603ac0098a1701a202cc008801302260bdc103856314020cd45084113812e03ae0098247002603ac10740f78b7600a2075cac901660bdc00980b30022310c6678047053d02ce00880eb155602cc075c01103462a9411781130346004405a82a50922044c28281a300220f940758f0b155e29a412f8a7d0b82052407b8aa11b8a08b46c287590eb61f2c3d68f69051f0e8c20f40f7984628ec035895d12be12441f2828f01ee2ab2147c36105e63aaa12fc2070ac629a419a8aa88347068c117c22301d5068e0098f5702260a94248801307ca025c50081a31405044e0088aa300260ddc009820f0026282c07582ad008e0a94009835f02262a020ffc57307f233bc1d982cf0cc2097c1cc828b0b5a07fc2aa828e82270fcc03484910b82136c11787710e4a35c43ad800d18be01fc16c815702ba3d540988f5b02250ab60098a0b054a0fcc2488a6d03462a0214fc36b040e158c82c88e8845708b416f41a38a860d7c72d40eb81d6004404e8f1b13d103ae0088f1b1545004614f822b053e03ac0088ae5075e3cf45f9863f00920f6c03781a3039d0a7e00880eb035302744fa40eb835203ac115c01103ef027c482817a83e72fcc79a841b074625420d4c1a901ae03aa0d4c0110352034448280ea835307dc1c480eb009200441b7826f120a08ac2c481a9076207cc2958bf31e7a252479889091aae118c48e88b5058a0eb432d422b875e0bd20fbc22301d70f242138011054a03ac115419d828a32f2075c529009e03ac0ce8557076a0f343308383085a348c2d683c1059a07dc3278c431e8a36a4653834502e202220cec19d07ae3e3421b8f250a6a0f9404e89eb13be0d8424a8e5b13c906fe20f8cfb03ad067629483e5033a0e8c04e89eb13de0d842828491110e06be0dd8e84833b02744f5832513de0ea4282890881d714a41d7819d0aae03ac1e68661059e0f041e3843d085a348c2d682ad03fe07dc2b9828f053e0d446d7419d9886013c1d78e2107f6017c1378949037a0f140d7819d087e13fc60f8c20837b01c41d7804f07060e042ae81a282e31c040b886fe835f3cc422c8453129209bc2948351037a02bc0b08dc5035e058c07c8a4a837b3cc4229894904de017c7108071037a06fc19e85808603149c0a683511e2d06761fc83af0a5238f421f80f505160f1c24688050cca102a008cac5033a088c00841a39c4209bc0d1419d867206740668ac8833b004419c830103390cf6660826686032b244f68abf0602310a0d0c3f11d460682180c337144e04b46b08bfb066e289c29483af06a23cc45408c391a521a1429a870108c213fa0cec2a506720674008426387460e420cec33713da2ac455f8a2700ce358438b8c8f1f25063e7988f5108a63302008c339120a00440ce836b040e0ce40c784371a623e340a68ec716b622f40938b1a831f067419c8011084e0dac10383af158614a41a8833d157e0d0c471843f13da25ac5368a27025a2f6c45e8ac7060a099a008c339120a0ce400884371d8e109a008c42713da0674103836b06720d4446e8529067a0a94561883d0022063c4728ab10a520d4464f896b14da2afc19a834311c6098c1be852d060223821a1c4b9096e22f418288ec831f081c1b58ac314da0cd41a1845b01e20374459818f11ad00463c08a6d157e2b1c29e803b092200421a1c60b0ac1058e0b182e30985098e2168d9f06a23304131433d840e0dac473433987920cf419c41a387f6017c798894908261174231852d0346065219ec3af1e7a2fcc1ed804900de083c21e83af1c420fec02f826f1e62252420984630a5a367c0d18ac886730f240ce82a501ae088c10383390a6a2b0c19a8a6c86730dac41e8ab1157e0fac2488e5b15010cd629e8f1486030e3447541db809209bc0d4419d833a0a9448283b51e7a106c5f9853508d22de40ed42df8b823a2a0edca57157e0da46ce90310f8506760ed819c851f14a44d3861d05be102a0edc3b11886069640e8ad2833b0f240ce8501084d06761da83c9054a310c7a28427022a1984294830107ae10dc7a4828f070234542a3801b01f22f540ed8dd11c2e06740d2808306723a02180c427022a)) (q (ReplayFast.packedGroup 6 0x3a407e8f6301d203f4259808b03c1078e4fa800313c107860f083af0679022e07480fd00be3f7407e84b303c231440f0808b03c60f9c10f83af03ce000c4f08a5b143607ac24880391be201da0f5c4ad130a04b450d41e380be085c0c281e3092d07a64f8809b14b5079e6e489f483c312b473f89cf1e7e3714409829b02ae072c031844903c228c456c8299149107862568e7f1e7e37144e7829b0396018c224881302ae08b41f3821f03c2079c08c83af01f23b9c4a484330ad634643f38c950e35079e73f8f3f1026055c25689cf0396371414d806308920f9c10f81e10b7608b47fc83af129215ac68c87e70fd61f2c1978a851cbe290a0f0cad7148e0a1c51741cb887e02ba07ec21d01f904860f3808a81fb0784259832300c207ac07e80911426284409089fd024a280c2e082e68243024410b8a010122280c2e0828915e103f6578806113b627d44f980fd13be279410585c109260fa40348933126e0d3429e82cb037208143ec87dd0fbe08b403e8c1d18ae1dbc3a58c15042a0464004836506c6072c16c82dd1d0609cc15a81e9060e358c34289f90a2212fc13c862f0c0503f603089f313ea279410585c101fa0fa449989370a7a0b2c0dc82050fb21f7403e8c1d0f3e1d2c10a82d919fa27c428284910e6a13a4004836506c619cc17081cb0eee324c3bc827513b9008e090802283d7006419141e1843a07820f3c51303ce252c1d78d7b09460d0a0f3c3f70a0607ac665849f075e35ec35c834283c312cc57881e10bce008a0f0c1e70966024449d893f15e20d340f089fd043e284c18885bb024a026c0ebc03b196201dc345868d0d121c5c0eb905c85cf0c44128c03b19fe2fe20f0c09105ce0ec410f8a130b76024457885e703c227ec088813705a907860398af1069a132c2f3804d014e129c7d5815f17d6099412881e085cf2bc40488a11043e284c1738311842e2802173c5bb05132fe43f187210407358464989fa83cf12cc2f38af100462bc44ed89f103ce277c1d7820313ba051470680f5066e27d477389e513c603fc4fc420382ba124428283e70542364434287410f9213a43f686b11bbe27e2007c5bb001d079e4f88af113b612cc2f38289043e27d42dd89e5046e04dc4fc868b1a4e079c3f389e30f7a080c1e641d786ca0d8c0eb400f846e06e46b8800f17f90a264ed89f3043e27d44f28237040a082e10b89e2816f02dc4f282e71c1e35920b1ca13012227d205ec3af017902be4e780f9070d018e1fd805f00e23cc41d083b11db215a42cc86191d4a082c057837b0069008e01183af07ee343c22a851f1af6269c00d80631b5a16041c18613078a407c27b816f0d92415c74d8cbe826f0d3429482bb0622327c0b1402387620fdc68784550a3e269c031802302de04dc20541d78e2a21943bd828881ff06e4248850507ce1a2c38d86b30fb21f7c60e879f182a3b7427480ff03ad045e1a68161071e2cbc74d8ffb004a3eaa041c5c31b0a303411682d9010602240128116817b252402f807107b6012410c8f3d00f2078c05e881286830ed405b841886770ebc798432f87ca14147de41638d2a058c7d583c50675008e1fb851f1a1e115480f801b0046328c6394195869a147c0ff40f18a520d6464f83b50cc23a0435f86b7065e151c0ca80f11d362fac2ba8db0865f0d6474086b70d7e19841da8529193e3cdc2d680f10ade0cba19dc01f1b0d07d61fe81fd19de0f340fa8d231b3e118419d412187fa04841d789a68543048c1504121875e0a2c1fc851f08aa35ec09085791d360d044eb406187f20ebc4d38573081e1ed4030406f875e3cf45f983db00de35ec14a8c7686872fcc63b8f3c863f3e7c18f433d867a3cc2147c5051026055c6c887d10e8611243d5828f1e610cfe63a8c56867b0fec02f845908aa0ac2074c21d01d10c7e1fc831f06730ecc4d3431f8ae60fe472480611af2009411f831f0f6a17ec1e98f3a81d303a44f443358766391c22a8063062b147c3308d69062a3a6a074c2170966026c0488a5314d2281c07482e3843e2aaa074c335155a00ec1a6895f06722aa419e8d6100ee288c0928a3b02c203a41c78b2f05c603b219ec71f0fc21c6c8388313155d0ce62dd803b17f21f8c3908d6100ee288c09280f5071e28ea19ac95f00323d8c6e78e7115562a845548aed1fe60d841358a7c86271a1415d42f78d6634f217ac6d100850bce7bf84fa85bf417477242d18a0e12443458c18859b394c77241df8a0a077a162c505092207ca05ec0bd00690ade38c8e6a855b30046b042a78d660a9a152c03b0e9d0a860ae8d910f8a075a14fc3e3074a3eb47d242619ca61f6461c422f872635ac77540bb8926028c6c88109098a02e405d8313056e1ddc39c8ed2841f0d2419f82ae83ff059409981b083bb0f4c2558bd8837b124c2488b74834700ec03b404380222a6c00882a5045e010c0ff81a3037a05440248e4d1c7e3e240bd83a303ba1d0c3d5900c837b068c15281ff045e010c0088a9f041e06f4068420f88620f946b7811902f62a54814849106c2083c54c83b51e7a106c6ce87bb1ca629ea107c36109220f941d4900d03e625443d38535054229ea0dec3db03b60ebc0de82f483ff00441308011008603445dc8013041d010e117890500222a7c15682a500222a7c1178a8f15260a7c25980430446) (ReplayFast.packedGroup 6 0x62419b8a668283141424985bb00be0fec099cd3d01cf1acc02140b798862a741e4816110262a4405b8a9702661f4a05bc3c90b76279c03384ad1f261c5c6498b7d1abe0f0a031c00b18862a741f383c900c60ffc0b68fd51ebe02dc51c84931cfe2a441b08fd5045a29ec478822514cd02de795805880c7002c54783c91886279c54e83e7152e050451c812500c62a441b080b7078629ec2e181ac816f002c54e83e71522141454783d90162040c07a8da70ab6383454c85351eba299c1d1856d016e06fc0ef87ad0f4a18a4385878f18a637bc0f680e7028a22ba031c505079212b46e2881302ae059c70583c31e06018a0a0c4910a0a0f24256816110262a441b08c9316fa29ec6f08e2f0f4e1eec05b84c102822a62078c04f1e4e356c22f838281db0ed4696837e81d33f541488058814b12940b282e481170f941474073875e3cc422c828b1ea23e541fd805f1c4212cc21f805b1b8a204c27882b11c5602940c28ce10381016e1fd805f184203d421f83af1e62116471084b3070e38aa005c0e90116087400584b300e60d841f180ed003210041208d3f19920224012801b00b6055c078817b057e026c49c89f513ca01b42e0815f13be124c08f8c57077e1eec3a18f77064e364420d864113ba0d3c10b826513163bbc16984a90611057e00c809b13ea27942e0806d127209042008089199205dc5f081e91f261e940cf8159813627cc1d4900c81e309042008089003239c4186816101e203fc5218ad715aa2a1409285c104a2057a07fc30d0482100404481611ce23fe40ab8019042e019c1f1836102b204940ca80ff1ca6170438b83bf00ee1d0c69940ff95ba03fc53a419594ca2a1c07fc03b075203ce15b807681e3277c4f8806b0a0a03c2076c073001603b40778c5081db01cc00584b301da03cc07f821f15c629240ca821714ed0656092849307c60d8401d80770e2e394c54540ff801612cc10f85d306c203fc5218ad70312057e10b8a7081ff0d8410b850500ce057c09280ff14ca29d47178717021600dc03b40ff824a00ec0c480ff1511062601d812505bd057e51a8a37010e00ec07f415987c60d8451a8a37148a291c1d4826a81ff38bc77240f393be087c4fa815906c227dc82e87a50fb2141405b89f313ca082c07f80f320e105662e989f0821f133c73b40ed8966043c0768983022d03b60b0834d026606c428187d3165e0e3c1b084b302be04b4076819502b238bc3d280b7022e11cc0c440ed92ee28ac0538fab01d906560b0849102b209c43ae8083129e045a0afc4b3043e04cc3e9815f032a25dc08b419582c20d3409981b10a060d8424881591c5e1e943dd80b70982106c08b8189879a25ea0afc1330fa60584259815f150a29c401d8f0d0105057e0b0834d026606c41b081591c5e1eec08b852912fe33a44c3415992a6045a087c939022d03ce18989f880e7002c25989eb00e6056403ec0191572259c69f8cc31ce20c346e8802502ae05840de8ab7147a29fc09285c1101a09445128a6b01e60a12039c9eb001612cc55d8073147a05640c5834d043e2ae403e821714d5042e2dd849320ba0664648407d8b7604944b2896103ad01ce4f5815912ce045a005c21d0966002c00c807306da0d841f18af100fa140c28884070a0a0b54085809113fa284c50784930546280c342826082170d844ed89df13ea27c4117849302161e4203ec3e306c2006403e809113fa284c24981251406394c38b807700760c4203ecaf10032276c4ef89f500d201f4078834d13ca147c81b81f513ba32044f140f1892600644fa83e306c227cc1d481ae80fb00644fa89df13b6132c57889f1069a01f407882d50d160a844ee804d028a10fc07a819d1cce12a464381ab005e0f04055c2d7031101f64ed806913ea0d844f983a9037639da039c00b096601cc1b6809115e201f40ca8a0e80fb00640488a1315e20f8c1b084911406394c38b820280e727ac57880730a22141416a87f913e101ce10b8af113c601cc0ca89f080e727940dc801913ea17044ed806907d22bc40398361127212447278ecd1ae21f243ad822d00fa085427482d9069a04cc358832b04ca2fac055815f021d01ce4f983a9042e00644f989f513c61f6c4f2400b89663fdc03981e10646087c578844301220d844fe8a1320ba1c5c0fc85030a22101c28282d5141e002c50885011ac227ea005c3610926019c2dd83bf0e8603043f387910ada1e6c6f785e900161124358830283f30d8482e87bb0f4a024457880b7200a28440f5c6850d160aec16a41e784e200ec71941e19fee27dc49c89db13d6277c034849315e2087c4fa80c10f2218044f981e10a22101c28282d507263bac4f886610ad611241da831503f216d20f0c9db00d2124c06087910c0227cc3f3836104121d7439485bb15e2015464883a313ca08dc820807f0bda278c0ab815d0d6207f41e6855713e20bbc28f84fa816f0ea47f34073896601cc0ca8af080e72bc42018ff70646110c2658361016e019c0488a0f0922324c4fd812d007201cc5098ef91dc901ce282836100e607845088341140638bc3dd41e1892214141b083a91d0a04de2e18a02816f132c19189db13e201a4282849101fa27cc05b89f50b7603043f3813713ca0b5411b8d26816f0ed410d80b713c503f630083a91cf1022e07480fd017a)))) (q (q (ReplayFast.packedGroup 6 0x3e3401889fc804f02441eb851b151a27ec501806f007217040938cb10d0a053463f402186c20f5c4ed805519da277421b83b51e923e341c0853513be27940518dd9006e364c4f14015800e002c00e8027004205ec00a8c508043002c003801d004e12cc010805b13ee2aec57183611cfa174c53b8ad900662b7c17c83a914622a2c7c68a49024e031c0518cf10e0a1c640ab80530f4e02145b280eb15cd00ce56c830f00662b9a02dc0070016008400e802700b63bb410f84b30ba62a2456b82f9145e3e342e18361035a291a02dc2771571008600e80270966174c01089f715762b6454585c11f1a016c17c8a3080b72924018cf85018d0086259801d004e174c2dd802105f2016c05e80311f1a0d8417c821702d500c67c685bb006204d40bb40bd8b7624e44f289f113e610dc2928f8d13be38ec3ec82cb010f17544f1405b93d629fc55b8a2500b629ac69585351a52175c09387d901023984225405b840a0944116844b024d0086259801d004e174c7fb805b017a021c7c684b300420d846ec816b8b7629c451a81ad143900862dd8367129e0082043cf8d007616ec17c8177026a021c0b5413586c216ec0d68e3b143e1f6409a8c3882ef00ec2dd8a2b024e05ae65881358d0a2e8a05ec4b3003a3fdc013805b13ca02cc4f880bd0b7638ec3ec8d49180502f67c689de80b716ec4b389eb00422894059814d156a3e342dd8a3d024e20cc0d64031948a021c128402795e212cc013827702c5009e1918ff706da009c05e809114063e340488a1107ae016c500836713f6049c0188d28817b276c4f989e50752340a013c4cb0b7600847c6802680df04d428d81651daa0bac64c402786c216ec1eb814d00de02444fe89fb0072009a037c36113b6277c4ee89e500aa028c0378dd913c501be03481b91aca00fc3fb40638122284a02dc0910b76094409382f913f500c629a84371e49009e09381ad058632c2010cca90746018a00ec01d043a00645678ab307c60d844b984b313de019c048809b141a29646618dd1061a39c40ab816106a62b345658a4115060ea424a85c11d0a203428190371451007610e801d043e2b3a00ecab313de026c52c8091141a019c568836112e612cc2dd801d159a0ea42b68a830f2608b47ea8acb05b60d3408b8a41018e12545148c910a0640da00ecad10b762acc4f7809b14b20244506836112e612cc2e98acb022e29040d68e3b14521f647c38eae8017002c003825d017a241452c80951419002e00384b300163d8c578803102ed002e259800702ee065400e800b004201c41fd8e2100dd00860b580268017002c00ec02700622bc417483fb075e38fc00d805b1a3614d421b8ce5003a34c41eb8991004204640cf8ae3146234a4545419f9b92000c50d8d29149d009e49c89db00e20fec013806f13e9009e4fb85d103c6009c4f9859b13ca371417d89e2832b01ec259800702ee2bc4259803187ae0ebc71f84371a36006c0184189829a34d20c2c9db03c627da0bbc18502ee3d8c506418593de06145148177141a026c0c44185830a382c567418595a227bc0c28a2901222834001818994b239fc79f8acb102624f4520418595a205dc5068003039629620bbc09113dd059e1eb84990a32336c21b83051c69057e69f801b19920c3421b85251e5e3174692814d030105060a682c882431174798410b9fea06c2059c14d069a146c74740738a323d9a031cd4100c6151c2a987e117aa1eb48348c2e80c735040a385470aa62f54031406f9c7e0ebc68d843719ca156472c4027876225242b883fb00e238840138ecb07ae173c1258ba280c70f5c2228d4112161362005c4371c7e0ebc68d852519ca002a02dc651016500c60a68525006210ac6978caa8017152c2ac843707b200c434b8e42800f002c547806300322a6c00383db016e01cc51c806b0926016c548836107c629ec2e083bf0e862414614822314a2288453380a31b1a00fc0dc81571aed016e02d806e80e701bc61580b680df006454d8a9707ca12440378a9106c235bc08c8a7b058a170472985350a7101be1368a39152e02dc04580731441016e4ad84b300dd001e005806300322a6c54789e7021628e4249812518860f2402d8e7f1faa2a44116836107c629ec2e08e531ae21c5c003807680b7002c4f38a8f00c6042c51c81250926019c00c8a9b152e0f94282805b15220d8453d85c11ca63a1438b83a300ee00dc2ec405b8016018c54b8a8f18860f240858a390116016c510410b93ce019c00c8a9b095a310c20083c902c2204c042808915220094116836107c629ec7d485c1152e12447c98d710e2e001c03b8c9316f9018e0058a8f09662a740318049016e35bc08c826d147201ac1148a9b02822a5c0908a9106c2042c48282be824316ec2498d6f02320f9c4098e7f02ae048462b81f30fb23e1a0a0c3e7009208a454d85bb00d635bc08c8505058a042c29a83611bd62a4419f87d8816f2414068406380162a741f38a8f13ce019c6218063153616ec05b8a3909260f240a08e911cfe3f540b6801b152208b41b080c11a9e06243f3856d14ce348454c86b10aae147c1da8f4b0705050654e89e718862a6c05b8a39092604941e48067152e14140a083c301162a441b08de7031232443dd8a6707460ea42608a9908363eca0a0ca97153a2a6c0a08a9106c2) (q (ReplayFast.packedGroup 6 0x27d44ed8069001e02b421084c913be0c7c19185bb03d625d2007c36f017e0eac202840700a200b4041806313b627d404280d509223c841d1834d06be051407a903703560c840ab82d5015e0c7c1aa832313ca003c0cd40af93b6326c4ef808713ee0fe42268573047e3e42043c0690b7637743f640839e42264c041402d86de02fc1d58405080e01441d18389069a2c9c28f87d7206e014c05680af010a00b416a806313ea27cc4ef868b1f3e048c0438322815f0d7c06489ef13b6277c21081230b0a01a405740c986be019c0488127141a27f42108585015f086c24980a30f761efc06481c5038501461d1834d00e239fc79f805f1b8a204c4e780af1e62252411c815701f2112406c813b0402199c2b88d510382014401a413b82762b3451687d1148902fe1a6821f017e05346188525089e33140d8904301f2273c26589a313ea01cc06a815f06020b545b2850b0f4e05443c2831f1e22016a0afc21f017e149466280f9139e268c4ed89f50646279411b8c1302b3085c0cd407381f201cc22a816f20ae0abc23b8c4b1d8e30d480b415181aa268c4ef849502a902fe10f835f010a054406a83e50a0a124405f89a313ea276c03481ae82ab268c4fa835f13b601a41f281ae817f0d3479f80af017d05461a68e7f164e147c4d19037026902fe05f8101026904fe50689fd030e27ea09ac9ef13be061c4ee412187ca283a05fca47159e061c51740af939e0d3481b80bf024202ba097c02500363b7a07dc7271a4103ce77b8af081b70ee46e440d593e2040456b40c9a112278a05ec3a5088502b607d89dc810f16ec1af849320ba1f643dd902a80c70404031408593de0404567402d805a040449c89eb066a27ca016c02d12fe0cd456e408384660b5202dca6f13e5007e0038083010e0f7c02d8a39027e088c5338a7b0372021454d8e4d003e3a7416c82f11dba1d5c813405b810e020c4ad800706de12cc05681d50326016c05e40ad815a02f654b849507ca020c043822314ce001c0a882291442004c54d8a7b140a05746c740ad800e02f405680870106146413d40bd810e001c041822314ce05541ef8fc919322a6c342903c815b004c06840878106001c1af8a95010a004c54d8a0507d2021c54b84910446299c83a8a7a810f001c042801301a22a6c54a836f06be12cc04381d50326101c7cf8b27004e2a7451c8a2120ba1eec2c24087800e021400980d115362a540418087147204c474b8b9714420b646dc878b0eb6088c53d892514cd021e54a84930106001c0428013140a0fa454d835f0446299c53d825f1821021611480838792001c78d80070032310c27780190106310c02e800706de02140678a9e810b020c1ee89e7000e1a842938fbf1472420c1e1814d1d8e3b9c20d80e1125901767488cd71faa0174671408380322a744f38007152a310c0418a970a0a12440428a9f0d66021c1d181d512923cc46e2856b089208b469d4087952a006454e800700ce0d7c73b85c314f5021600c8a9d152a020c621895b000e0dbc2598085074607540c989491b8a198416785290aee32d40b84085952a006454e8083152e12442828c4313ce001c0428b7d01aa0f0a042c52901ea021451c812f1d290216003803d024a03ca041cc4307ce001c1b78e7f02da2d140418a9f1ea6288428f80f51d69020e6218e9100ba014c003836f1cfe2d145488bf502da0ffc4ad84b30a4232d47a180f5078636e40c3878314721e3c0648df8804f0fdc19c84408017017c1fd88130562037412d80da800f002c0038a95004e035c547406f99923b3c0a0402780160f240138007152a01bc2008ecf1992256c259814080df002c1e48a8f000e2a540378277153501be0058a9d07ce0f2401389e700ce2a3c0038a9507ae16ec0378a9106c210dc292814d1d5901be1fd88131cfe18240ab8a97147233c46988a2080b712040bf404b8cce0c6a019c07109323f5412a8cd680630f5c02540278016310a010cc270f3900760a68fb680170874003800b154a257c25989e9003a026c0488a53140e00846618e7106ba37440ab8aa714760d4c6788c3114450086550802115da2aa40488a070136294c1f1836100ce257c556856d14fa170c2e98aa70a4a011451d84951bc23a143c887e709c100860488a070136294c4af8dcf155a085c171809b14a602445038a6901662a9c4af85bb004228ec0b0844b008a29f4041822d0a4e1d544da8aae804316ec04d8a5306c206b417c8a22803b002c0038aa5096627a464581cd139e03e42928cc4802b142c17b400b843a001c005801d0966005400c802102f6009c0388401006200cc1b083e3013634fc49c89f513e6279402983a900da170402d89dd02ce07a40ac850d20461e943ed8e8513be1e3c4f1848f0722345c76584490159016e00c802102f600cc04d89f513ca17041b0803105da277c0b381e902b241bc3d24033804210340bd4031804e09040cb8d3f00360ed417f402795e200860af801902c600841b682f9004e02444fd80330062283a019ca1107ae280c03785c1024e09444088a010a6a34aa013c02106da0be426583e306c200640b189db13e6277402a803313e210dc2928f8d13be125405189e50b82394c01387d9010d00ce24c8188804f00fc29e8d92804300640b1836d004202440138a0f19da27ec018ca030b82) (ReplayFast.packedGroup 6 0x5844ef89f101160cdc4ee407380c600444f88813001e001c12983c902c2277c24a83fb00be007c2e889f70b76005600a80428023003c003809f1b8a08b40088223003e24145268205149d0046008800f000e094c4828e9e80c73714116800f000e027c129801f1cfe27840318e9f149e08140e940638762069202dc4a301e1015e21b83d700e20ffc24c85191c6a336c7658685023216e4658402d894212aa008c3b516f2012400f800f000e17447ac826f002100a600d8282803f003c003801f00522aac04f809d02f624144fa40298452003c003809d13d2015c0148e7d13dd00a600780070052027402b801f003201f404f817b06c23fdc016805b13e615b44f2806d1e81016e0078007013a0cb44f44057801e001c014809d003e006403e8ff713c6015c4f9894d13c9015e0078007013a015c7c789e880af003c0038029013a278c00f801900fa027c0bd83611fee27bc016818d13c900b6007800704a6310c04e80190922124c155808313bd00a6114801f001e00a44f5401f801e001c00f81cf045200b201bc00704a63c2a016c01f001e0eec003401f805a003c555801f000e241480a402d8452007e00780070352007c00c800f000e094c0894029813a001a00fc00f07a2001a008c253120a0f6c1fd807107622fcc4a48f311e7a151c2ce80e503b60044125845d051a0ae41ab400f801e025c00f400f80e6007c129801301a200a4039801f04a6004c0168a0d07be003c50a814b00f2006c01b83a307560e945088be9141100de039801f04a6004c509802d141a00a40a583df044628042a18079006e0dbc02d8d1c805b01cc00f825300260dbc02b8a0f0922284c016835f05ea285c34582610539015e014801f00e6094c0098a1306de015c50483a500c5015e00f825300e6004c0148a13001e28541b7805700c7088c500905300b7170414e402980e6021c00fc01f043a00a202bc3ab1f3e2842014c05b003e01cc031817b005207a404d850d13ea27ac14f820a8053016c00f800f00c631440bd84b300e60ff4578809b19922fd412089f5127202240be8e2713ca0d1c68589f3058e082a007c07300ae094c00980d100ae025c014808500e6015c1298013001e0f9c50780951eae024411189fd1402149473180f6812b01cc02b8253002600a45078085001e0f9c1b78491012a01b414e409184a6004c0358495012900a6039805704a6004c0688057012e015c04285bb001e02b46ca841b005201cc1298013012102b602b8097010a16ec039805704a6004c0078a0d015a27f474b89fb084200a404840ad80e6015c1298013141a021400783e700d6124c04ace650123088c500408580ae01cc1298013039d015e042800f80e6003c78d805704a6018a007c073001e021e1298f1a80e7006403984de80fb069c129805b18a101ce114807d010e01cc64e8056810f08a403e801900e60dbc02b800f04a60274621829700ba09344ef89f10a4a27343ca844f08360dd43c184cf1c75021610e801e80fb08a400c807306de015c007807d04a602746218297049a27bc04189f10922107c3d38de113c9020e0b080e880af05ec1e48af100ae103203ec0730ba21ee41b7835f001e094c04e8c43022a09344f789df00d601f408789f080fb0ffc0b68bf501063d7c10740738452018c12983c900c6094c00c81a700c6094c00c807318860fec02f86ad11be252412b83a080e7018c129809d1886371440989ef1cfe08b40b089f11ff2141403e83a307563cc44a48325089215ac4c9807280fb018c129809d188639fc4f889ef102605844ef806b06be043a039cd3b0d662be2031c05b003e001c031821f00e62bc410f809b03d23d8c6e28a4f14be0f94530822d07720e8c4a4856b18b21d4a039caf100f63d8c0c2406380b6007c0038063074603ca031c21f04fe036c4f080950309016e00f821d001f003c00f834d000e12cc031814d0a4a087c03e83a5186206d407c805b01aa01cc0b1830105aa142c14f815880e70d340a681b501c206c41af816100e624e44fa89df1b563744035849501d627dc648850b13f101ce080897f145e291c6d581e51259016e0318525029a0d3410f807d036206d407c8c31089e410c1d280b302de132c0b183a700e608ec685907900b501ce031821f00fa02cc0b183a50646085c82d819a80c70d34031807302c6021403e8101074a020c06a850509220552041c51f010d01ce031836f00e6020c048900b1326033c11e408380320c8c7fb89ef13d6276c4f8850501fa020a048c07300c60064191835f00ce02445068a0f026e39da039c063017a147c1a68073010f40dc0ff813480e7147c031834d012240dc0ff813e80c70d341af85d3043e021403e80d509220e942828063127227d408b89df026a01ac0a28c9113ee34fc0978dd080c7141424885d31fe60d34080806300e62b8c0a280f503560c840ab8ae5102a3df203ec9eb02022ae2039c101145e3b2455c406381fe01f2007c01f000e12cc10e800e80a301ac0368a36805b0fa4090400f869a0d7c05f83a307561014203800f0a4a053466281b1208603e44e784cb1e42127403980d500c627d481082d5005a2dcc74d8e070aee37dc1ce84631a5d00b64ed8ce713be3c8c24a8329010e05d44fb400f817e101c20283ab06de0d7c028802d1e42020c04280d500c6))) (q (q (ReplayFast.packedGroup 6 0x284015806100aa00bc0558dfd006e01bc09284930036011c02d803b022902ae050810f01ca01ec030802f0c22008c015803700aa01bc00d8085008e320402d402f821e039419b802f014200ac0308097006e02140118125092600e4023811500b50286045802f02ba039408780eb033a02840a280f50056018401b81251dea2ffc3dd8ee719d200ca017c05500dd00ae08780e507ae10dc00e80e5021e149402a807b01d6013407a8c2f028e041401583cb07a600bc055828081d70154030806f010a37d40454065886e3652030c01101ca2414087405580f6047c03a8c43023e00644d9806107fa043c0b2851f094a13f43618ccd01ca045c7748451089203ac3fc8b27023e3e34649803700660214023868b1ac20fbc02a871f0e2e1f843c78eeb072a15ac03280630b1a1772032c25300ca2fac69685b080c3047c00c89b301ca01841d7812080c3047c00c89b3042e03941298065023e043c7c68c93026614a41ac8037010a358438f87e1025e018409a82668243043c7c6811f1926048209ac6850036018c29e80db0bb50486090805a8267047c072810f192604cc045808505a200ca099cf8d006d04be08f8f7b023e043c0728f8d1926048601b8047011602142488039025a045208fc0e5021e354c00841199b3e378c7934117894a05e208ac36107de0b32087c1fb021e004203cc11f00f1043e10e809281ff0dc426340fd9cb6016a079c51f063103c628e86bd0df5039600c80e481d705cc2fb40e99f3e1a143458cf704790396072807501123c6c044809101ca01d403d810115e1039607280910022022400d821d003e076402d40e581d201d40728c3a81d3088c00840e581ca027c0fd40e58432004206dc5c100b50366224826280a729cc35a805281ab027c00840d38442007a068c1230175033e32880f0801701c400540c99c42063a05fc3ed209902f62508414816f108424440b5824e022c03787e502ba20aa004c009039102ce047801e815f08dc47840ad855a359204fc0910202022204ec2230035001e003836a8127001c049409b800e3f9204bc00712d50256003896e8123001c562408b800e2b02044c0071545021e0038b56810b001c513407d800e2b1a03cc007167101ce0038b7680df001c51f4063800e2b0a02dc0071501014e0038bb4808f001c5584037800e2afa019c007159100c60038a56803f001c549401b800e29b200ac0071415004600389ec801f054c0184007801e007c003825300220054550836107c6027478580b513d2308c51d8033155a100401b8aa5199e336400d8047154e30845348495045629f201bc011001e001c1298097003e174414e800f0022007c003801515420d841f182531e1602d404e89e9006e308c51d84930ba2098434582f5155d00de6118a3b09263f5453e822d0b8235c40dc822314d100ce0078011000e094c00a8aa11e1602744f480b5184628ec04b83e306c2007c2e88033154a333c66c8047154e29a424a818d053900ce00f85bb001e00440038253002a2a84785809d13d202d46118a3b00d6025c1f183610ba2124c3d1875d044629a435a829c802b003c008800704a63c2c00a83f9006e003c008895d12be001c03780b4802b003c008800704a63c2c007801100662a9c00f8aad0b7600dc00382530ba2017c1fd80b50c1228ec24a80148067003c008800704a600cc7854037801e004401b800f00222a940298505154e144c73f8a5280a70044007800704a63c2c008800f154a001c019805307a2003c008805f003e37141168a7d044629a472482051551014e00f800f00222ab42dd8aa709220fec02f800704a6174409940339cfe004400780b5000d00460078007013a018c007800704a6310c02989ef0022027c0bd8033080233247678935022a0502019c06313ee014c4f7803313e200440078007013e05ec0a6807300b6142c18e89f880b7018c02d89e480e7018c02989ef0022003c003809f02f60534659405b80da018c02989ef002227ac1f18361003e003c003818d19221dac4f1405380c624d4007800704a6310c08a8011013e05ec02989f71ba200cc4f884910a0a27ac1a489e507c60d8400f800f000e094c03685c104c23a14342868b075227e46db832480a7018c01989f1001e001c00889eb013e05ec4f2801f0b7612441f18361001e001c129806d046209a40e88261097a27e41928685167500ce0088063001e001c1298c43013e05ec0b68fd507fe3d7c02989ef07ae335c0198ce280a700440078007013e05ec129806318863a44029801b004a0ffc0b68f5f1faa2fd44f583e306c224d408a8c3d003e01cc281851113f20ef416080f901ea020c06983c313be27947a5805b0fd2278a039c011001e001c04f817b04a6018c6218e91003600941ff816d1ebe2fd44f583e306c224d408a801f041e3ea44ef806b092601cc4fb8ecf1f9a27941e185c11ca6048c0cc8e8480e700440078007013e05ec129806318863f541168e91003605b44f583e306c2007c64880c107461f9c690851f0d6206cc7a582f280c7004400781f7000d016e27e84fb0942016a008c00f000e094c0088c43001e001c12980b68023007c6e2822d00c60044039881d13e6279410289e3009e01e471f89ee80f3018c0088dc5045a01cc40e89f3003e279410289e3001e001c12983c91026) (ReplayFast.packedGroup 6 0x25c01b83ff000a01f47ca8023000210fc2178025012213e42f84025801a007c00a8f95008e0fb41b085bb004a01bc035849303de379c3d187e70e2e1d74025801106b600fa025ceb70446014c02d403f8132068c0568030804b003400a8f9719260f22000c00d012e00540028f950046007c023807d006e02140008011007e02442dd81110066147401283c8807f00340428097002a00147ca80230002004401b801f00fa00b602d812d008e01546b0801b065a10e47148062804b003403383ed002a358438f87170f9e379c2478da30d620ccc02d40238ba601e2000c00d00920f6c00a80051f2a011c1ff8071012a025c00f802300c60ed46c38c411e7a1a04482841b00b20004018402380b601f42b683ed1286027200ec3ed014900060068085002a00147ca8047000201ba002c037003202440028011003a008c1ad805b0b8200946a580330d1604446588085005700ec0564025801a016c0378011002a025404b851d004a08b412182450056021421f80df1c1238ac332804b090e00b40b683c8805b0064048802d0d7a147404b84171e96128c6d380cf0a6a006c00382a4805700b435e851d0926006404880971ac2203438f81570eb6105c1cb8f4b2082128c067801a804b00340378493002200541ff8025010a3dac4064025801a00541ff8095012e10fc0268caf199230840be8e271c1200940624023801a004400c8091002a00dc2528df31a9600cc6e6808501b6044200ec00d002a0ffc120903b00b6003401b806f002a39c401880190122090404a8097003a00cc34583270f861f8461c401d869e1fec824865d03b900160138005120a00c2002c00d012e025423c8063003202441298015006e008c00d8007003a14f428e86bd1be601bc02d809118061d3c3ec87dd000a00fc5ff874b1e9a02140a781c702ae11a421f827309f611b40614023801a025c04a80190122005403883db052a016c2e08023006635f43ef8c15064e01bc12485cb0231008e00680190122005402d85c100e20f6c14a8095012e15340248df3005a01bc6ad8f271b4e10f46cf847508be02145ec907d0a6215ec1cb80a31c4e055c7a689030e8a32b4078401d8122094c0038207006e00cc198868b11ba0bf4476400186c201241ed8023011600dc2498095012e01ac00e807d07da00ac0488de70b76030439587bb01260efc6d287910fce3ddc01987430d0a140c6c8810902ae064416c8e050152000401f801b00c203642a64061801a0fb400a83ff00e2025404b84fb19461ac462085e90ada018a015c07d07da02aa011c037014635d200ec06100e6046c043400d80460074015800d021e0194044402b820a0034053810f1b2a106c059400d8116043c00e802704a6029c2e884dd005604140738235014e302403787e702ba1d5403f800d03e2016a015c01d005602bc01183df0a4a3a9c20d807d014e02ce07b809c815f008c7c680888047008c01b40a7815e0072034c76f0f32206c3f380688127124c720832680f716ec69340698bd2162c3734023803a087403d801f004608a41234023813a024c08283f500d2008c04584911cca24140444053817e014a046c0a702723b7c149401d803a0042011c023004f087400f4023811a2c9c011835f005601f403783f5004e03bc0f74027805601f41fa808d01d6025c011806901660214013814300c60d7c77080910a76351a059c7e7005601f411a83f5011a2c9c0378023011e0e8c6bd856b1bf602be1148090811b008c0158047015e0214046807d046a1d54059806f02622e5c16c80b50122317c02d40b5844e006c70a805a81671d0439687bd0082108424981230b0a378405d408d804600ac28f80af010a011c03e823507ea1c943f38f0702ae02d4046806f0166038484e40b587c23d2c04886b11a4102ce02084210926028c09180b90e6609c402d40af8056147c023807d046a3a5c0378493015e1c9478381571a0d02be6f0805a811f36e43c48c150e621e0c5ff80410842337c23585c301a1008e044802b003a004403e809707ea008c023808f012202ae06980a586e6018c2b6822700b6250c00d408f812e008c0238361005601f41fa801d002201241ed809500d2087400f808f00c60ed46c38bf30a6a351c24980a500dd023e11a85bb06c20fd400e801100d215b46a78493011a01ba03fc3f501f601fa046c1311de20aca00ec01d18c602ac047808d003e03cc01840ad866e006a055c10507ea179c00e807b01160214047801f011a083417c80f5006e12440a2834d14f23b9c0d585031e5200cc0ab86b309d21f243a080ab19260d54044805b00360d7c05740ab80de0d6c08388c511620af418580e2803b07ec00e80e5003201f40448225003609dc0558036803b041404885bb0bce02cc12984b301ca01ec0448095015a00dc7c684370a4a0f5c09380cd00660d340a68ba30d361aac00e8cdb016a31bc045849b19361acc0768669020103360728089015a033401b40ad820a02b410b80b2820b00ac03e410191922312072c0b30202039404840ef8b86016a075c493092201bc593808a81cb087c05940ad803602ae056805a8143147c1578e9b02d2115c2458485036613ec32f84470c2a0aa2001c091000601f203cc07d01de011a030c12900f1015635a8c01034500be40980468057006404880e5021e)) (q (ReplayFast.packedGroup 6 0x2241eb800300623a9c037801500220244033800f0116001c023836107d638ec7568717028e031c0424007802e000400e8005001a004c04483d7000600c4753800700fa0054008802100c600243f18721018e38f40424009803a001400680130112024404b80950002005c2eb85d50a7a006a003c001003a0014006801301120f5c00a80110122000c018800f0116005c2dd80191d4e01bc0038085035a33c41b0800a800f0064007808b07e2001404885bb00020074006801301120f5c00a8011000600c40338097012a005c69c8d5d028e251461786790a6a3ab400d849b1a5a001c00440198032000200bc01d000a00340008013002d007600280910002000c0188301002a004400280030062027c1eb800d012e01c4007801d08020c347b18cc304823324065852e803b00cc00a8011000a000c018809f07ae0034033800f011601c403e85bb07e21acc00e804707f6371479f82b9045a01bc452908b00f50076019807d001e022c35983f10b7600340018031002a00440338097012a0d8400c804500de12543b887cf00f617a4116856d029a0d3403190430216099200cc0030a4a00c200bc4370111003e007801c800b008c002801900020254001809700fa00c4007808b043e007c0a687fd0066005c02d40058002000c0188277000600c40318001011214fc4e680150022000c01880010d5a053401d8085000a0de43c5878d0eb61c84063801900fa000c0188001001a020416c8c0d00b5005600a8026803b000c0184015801a00041298015011230b400e8030802b08a41298012801f00340008015001e017200ac2530966174a007c0011ce201c412c80130112025c0b6851f214202f4038849917da0f5c00782550051003e1ff8071093210dc5ef8cf50c723cba002c41b15b5000e00e8015043a0244008800f0112000c04289b10e3e016c002802480070054048801d0002003410e8011001e02241dc8003012a025c21d802d011600540488001005601bc7eb8b3500b6006c16c85c10372150c6b98edc805b10ec0a983a30a3210bc77b818109aa402c692856f17a500ae00a8091003a003410e8003002200f408e80770e2e1c7c3f083b90746016c2e08e3b1836011c7ac8062801f003400e8015000208740018401012200440388095012e10dc01581531a820134176800f0a6a01bc00d811d0076015c03b808b0e3e1c5c0ad874d17fe387470c402b803a087400880150122003404289b10e2e2ffc38f87e10072000421b83d700ae026c7d78d8900b500760c583c9001a0054009808901ae000200ac18b049d00360068014802f0fc415340058fc2150c6014001801a0014048805b0b8201b400a80010112004c01b8097002e007400880d5077200f401883a3000604ac1208f5900ee011c38f87170e3a3e4c3f08c1501160c5c074803301fe176a00ec0050002003400a8089043a004a00bc00d0122022400b8031002a004c10e801107722bb400680151ec6000a00bc00d002a0224009821d01a900160068037002a025c00c807d000a022c00b85d3003e00740428e970d4e01bc008812500b60154011c2250035007600680050116005400c8097002e174c00e808300dd0076006801900fa00040448037000a022c00b8023008e0fb404783a3003a028c249812300821084058801502da147c04a80971faa3c7401580a119aa016c07082710e6602e2015c0f92031008e0068e7f00290076044804715da0fb40474017801a00dc00a8001011200140458031002e0f3c00c80791dee0e8c6dc87830f122ffc3988c15016e41940374017810a087c5ac83c88017055c0174005800200dc02d808906be006403e83f10922089400d818d043e007a000c00b003e001404280370002024400c807d002e011c00e802d0021005e006800b0002024400c81130029002e000821f01210006002803700020034042800b002200e409680670116124400a8071012e016c2e080770e3e1c5c38e875b1f2630540238ce900be0fec6e28813075e0cec01984f1045a055c4a480dd20820844109880d1496006c00b81b705b201bc1a5827d009e38bc01a807d021a0324183400b801a022c2488015009235bc0a48223027a00c402d80510016026c2e080470e8e0d841f587a2800b000401b805b001a022c002821d0022008c2488015012e00fc01581cb008d00ae021809106c20fac01582cc808700642ad8e0b00fa006c0f38046807f00340028015007e024400c8e0b00f100fe00680310116001410e8011004610fc0268491012a005404b85d10006090401f8047075e0cec71e8459194a0e1414583c5078e14d4046897103062014019403f86c20fac166803b004b085c00d4005887e022c248800500320244012801107b63cd471e8535008e0d841f580fc804b001400c8091087e0134045849100ea008c0128385075e011c1b083eb00b60b3401d801b1ada0f22012c023000a0064048853501b60064048808b0bae1f7c60a8ce90085008e095835b192600c2002c00d003e022c248801500fa001402f83fb075e382c1ce80910ad6068402d4005811601f41f8843f0922011c1b08005012216ec01185351e6a3abc008804300c6019c28386b30d1601a2011c3f1092203f2002c04700fa10fc706855b020617c40318207000e188c2b688ea8003003400a8071012a) (ReplayFast.packedGroup 0 0x2000c0188525000a024406d801700020074002800d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27751 : (runProg 6 (evenMask 217) (s27751,get4 s27751 0) p27751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h56 h68 h85 h86 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1033,(R (R Z6734 u4 4) u68 68),Z1033,Z1033⟩,(R u101 Z2000 101),(R Z2857 u120 120)⟩,⟨⟨Z343,Z4648,Z343,Z343⟩,⟨Z1347,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z1347,Z1347⟩,(R u108 Z2269 108),(R u121 Z3149 121)⟩,⟨⟨Z628,(R (R Z5747 u56 56) u120 120),Z628,Z628⟩,⟨(R u94 (R u86 Z1544 86) 94),Z6926,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,Z2434,(R Z3316 u120 120)⟩,⟨⟨Z772,(R (R Z6022 u4 4) u68 68),Z772,Z772⟩,⟨Z1760,Z7447,Z1760,Z1760⟩,Z2642,Z3620⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1137 86),(R (R Z6752 u4 4) u68 68),(R u86 Z1137 86),(R u86 Z1137 86)⟩,Z2135,(R u57 Z2948 57)⟩,⟨⟨Z406,(R (R Z4716 u56 56) u120 120),Z406,Z406⟩,⟨(R u91 Z1384 91),(R (R Z6839 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2313 101),Z3198⟩,⟨⟨Z676,(R (R Z5849 u56 56) u120 120),Z676,Z676⟩,⟨(R u91 Z1591 91),Z7029,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2471,Z3380⟩,⟨⟨Z809,(R Z6318 u104 104),Z809,Z809⟩,⟨Z1817,(R Z7540 u104 104),Z1817,Z1817⟩,Z2677,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4304,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R (R Z6773 u4 4) u68 68),Z1184,Z1184⟩,(R u108 Z2159 108),(R u121 Z2981 121)⟩,⟨⟨Z507,Z5087,Z507,Z507⟩,⟨(R u27 Z1402 27),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2351 u38 38),Z3247⟩,⟨⟨(R u94 Z707 94),(R (R Z5960 u4 4) u68 68),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1640,Z7190,Z1640,Z1640⟩,Z2558,Z3443⟩,⟨⟨(R Z878 u85 85),(R Z6538 u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1889 101),Z7654,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u37 Z2710 37),Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4520,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1232,(R (R Z6791 u4 4) u68 68),Z1232,Z1232⟩,(R u108 Z2252 108),(R u108 Z3095 108)⟩,⟨⟨Z565,(R (R Z5378 u56 56) u120 120),Z565,Z565⟩,⟨(R Z1470 u30 30),(R (R Z6880 u4 4) u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2388,Z3277⟩,⟨⟨Z752,(R (R Z5993 u4 4) u68 68),Z752,Z752⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7280,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2589,Z3563⟩,⟨⟨(R u91 Z973 91),(R (R Z6716 u4 4) u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),(R Z7810 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u86 Z2797 86),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1039 u68 68),(R (R Z6739 u4 4) u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R (R Z2032 u38 38) u56 56),(R u121 Z2932 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4660 u56 56) u120 120),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1363 27),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2273 108),Z3166⟩,⟨⟨Z643,(R (R Z5770 u56 56) u120 120),Z643,Z643⟩,⟨Z1553,Z6940,Z1553,Z1553⟩,Z2439,Z3325⟩,⟨⟨Z776,Z6046,Z776,Z776⟩,⟨Z1765,(R Z7463 u104 104),Z1765,Z1765⟩,Z2647,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u86 Z1141 86) 94),(R (R Z6758 u4 4) u68 68),(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,(R Z2141 u44 44),(R u57 Z2952 57)⟩,⟨⟨(R u65 Z441 65),Z4724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1389 91),(R (R Z6844 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2322 101),(R u94 Z3202 94)⟩,⟨⟨Z684,(R (R Z5864 u56 56) u120 120),Z684,Z684⟩,⟨(R u91 Z1598 91),(R Z7097 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u108 Z2480 108),Z3390⟩,⟨⟨Z822,Z6400,Z822,Z822⟩,⟨Z1824,Z7562,Z1824,Z1824⟩,Z2688,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4396,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u85 85),(R (R Z6777 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2170,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z511,Z5175,Z511,Z511⟩,⟨(R u91 Z1422 91),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2361,Z3259⟩,⟨⟨(R u94 Z711 94),(R (R Z5970 u4 4) u68 68),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1644 94),(R Z7207 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2571,Z3488⟩,⟨⟨(R Z906 u22 22),Z6564,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1894 101),(R Z7733 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2734 101),Z3752⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4544,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6796 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2256 108),Z3100⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z5404 u56 56) u120 120),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z6891,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,Z2406,(R Z3288 u56 56)⟩,⟨⟨Z757,(R (R (R Z5997 u4 4) u68 68) u104 104),Z757,Z757⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7308,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2593,Z3569⟩,⟨⟨Z989,(R (R Z6721 u4 4) u68 68),Z989,Z989⟩,(R u37 Z1962 37),(R Z2827 u56 56),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1065 u22 22),(R (R Z6744 u4 4) u68 68),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨(R u8 Z357 8),(R (R Z4680 u56 56) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1374 27),(R (R Z6820 u4 4) u68 68),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u37 Z2278 37),(R Z3181 u30 30)⟩,⟨⟨Z666,(R (R Z5784 u56 56) u120 120),Z666,Z666⟩,⟨(R u27 Z1560 27),Z6972,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2449,Z3337⟩,⟨⟨Z784,(R Z6070 u104 104),Z784,Z784⟩,⟨Z1787,Z7482,Z1787,Z1787⟩,Z2656,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R (R Z6762 u4 4) u68 68),Z1152,Z1152⟩,Z2148,(R u121 Z2973 121)⟩,⟨⟨Z459,Z4920,Z459,Z459⟩,⟨Z1394,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1394,Z1394⟩,Z2335,Z3211⟩,⟨⟨Z699,(R (R Z5871 u56 56) u120 120),Z699,Z699⟩,⟨Z1626,Z7133,Z1626,Z1626⟩,(R u121 Z2529 121),Z3417⟩,⟨⟨(R Z827 u72 72),(R (R Z6418 u85 85) u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1847,(R Z7593 u85 85),Z1847,Z1847⟩,(R Z2696 u120 120),Z3713⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4428,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1200 u85 85),(R (R Z6781 u4 4) u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2197 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z5188 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R (R Z6872 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2376,Z3264⟩,⟨⟨Z715,(R (R (R Z5978 u4 4) u68 68) u85 85),Z715,Z715⟩,⟨(R u94 Z1648 94),Z7232,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2579,Z3512⟩,⟨⟨(R u86 Z922 86),Z6600,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 Z1899 101),Z7764,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2753,Z3757⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4576 u56 56) u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6801 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2261 108),(R u57 Z3117 57)⟩,⟨⟨(R u108 Z598 108),(R (R Z5547 u56 56) u120 120),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z6907,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2416,Z3297⟩,⟨⟨Z761,(R (R Z6006 u4 4) u68 68),Z761,Z761⟩,⟨Z1726,Z7340,Z1726,Z1726⟩,Z2623,Z3578⟩,⟨⟨(R Z1013 u4 4),(R (R Z6726 u4 4) u68 68),(R Z1013 u4 4),(R Z1013 u4 4)⟩,(R u37 Z1972 37),Z2845,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1133 86),(R (R Z6748 u4 4) u68 68),(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z2112,(R u121 Z2942 121)⟩,⟨⟨(R u8 Z367 8),(R (R Z4696 u56 56) u120 120),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1380 91),(R (R Z6825 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2304 101),(R u94 Z3193 94)⟩,⟨⟨Z671,(R (R Z5819 u56 56) u120 120),Z671,Z671⟩,⟨(R u91 Z1584 91),(R Z7010 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u108 Z2462 108),Z3373⟩,⟨⟨(R u8 Z794 8),Z6194,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1812,Z7502,Z1812,Z1812⟩,(R Z2668 u56 56),Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4272,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,(R (R Z6767 u4 4) u68 68),Z1180,Z1180⟩,(R u108 Z2155 108),(R u121 Z2977 121)⟩,⟨⟨Z481,Z5077,Z481,Z481⟩,⟨(R u27 Z1398 27),(R (R Z6853 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2342,Z3240⟩,⟨⟨(R u94 Z703 94),(R (R Z5956 u4 4) u68 68),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1630 u30 30),(R Z7180 u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2547,Z3434⟩,⟨⟨(R u1 Z836 1),(R Z6448 u85 85),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1880 37),(R Z7644 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2700,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4468,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1218 8),(R (R Z6787 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2205 108),(R Z3076 u44 44)⟩,⟨⟨(R u91 Z554 91),(R (R Z5294 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R (R Z6876 u4 4) u68 68),Z1447,Z1447⟩,Z2380,Z3270⟩,⟨⟨Z726,(R (R Z5983 u4 4) u68 68),Z726,Z726⟩,⟨Z1652,(R Z7270 u104 104),Z1652,Z1652⟩,Z2584,Z3522⟩,⟨⟨(R u27 Z941 27),Z6708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1937 101),Z7789,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3810⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4608 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1330 u30 30),(R (R Z6805 u4 4) u68 68),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u108 Z2265 108),(R u121 Z3137 121)⟩,⟨⟨(R u108 Z610 108),(R (R Z5689 u56 56) u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1539 94),Z6917,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2430,(R Z3312 u120 120)⟩,⟨⟨Z766,(R (R Z6014 u4 4) u68 68),Z766,Z766⟩,⟨(R Z1737 u38 38),(R Z7375 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2632,Z3613⟩,⟨⟨Z1022,(R (R Z6730 u4 4) u68 68),Z1022,Z1022⟩,(R u101 Z1996 101),(R Z2853 u120 120),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1036 u68 68),(R (R (R Z6735 u4 4) u68 68) u85 85),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R Z2009 u104 104),(R u57 Z2929 57)⟩,⟨⟨(R Z347 u72 72),Z4652,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1348,(R (R (R Z6812 u4 4) u68 68) u85 85),Z1348,Z1348⟩,(R u108 Z2270 108),Z3155⟩,⟨⟨Z637,(R (R Z5748 u56 56) u120 120),Z637,Z637⟩,⟨(R u94 Z1545 94),Z6930,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2435,Z3317⟩,⟨⟨Z773,(R (R Z6024 u4 4) u68 68),Z773,Z773⟩,⟨Z1761,Z7450,Z1761,Z1761⟩,Z2644,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u86 Z1138 86) 94),(R (R Z6754 u4 4) u68 68),(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,Z2136,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z411 1),(R (R Z4717 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1385 91),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2316 101),(R u94 Z3199 94)⟩,⟨⟨Z678,(R (R Z5859 u56 56) u120 120),Z678,Z678⟩,⟨(R u91 Z1592 91),Z7041,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u108 Z2473 108),Z3382⟩,⟨⟨Z813,(R Z6370 u104 104),Z813,Z813⟩,⟨Z1818,(R Z7541 u104 104),Z1818,Z1818⟩,Z2682,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4312,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z6774 u4 4) u68 68),Z1193,Z1193⟩,Z2160,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z508,(R (R Z5144 u56 56) u120 120),Z508,Z508⟩,⟨(R u27 Z1403 27),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2353 u38 38),Z3251⟩,⟨⟨Z708,(R (R Z5962 u4 4) u68 68),Z708,Z708⟩,⟨Z1641,Z7192,Z1641,Z1641⟩,Z2560,Z3446⟩,⟨⟨Z883,Z6556,Z883,Z883⟩,⟨(R u101 Z1890 101),(R Z7661 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u37 Z2716 37),Z3747⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1238 86),(R (R Z6792 u4 4) u68 68),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u108 Z2253 108),Z3096⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z5386 u56 56) u120 120),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u94 Z1476 94),(R (R Z6881 u4 4) u68 68),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2394,Z3280⟩,⟨⟨Z753,(R (R Z5994 u4 4) u68 68),Z753,Z753⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7281,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2590,Z3564⟩,⟨⟨(R u91 Z977 91),(R (R Z6717 u4 4) u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),(R Z7811 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u86 Z2799 86),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u68 68),(R (R (R Z6740 u4 4) u68 68) u104 104),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u57 Z2067 57),(R u121 Z2933 121)⟩,⟨⟨Z352,Z4664,Z352,Z352⟩,⟨(R u27 Z1364 27),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u108 Z2274 108),Z3172⟩,⟨⟨Z644,(R (R Z5775 u56 56) u120 120),Z644,Z644⟩,⟨(R u27 Z1554 27),(R Z6961 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2443,Z3326⟩,⟨⟨Z777,(R Z6050 u85 85),Z777,Z777⟩,⟨Z1772,(R Z7467 u104 104),Z1772,Z1772⟩,Z2649,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),(R (R Z6759 u4 4) u68 68),(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,(R u108 Z2144 108),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),Z4728,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),(R (R Z6845 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2325,(R u94 Z3203 94)⟩,⟨⟨Z686,(R (R Z5865 u56 56) u120 120),Z686,Z686⟩,⟨Z1603,Z7108,Z1603,Z1603⟩,(R Z2485 u104 104),Z3412⟩,⟨⟨(R Z824 u72 72),(R Z6410 u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1830,(R Z7568 u85 85),Z1830,Z1830⟩,Z2693,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4404,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u85 85),(R (R Z6778 u4 4) u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2188,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u27 Z518 27),Z5177,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R (R Z6869 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2367,Z3260⟩,⟨⟨Z712,(R (R Z5972 u4 4) u68 68),Z712,Z712⟩,⟨(R u94 Z1645 94),(R Z7215 u85 85),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2573,Z3491⟩,⟨⟨(R Z908 u22 22),(R Z6570 u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1895 101),(R Z7742 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2738 101),Z3754⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4548,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6797 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2257 108),Z3105⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z5408 u56 56) u120 120),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u94 Z1530 94),Z6901,(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2407,Z3291⟩,⟨⟨Z758,(R (R (R Z5998 u4 4) u68 68) u104 104),Z758,Z758⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7312 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2594,Z3570⟩,⟨⟨Z1002,(R (R Z6722 u4 4) u68 68),Z1002,Z1002⟩,(R u37 Z1969 37),(R Z2829 u56 56),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1066 u22 22),(R (R Z6745 u4 4) u68 68),(R Z1066 u22 22),(R Z1066 u22 22)⟩,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u8 Z361 8),Z4684,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1377 27),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2285 37),Z3187⟩,⟨⟨Z668,(R (R Z5785 u56 56) u120 120),Z668,Z668⟩,⟨(R u27 Z1565 27),Z6976,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2450,Z3339⟩,⟨⟨(R u8 Z785 8),Z6094,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1788,(R Z7489 u85 85),Z1788,Z1788⟩,Z2657,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4175 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1155,(R (R Z6764 u4 4) u68 68),Z1155,Z1155⟩,Z2150,(R u121 Z2974 121)⟩,⟨⟨Z471,(R (R Z4948 u56 56) u120 120),Z471,Z471⟩,⟨(R u27 Z1395 27),(R (R Z6850 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2336,Z3219⟩,⟨⟨(R u94 Z700 94),(R (R Z5953 u4 4) u68 68),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1627 u30 30),Z7135,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2537,Z3420⟩,⟨⟨(R Z828 u72 72),(R (R Z6420 u85 85) u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u108 Z1852 108),(R Z7595 u85 85),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2697,Z3715⟩⟩,⟨⟨⟨Z88,(R (R Z4456 u56 56) u120 120),Z88,Z88⟩,⟨Z1201,(R (R Z6783 u4 4) u68 68),Z1201,Z1201⟩,(R u108 Z2198 108),Z3052⟩,⟨⟨(R u91 Z546 91),(R (R Z5189 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),(R (R Z6873 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2377,Z3265⟩,⟨⟨(R u94 Z716 94),(R (R (R Z5980 u4 4) u68 68) u85 85),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1649,Z7235,Z1649,Z1649⟩,Z2581,Z3517⟩,⟨⟨(R u86 Z927 86),(R Z6618 u104 104),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 Z1901 101),(R Z7770 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2758,Z3763⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4584,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1307,(R (R Z6802 u4 4) u68 68),Z1307,Z1307⟩,(R u108 Z2262 108),(R u57 Z3118 57)⟩,⟨⟨Z603,(R (R Z5568 u56 56) u120 120),Z603,Z603⟩,⟨(R u94 Z1536 94),Z6911,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2418,Z3300⟩,⟨⟨Z763,(R (R Z6008 u4 4) u68 68),Z763,Z763⟩,⟨(R Z1733 u38 38),(R Z7362 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2626,Z3579⟩,⟨⟨(R Z1014 u4 4),(R (R Z6727 u4 4) u68 68),(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u37 Z1973 37),Z2847,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3887,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1134 86),(R (R Z6749 u4 4) u68 68),(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u8 Z368 8),Z4704,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1381 91),(R (R Z6826 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2307 101),(R u94 Z3194 94)⟩,⟨⟨Z672,(R (R Z5834 u56 56) u120 120),Z672,Z672⟩,⟨(R u91 Z1585 91),(R Z7015 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2465,Z3375⟩,⟨⟨(R u8 Z795 8),Z6196,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1813,Z7506,Z1813,Z1813⟩,(R Z2670 u56 56),Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4284,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z6769 u4 4) u68 68),Z1181,Z1181⟩,(R u108 Z2156 108),(R u121 Z2978 121)⟩,⟨⟨Z484,Z5082,Z484,Z484⟩,⟨(R u27 Z1399 27),(R (R Z6854 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2345,Z3241⟩,⟨⟨Z704,(R (R Z5957 u4 4) u68 68),Z704,Z704⟩,⟨Z1631,Z7182,Z1631,Z1631⟩,Z2553,Z3436⟩,⟨⟨(R u1 Z842 1),Z6454,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1883 37),Z7646,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u37 Z2703 37),Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4500 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z6788 u4 4) u68 68),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,Z2222,(R Z3077 u44 44)⟩,⟨⟨(R u91 Z555 91),(R (R Z5336 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1461,(R (R Z6877 u4 4) u68 68),Z1461,Z1461⟩,Z2381,Z3271⟩,⟨⟨Z728,(R (R Z5984 u4 4) u68 68),Z728,Z728⟩,⟨Z1657,(R Z7271 u104 104),Z1657,Z1657⟩,Z2586,Z3524⟩,⟨⟨(R u27 Z945 27),(R (R Z6713 u4 4) u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1938 101),(R Z7803 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z2778 u22 22) u38 38),Z3811⟩⟩,⟨⟨⟨Z300,Z4616,Z300,Z300⟩,⟨Z1331,(R (R (R Z6806 u4 4) u68 68) u85 85),Z1331,Z1331⟩,(R u108 Z2266 108),(R u121 Z3142 121)⟩,⟨⟨(R Z612 u68 68),(R (R Z5713 u56 56) u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6920,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,Z2431,Z3313⟩,⟨⟨Z768,(R (R Z6016 u4 4) u68 68),Z768,Z768⟩,⟨Z1751,(R Z7426 u104 104),Z1751,Z1751⟩,Z2633,Z3614⟩,⟨⟨Z1026,(R (R Z6731 u4 4) u68 68),Z1026,Z1026⟩,(R u101 Z1997 101),(R Z2854 u120 120),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,(R (R Z6736 u4 4) u68 68),Z1037,Z1037⟩,(R u8 Z2018 8),(R u121 Z2930 121)⟩,⟨⟨(R Z348 u72 72),Z4656,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u94 Z1350 94),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u108 Z2271 108),Z3158⟩,⟨⟨Z640,(R (R Z5749 u56 56) u120 120),Z640,Z640⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6931,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2437,Z3321⟩,⟨⟨Z774,(R (R Z6026 u4 4) u68 68),Z774,Z774⟩,⟨Z1762,Z7459,Z1762,Z1762⟩,Z2645,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4108 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u86 Z1139 86) 94),(R (R Z6755 u4 4) u68 68),(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,(R Z2138 u44 44),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4719 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1387 91),(R (R Z6842 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2317 101),(R u94 Z3200 94)⟩,⟨⟨Z680,Z5860,Z680,Z680⟩,⟨(R u91 Z1596 91),Z7056,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u108 Z2474 108),Z3384⟩,⟨⟨Z815,(R Z6372 u104 104),Z815,Z815⟩,⟨Z1819,(R Z7542 u104 104),Z1819,Z1819⟩,Z2683,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4376,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,(R (R Z6775 u4 4) u68 68),Z1194,Z1194⟩,Z2161,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z509,Z5147,Z509,Z509⟩,⟨(R u27 Z1404 27),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2354 u38 38),Z3257⟩,⟨⟨(R u94 Z709 94),(R (R Z5966 u4 4) u68 68),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1642,Z7196,Z1642,Z1642⟩,Z2568,Z3447⟩,⟨⟨Z892,Z6560,Z892,Z892⟩,⟨(R u101 Z1891 101),Z7673,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u101 Z2729 101),Z3749⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4539 u56 56) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z6793 u4 4) u68 68) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u108 Z2254 108),(R u108 Z3097 108)⟩,⟨⟨(R Z588 u44 44),(R (R Z5393 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1483 94),(R (R Z6882 u4 4) u68 68),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2403,Z3283⟩,⟨⟨Z754,(R (R Z5995 u4 4) u68 68),Z754,Z754⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7282,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2591,Z3566⟩,⟨⟨(R u91 Z979 91),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),Z7835,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2800 u120 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u68 68),(R (R Z6742 u4 4) u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨⟨(R u8 Z355 8),Z4668,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1365 27),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2275 108),Z3175⟩,⟨⟨Z645,(R (R Z5779 u56 56) u120 120),Z645,Z645⟩,⟨(R u27 Z1558 27),(R (R Z6963 u85 85) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2444,Z3327⟩,⟨⟨Z778,Z6064,Z778,Z778⟩,⟨Z1773,Z7474,Z1773,Z1773⟩,Z2650,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z6760 u4 4) u68 68),Z1148,Z1148⟩,(R u108 Z2145 108),(R u57 Z2955 57)⟩,⟨⟨(R u65 Z450 65),Z4732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),(R (R Z6846 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2329,(R u94 Z3204 94)⟩,⟨⟨Z689,(R (R Z5869 u56 56) u120 120),Z689,Z689⟩,⟨Z1606,Z7112,Z1606,Z1606⟩,(R u121 Z2516 121),Z3413⟩,⟨⟨(R Z825 u72 72),(R Z6412 u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z7572 u85 85),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R Z2694 u120 120),Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4408 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1198 u85 85),(R (R Z6779 u4 4) u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2193 u44 44),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z5183 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R (R Z6870 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2368,Z3262⟩,⟨⟨(R u94 Z713 94),(R (R Z5974 u4 4) u68 68),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1646 94),Z7228,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2577,Z3495⟩,⟨⟨(R Z909 u22 22),(R Z6572 u104 104),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1896 101),(R Z7743 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2740 101),Z3755⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4552,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2258 108),(R u57 Z3106 57)⟩,⟨⟨Z592,(R (R Z5413 u56 56) u120 120),Z592,Z592⟩,⟨(R u94 Z1533 94),Z6902,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2411,Z3293⟩,⟨⟨Z759,(R (R (R Z5999 u4 4) u68 68) u104 104),Z759,Z759⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7333,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2600,Z3572⟩,⟨⟨Z1004,(R (R (R Z6723 u4 4) u68 68) u104 104),Z1004,Z1004⟩,(R u37 Z1970 37),(R Z2830 u56 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1067 u22 22),(R (R Z6746 u4 4) u68 68),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R u8 Z362 8),Z4688,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1378 91),(R (R Z6823 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2291 37),(R u94 Z3188 94)⟩,⟨⟨Z669,(R (R Z5798 u56 56) u120 120),Z669,Z669⟩,⟨(R u27 Z1566 27),(R Z6993 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2451,Z3341⟩,⟨⟨Z789,Z6100,Z789,Z789⟩,⟨Z1791,(R Z7491 u85 85),Z1791,Z1791⟩,Z2662,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4176 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,(R (R Z6765 u4 4) u68 68),Z1158,Z1158⟩,Z2152,(R u121 Z2975 121)⟩,⟨⟨Z475,(R (R Z5038 u56 56) u120 120),Z475,Z475⟩,⟨(R u27 Z1396 27),(R (R Z6851 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2339,Z3233⟩,⟨⟨Z701,(R (R Z5954 u4 4) u68 68),Z701,Z701⟩,⟨(R Z1628 u30 30),Z7173,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2541,Z3432⟩,⟨⟨(R Z829 u72 72),(R Z6426 u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u108 Z1858 108),(R (R Z7608 u85 85) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2698 u120 120),Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1207 8),(R (R Z6784 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u108 Z2201 108),Z3074⟩,⟨⟨(R u91 Z548 91),Z5191,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R (R Z6874 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2378,Z3267⟩,⟨⟨(R u94 Z717 94),(R (R Z5981 u4 4) u68 68),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1650,Z7251,Z1650,Z1650⟩,Z2582,Z3519⟩,⟨⟨Z933,(R Z6622 u104 104),Z933,Z933⟩,⟨(R u101 Z1904 101),(R Z7771 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R Z2774 u38 38) u56 56),Z3795⟩⟩,⟨⟨⟨Z247,Z4588,Z247,Z247⟩,⟨Z1327,(R (R Z6803 u4 4) u68 68),Z1327,Z1327⟩,(R u108 Z2263 108),(R u121 Z3132 121)⟩,⟨⟨(R u108 Z604 108),(R (R Z5634 u56 56) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z6915,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,Z2427,Z3302⟩,⟨⟨Z764,(R (R Z6010 u4 4) u68 68),Z764,Z764⟩,⟨(R Z1734 u38 38),Z7365,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2627,Z3591⟩,⟨⟨(R Z1015 u4 4),(R (R Z6728 u4 4) u68 68),(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u37 Z1974 37),Z2850,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3890,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u86 Z1135 86) 94),(R (R Z6750 u4 4) u68 68),(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,Z2124,(R u121 Z2945 121)⟩,⟨⟨(R u8 Z369 8),Z4708,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1382 91),(R (R Z6827 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2310 101),Z3196⟩,⟨⟨Z673,(R (R Z5847 u56 56) u120 120),Z673,Z673⟩,⟨(R u91 Z1586 91),Z7025,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2467 108),Z3376⟩,⟨⟨Z804,Z6210,Z804,Z804⟩,⟨Z1814,(R Z7523 u104 104),Z1814,Z1814⟩,Z2675,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4299 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,(R (R Z6770 u4 4) u68 68),Z1182,Z1182⟩,(R u108 Z2157 108),(R u121 Z2979 121)⟩,⟨⟨Z492,(R (R Z5084 u56 56) u120 120),Z492,Z492⟩,⟨(R u27 Z1400 27),(R (R Z6855 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2348,Z3245⟩,⟨⟨(R u94 Z705 94),(R (R Z5958 u4 4) u68 68),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1632 u30 30),Z7186,(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2554,Z3437⟩,⟨⟨(R u65 Z859 65),Z6456,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),Z7649,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u37 Z2706 37),Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1228 86),(R (R Z6789 u4 4) u68 68),(R u86 Z1228 86),(R u86 Z1228 86)⟩,(R u108 Z2250 108),(R u108 Z3090 108)⟩,⟨⟨(R u91 Z557 91),(R (R Z5369 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1467,(R (R Z6878 u4 4) u68 68),Z1467,Z1467⟩,Z2382,Z3274⟩,⟨⟨Z739,(R (R Z5990 u4 4) u68 68),Z739,Z739⟩,⟨Z1659,Z7278,Z1659,Z1659⟩,Z2587,Z3525⟩,⟨⟨(R u91 Z967 91),(R (R Z6714 u4 4) u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),(R Z7806 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3813⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4620,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u94 Z1344 94),(R (R (R Z6808 u4 4) u68 68) u85 85),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u108 Z2267 108),(R u121 Z3143 121)⟩,⟨⟨Z618,(R (R Z5734 u56 56) u120 120),Z618,Z618⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6922,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2432,(R Z3314 u120 120)⟩,⟨⟨Z770,(R (R Z6018 u4 4) u68 68),Z770,Z770⟩,⟨Z1752,Z7428,Z1752,Z1752⟩,Z2639,Z3616⟩,⟨⟨Z1028,(R (R Z6732 u4 4) u68 68),Z1028,Z1028⟩,(R u101 Z1998 101),(R Z2855 u120 120),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1038 u68 68),(R (R Z6738 u4 4) u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u8 Z2029 8),(R u121 Z2931 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z4657 u56 56) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1357,(R (R (R Z6814 u4 4) u68 68) u85 85),Z1357,Z1357⟩,(R u108 Z2272 108),Z3161⟩,⟨⟨Z642,Z5768,Z642,Z642⟩,⟨(R u94 Z1549 94),Z6936,(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2438,Z3323⟩,⟨⟨Z775,(R (R Z6028 u4 4) u68 68),Z775,Z775⟩,⟨Z1763,(R Z7462 u104 104),Z1763,Z1763⟩,Z2646,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1140 86),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R Z2140 u44 44),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z437 65),(R (R Z4720 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),(R (R Z6843 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2320 101),Z3201⟩,⟨⟨Z682,(R (R Z5863 u56 56) u120 120),Z682,Z682⟩,⟨(R u91 Z1597 91),(R Z7087 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2477,Z3388⟩,⟨⟨Z819,Z6394,Z819,Z819⟩,⟨Z1821,(R Z7545 u104 104),Z1821,Z1821⟩,Z2687,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u85 85),(R (R Z6776 u4 4) u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2168,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z510,(R (R Z5174 u56 56) u120 120),Z510,Z510⟩,⟨(R u91 Z1421 91),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2355 u38 38),Z3258⟩,⟨⟨Z710,(R (R Z5968 u4 4) u68 68),Z710,Z710⟩,⟨(R u94 Z1643 94),Z7203,(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2570,Z3449⟩,⟨⟨(R Z905 u22 22),Z6562,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1892 101),Z7675,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u101 Z2732 101),Z3750⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4540 u56 56) u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6794 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2255 108),(R u108 Z3098 108)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z5399 u56 56) u120 120),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u94 Z1527 94),(R (R Z6883 u4 4) u68 68),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2404,(R Z3285 u56 56)⟩,⟨⟨Z755,(R (R Z5996 u4 4) u68 68),Z755,Z755⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7301,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2592,Z3568⟩,⟨⟨(R u91 Z980 91),(R (R Z6719 u4 4) u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z7836,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2806,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1063 u22 22),(R (R Z6743 u4 4) u68 68),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨⟨(R u8 Z356 8),Z4672,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1371 27),(R (R Z6819 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2276,(R Z3180 u30 30)⟩,⟨⟨Z665,(R (R Z5783 u56 56) u120 120),Z665,Z665⟩,⟨(R u27 Z1559 27),(R Z6966 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2445,Z3331⟩,⟨⟨Z783,Z6066,Z783,Z783⟩,⟨Z1786,Z7478,Z1786,Z1786⟩,Z2651,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R (R Z6761 u4 4) u68 68),Z1151,Z1151⟩,(R u108 Z2147 108),(R u57 Z2956 57)⟩,⟨⟨Z455,Z4916,Z455,Z455⟩,⟨(R u91 Z1393 91),(R (R Z6847 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2333,Z3205⟩,⟨⟨Z698,(R (R Z5870 u56 56) u120 120),Z698,Z698⟩,⟨Z1624,(R Z7129 u104 104),Z1624,Z1624⟩,(R u121 Z2525 121),Z3415⟩,⟨⟨Z826,(R Z6414 u85 85),Z826,Z826⟩,⟨(R u108 Z1846 108),(R (R Z7589 u85 85) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2695 u120 120),Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4412,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,(R (R (R Z6780 u4 4) u68 68) u85 85),Z1199,Z1199⟩,(R Z2194 u44 44),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z5187 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R (R Z6871 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2371,Z3263⟩,⟨⟨(R u94 Z714 94),(R (R Z5976 u4 4) u68 68),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1647 94),Z7229,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2578,Z3496⟩,⟨⟨(R u86 Z920 86),Z6594,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u101 Z1898 101),(R Z7745 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2748 u85 85),Z3756⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4572,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6800 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2260 108),(R u57 Z3112 57)⟩,⟨⟨(R u108 Z595 108),(R (R Z5414 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z6905,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,Z2414,Z3296⟩,⟨⟨Z760,(R (R (R Z6000 u4 4) u68 68) u104 104),Z760,Z760⟩,⟨Z1712,Z7334,Z1712,Z1712⟩,Z2621,Z3574⟩,⟨⟨(R Z1012 u4 4),(R (R Z6725 u4 4) u68 68),(R Z1012 u4 4),(R Z1012 u4 4)⟩,(R u37 Z1971 37),(R Z2831 u56 56),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u94 (R u86 Z1132 86) 94),(R (R Z6747 u4 4) u68 68),(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R u8 Z363 8),Z4692,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1379 91),(R (R Z6824 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2299,Z3192⟩,⟨⟨Z670,(R (R Z5813 u56 56) u120 120),Z670,Z670⟩,⟨(R u27 Z1571 27),Z6995,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2455,Z3372⟩,⟨⟨(R u8 Z791 8),Z6132,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1799,(R (R Z7493 u85 85) u104 104),Z1799,Z1799⟩,Z2667,Z3658⟩⟩,⟨⟨⟨Z35,(R (R Z4240 u56 56) u120 120),Z35,Z35⟩,⟨Z1164,(R (R (R Z6766 u4 4) u68 68) u85 85),Z1164,Z1164⟩,(R u108 Z2154 108),(R u121 Z2976 121)⟩,⟨⟨Z478,(R (R Z5053 u56 56) u120 120),Z478,Z478⟩,⟨(R u27 Z1397 27),(R (R Z6852 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2341,Z3239⟩,⟨⟨Z702,(R (R Z5955 u4 4) u68 68),Z702,Z702⟩,⟨(R Z1629 u30 30),Z7178,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2544,Z3433⟩,⟨⟨Z830,(R Z6442 u85 85),Z830,Z830⟩,⟨(R (R Z1867 u68 68) u104 104),Z7643,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R Z2699 u120 120),Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4464,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1209 8),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u108 Z2203 108),(R Z3075 u44 44)⟩,⟨⟨(R u91 Z550 91),(R (R Z5204 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,(R (R Z6875 u4 4) u68 68),Z1446,Z1446⟩,Z2379,Z3268⟩,⟨⟨Z724,(R (R Z5982 u4 4) u68 68),Z724,Z724⟩,⟨Z1651,(R Z7266 u104 104),Z1651,Z1651⟩,Z2583,Z3521⟩,⟨⟨Z936,(R Z6624 u104 104),Z936,Z936⟩,⟨(R u101 Z1936 101),(R Z7774 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3799⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4596,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1329 u30 30),(R (R Z6804 u4 4) u68 68),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u108 Z2264 108),(R u121 Z3136 121)⟩,⟨⟨(R u108 Z607 108),(R (R Z5649 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1538 94),Z6916,(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2429,(R Z3311 u120 120)⟩,⟨⟨Z765,(R (R Z6012 u4 4) u68 68),Z765,Z765⟩,⟨(R Z1735 u38 38),(R Z7371 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2630,Z3593⟩,⟨⟨Z1019,(R (R Z6729 u4 4) u68 68),Z1019,Z1019⟩,(R u101 Z1995 101),Z2852,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u86 Z1136 86) 94),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,Z2126,(R u57 Z2947 57)⟩,⟨⟨(R u8 Z373 8),(R (R Z4712 u56 56) u120 120),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1383 91),(R (R Z6828 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2311 101),(R u94 Z3197 94)⟩,⟨⟨Z675,(R (R Z5848 u56 56) u120 120),Z675,Z675⟩,⟨(R u91 Z1590 91),Z7026,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u108 Z2468 108),Z3378⟩,⟨⟨Z807,Z6254,Z807,Z807⟩,⟨Z1815,Z7529,Z1815,Z1815⟩,Z2676,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4300 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1183,(R (R (R Z6771 u4 4) u68 68) u104 104),Z1183,Z1183⟩,(R u108 Z2158 108),(R u121 Z2980 121)⟩,⟨⟨Z506,Z5086,Z506,Z506⟩,⟨(R u27 Z1401 27),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2350 u38 38),Z3246⟩,⟨⟨Z706,(R (R Z5959 u4 4) u68 68),Z706,Z706⟩,⟨(R u94 Z1635 94),Z7187,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2557,Z3441⟩,⟨⟨(R u65 Z866 65),Z6536,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7650,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u37 Z2708 37),Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4516,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1229 86),(R (R Z6790 u4 4) u68 68),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u108 Z2251 108),(R u108 Z3092 108)⟩,⟨⟨Z560,Z5376,Z560,Z560⟩,⟨(R Z1469 u30 30),(R (R Z6879 u4 4) u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2385,Z3276⟩,⟨⟨Z751,(R (R Z5992 u4 4) u68 68),Z751,Z751⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7279,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2588,Z3550⟩,⟨⟨(R u91 Z971 91),(R (R Z6715 u4 4) u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),(R Z7807 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2784,Z3814⟩⟩,⟨⟨⟨Z326,(R (R Z4636 u56 56) u120 120),Z326,Z326⟩,⟨(R u94 Z1345 94),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u108 Z2268 108),(R u121 Z3144 121)⟩,⟨⟨Z621,(R (R Z5743 u56 56) u120 120),Z621,Z621⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6924 u104 104),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,Z2433,(R Z3315 u120 120)⟩,⟨⟨Z771,(R (R Z6020 u4 4) u68 68),Z771,Z771⟩,⟨Z1759,Z7429,Z1759,Z1759⟩,Z2641,Z3619⟩,⟨⟨Z1030,(R (R Z6733 u4 4) u68 68),Z1030,Z1030⟩,(R u101 Z1999 101),(R Z2856 u120 120),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27751 ok27751)
