import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s43143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389566517) (lf 9445795892225754628108) (lf 155653)) (node (lf 1859747) (lf 3309933) (lf 1859747) (lf 1859747)) (node (lf 8523341855) (lf 9150449837458353291292) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976811344028) (lf 135800424103968) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 3288457229) (lf 114852675792886373586534460) (lf 7231916391796985692180) (lf 3288457229)) (node (lf 8560118009301034123428) (lf 1035935127148740636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 9297969753449839362088) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971941) (lf 87970459942926) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10330428900450345598996) (lf 1157564759124410560) (lf 990879885126238240) (lf 10330428900450345598996)) (node (lf 401455) (lf 1026927929504596020) (lf 401455) (lf 401455)) (node (lf 16040714439) (lf 7896071253637961613364) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738633) (lf 11811815472) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 52229017165851) (lf 3277117) (lf 990899676335603772) (lf 52229017165851)) (node (lf 3825639465) (lf 9297933715856727310360) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 12013748250) (lf 16711868617) (lf 16711868617)) (node (lf 69826438291503) (lf 666609716033650700) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1597603) (lf 974951) (lf 8117288046444081840142) (lf 1597603)) (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862469153) (lf 8265105201110486532124) (lf 70922862469153) (lf 70922862469153)) (node (lf 140202699612375) (lf 130853897093180) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403094675) (lf 115457138711704186634747966) (lf 1071938082557263892) (lf 10403094675)) (node (lf 26941055082509) (lf 1134993975838007326) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 8412724196293774934056) (lf 15638012103) (lf 15638012103)) (node (lf 134706081112293) (lf 96766955749396) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 85232590957988797898440714) (lf 3162383) (lf 8191345248612301635616) (lf 85232590957988797898440714)) (node (lf 97318457409704) (lf 954870336271843392) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430150867) (lf 9150539925943575281722) (lf 14430150867) (lf 14430150867)) (node (lf 136904835670185) (lf 13153992772) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 122608365609119) (lf 3211591) (lf 1071964470836330564) (lf 122608365609119)) (node (lf 12416524441) (lf 6346436651858344083484) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 1466448) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 7449976913) (lf 7305631306099873546252) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1105927) (lf 141303956185273) (lf 882783597659455502) (lf 1105927)) (node (lf 8412526040113757855876) (lf 3506559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231053472) (lf 8412471989217083588638) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332555735073) (lf 129754385449040) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 86321931657363) (lf 2105473) (lf 7231916395095520575514) (lf 86321931657363)) (node (lf 130304007577765) (lf 1144021519011135528) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 7084387488397454164012) (lf 1794243) (lf 1794243)) (node (lf 1892455) (lf 10335420442) (lf 1892455) (lf 1892455))) (node (node (lf 33537051025429) (lf 3244315) (lf 882795692287361060) (lf 33537051025429)) (node (lf 93091568025198314593337364) (lf 1008922877850550356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 9372081002112122585152) (lf 14295916693) (lf 14295916693)) (node (lf 16846282987) (lf 15570108496) (lf 16846282987) (lf 16846282987))) (node (node (lf 2214846489) (lf 3408215) (lf 8781650087062056714310) (lf 2214846489)) (node (lf 68723839311931) (lf 7084324429206577840156) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846151899) (lf 1112473779751305228) (lf 16846151899) (lf 16846151899)) (node (lf 7047094321) (lf 8117360102938608271372) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 94568470126724) (lf 17114816731) (lf 8707863079980758712334) (lf 94568470126724)) (node (lf 1384489) (lf 1035935126880305176) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 8265096195010743402526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564941984) (lf 84671790792716) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5838675991) (lf 70926889394241) (lf 1153006175592775706) (lf 5838675991)) (node (lf 131403519221903) (lf 878307492130979886) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 9298113870836938735660) (lf 13758931085) (lf 13758931085)) (node (lf 9076870068535266164902) (lf 129753110380576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88521223397517) (lf 3457327) (lf 8560172052492199690288) (lf 88521223397517)) (node (lf 1564857) (lf 1144037463741677664) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672326) (lf 9298167936022699835476) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104127590573) (lf 130857722298476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 123708011454623) (lf 3514795) (lf 1153052355081388112) (lf 123708011454623)) (node (lf 68723570745373) (lf 9297942725255005323292) (lf 68723570745373) (lf 68723570745373)) (node (lf 105180088500219139439820828) (lf 98415820800014) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056439) (lf 8560181039900245147660) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 286739) (lf 16980582645) (lf 6493920524759159963662) (lf 286739)) (node (lf 55528357437477) (lf 3441009) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 7896107269240841109532) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 98417297195044) (lf 1826911) (lf 1826911))) (node (node (lf 5436219407) (lf 141304224719085) (lf 990873288056471572) (lf 5436219407)) (node (lf 1044936280432255140) (lf 878294296917508126) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7896134315035445444742) (lf 9150422822457658785832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328745918501) (lf 107761669537806) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 88520954929301) (lf 1157563659344150720) (lf 882793493264105504) (lf 88520954929301)) (node (lf 4362477613) (lf 1144021519816441908) (lf 4362477613) (lf 4362477613)) (node (lf 16040714383) (lf 8412616116499787612212) (lf 16040714383) (lf 16040714383)) (node (lf 8121032745) (lf 129754184122416) (lf 8121032745) (lf 8121032745))) (node (node (lf 52228882915351) (lf 3408193) (lf 1153029265336860732) (lf 52228882915351)) (node (lf 4362543129) (lf 6198817663272125448220) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 10738393120) (lf 16711950549) (lf 16711950549)) (node (lf 140203773485231) (lf 8781316788803793485836) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 2483134469) (lf 2023655) (lf 8191093037137563779086) (lf 2483134469)) (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 9150593952646429409308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9371954918371161194654) (lf 1112510067393658948) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7748434236364146507923) (lf 141304358985951) (lf 9445723839029763080212) (lf 7748434236364146507923)) (node (lf 59926672416781) (lf 878297596123529256) (lf 59926672416781) (lf 59926672416781)) (node (lf 745549) (lf 9150611973642008690728) (lf 745549) (lf 745549)) (node (lf 134705812644005) (lf 9932767252) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 120409073901723) (lf 3227925) (lf 9445723845626832846880) (lf 120409073901723)) (node (lf 434227) (lf 1035935129564659776) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 9150611983537613340730) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117020816129196200) (lf 129755526299716) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 122606218076303) (lf 3162443) (lf 9445723865418042146884) (lf 122606218076303)) (node (lf 1531963) (lf 7379454319987958022172) (lf 1531963) (lf 1531963)) (node (lf 6376104027) (lf 14899634270) (lf 6376104027) (lf 6376104027)) (node (lf 7449944113) (lf 8560009903114404757516) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 10134610055) (lf 2056315) (lf 8191246159524894654478) (lf 10134610055)) (node (lf 6912548903) (lf 878287699444989976) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 140754065293392) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 117108525703317) (lf 70927023841345) (lf 990876586591354906) (lf 117108525703317)) (node (lf 1433647) (lf 878307491996762156) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 7822284272944942678060) (lf 5436448837) (lf 5436448837)) (node (lf 108203214755541699262988326) (lf 129752707727386) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 51131384569883) (lf 3522847) (lf 891802891542118436) (lf 51131384569883)) (node (lf 828761849185206420) (lf 1135023667417153620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443482325) (lf 9150548940839411433544) (lf 16443482325) (lf 16443482325)) (node (lf 1941613) (lf 122060555403356) (lf 1941613) (lf 1941613))) (node (node (lf 2214830105) (lf 3178845) (lf 1044956066809086032) (lf 2214830105)) (node (lf 33539064438813) (lf 8412490002516081475612) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675162) (lf 135799081762828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13577299093589848621104) (lf 8781442889593360089100) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 918828892453707908) (lf 2072701) (lf 693635710502256660) (lf 918828892453707908)) (node (lf 10920940892388331929636) (lf 878288799225069596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412670172896167502018) (lf 9371954882630858309662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 9395732492) (lf 15504023779) (lf 15504023779))) (node (node (lf 10268893331) (lf 8657838145) (lf 8781641055673546145818) (lf 10268893331)) (node (lf 16040583343) (lf 1008913530592428078) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097415308) (lf 9150593961442522431532) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66527500755045) (lf 11006345252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 121506572230797) (lf 3473717) (lf 8191246178216592326704) (lf 121506572230797)) (node (lf 1564851) (lf 1144039662764933220) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 9371981940512506298464) (lf 14967038163) (lf 14967038163)) (node (lf 1067481769849749676) (lf 6493893502061884063756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 123708011454617) (lf 3391845) (lf 9445795936206219739228) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 7379508363183486566428) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105181121531399715324264476) (lf 1153057303823384590) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056371) (lf 1062926485121794060) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1204357) (lf 16980549861) (lf 5903651735997144842254) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3359091) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9150485866255372320796) (lf 12819226783) (lf 12819226783)) (node (lf 52232909938719) (lf 1112496871911751728) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5436219425) (lf 9445872513900345131228) (lf 8117450179329202356244) (lf 5436219425)) (node (lf 12550774947) (lf 878304192522305566) (lf 12550774947) (lf 12550774947)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 122055320911886) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10805780629) (lf 3514795) (lf 9445615759235775758368) (lf 10805780629)) (node (lf 401449) (lf 963877535123947578) (lf 401449) (lf 401449)) (node (lf 6510223433) (lf 9372062981116543303732) (lf 6510223433) (lf 6510223433)) (node (lf 128108608659657) (lf 655420) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 88521357615255) (lf 3547567) (lf 1071977664975962172) (lf 88521357615255)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 12013928496) (lf 16711852185) (lf 16711852185)) (node (lf 1144045712696983758) (lf 693631312455745548) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 4630814725) (lf 113643749955258445950943288) (lf 7305703364793423233038) (lf 4630814725)) (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 9150611967044938924060) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 1112518863486812228) (lf 1843297) (lf 1843297))) (node (node (lf 46732801155093) (lf 141304358756543) (lf 720660606801412122) (lf 46732801155093)) (node (lf 59927477723149) (lf 900827139132686376) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291233317385855844362) (lf 7379508371979579588652) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 130307497435301) (lf 129752305074196) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 981886983818403986) (lf 3375385) (lf 7231916400593078714404) (lf 981886983818403986)) (node (lf 1482931) (lf 954873085252239432) (lf 1482931) (lf 1482931)) (node (lf 64327672045637) (lf 8265042170506912530496) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255283307) (lf 120959567364166) (lf 8255283307) (lf 8255283307))) (node (node (lf 7010483411371519295630) (lf 3293515) (lf 9445777908613570691140) (lf 7010483411371519295630)) (node (lf 11585104751532957909018) (lf 8412471988117571960860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376087635) (lf 15839158380) (lf 6376087635) (lf 6376087635)) (node (lf 8657936489) (lf 738667308729532428) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 13356032135) (lf 8523833451) (lf 990869989521752078) (lf 13356032135)) (node (lf 11342766215) (lf 878297595049787416) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 8412490003615593103390) (lf 1630403) (lf 1630403)) (node (lf 123710025212065) (lf 1112516666208354398) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 6641530511650192507012) (lf 8658083937) (lf 882790194729222170) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 1026927928967725100) (lf 11879702695) (lf 11879702695)) (node (lf 6241755205) (lf 9371810775139363586092) (lf 6241755205) (lf 6241755205)) (node (lf 131407277777095) (lf 96767761055776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 33537319477261) (lf 3375401) (lf 1062939679261327396) (lf 33537319477261)) (node (lf 516153) (lf 1117010368419266646) (lf 516153) (lf 516153)) (node (lf 16443416725) (lf 9150593976835685220424) (lf 16443416725) (lf 16443416725)) (node (lf 68726792478765) (lf 140752253354076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6509830169) (lf 3342685) (lf 1062971565098647632) (lf 6509830169)) (node (lf 35738221977629) (lf 9371720694350722990108) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 1112510063635562508) (lf 51133398294557) (lf 51133398294557)) (node (lf 958563) (lf 1044912086343712780) (lf 958563) (lf 958563)))) (node (node (node (lf 81605370723245044522893318) (lf 70926889361469) (lf 6493974571253223391252) (lf 81605370723245044522893318)) (node (lf 97318121824421) (lf 878300893853155356) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 6862963506918730334248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 120955675049996) (lf 15504007331) (lf 15504007331))) (node (node (lf 10671546515) (lf 141304358969569) (lf 8117306070738196004896) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 1135014320159031342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 9372080991117006307372) (lf 5436465167) (lf 5436465167)) (node (lf 7047274569) (lf 120957285662756) (lf 7047274569) (lf 7047274569))) (node (node (lf 121506572181645) (lf 3424567) (lf 1062946276331094064) (lf 121506572181645)) (node (lf 1564823) (lf 1135043458626453624) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 9150621013826612281444) (lf 14430036119) (lf 14430036119)) (node (lf 1957999) (lf 8117206980551277395980) (lf 1957999) (lf 1957999))) (node (node (lf 1008911880453079192) (lf 3359079) (lf 9445795942803289505896) (lf 1008911880453079192)) (node (lf 4362592303) (lf 7379535384781250838556) (lf 4362592303) (lf 4362592303)) (node (lf 139103053766813) (lf 1153057304226037780) (lf 139103053766813) (lf 139103053766813)) (node (lf 9224480056518695862450) (lf 8560280119092047478796) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1335431) (lf 16443547829) (lf 8117261024846317568014) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3539315) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356260913) (lf 8412670146501176623132) (lf 35738356260913) (lf 35738356260913)) (node (lf 105785658228184424664121374) (lf 107764152565820) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 5570207763) (lf 1139548161054703836) (lf 990873288056635412) (lf 5570207763)) (node (lf 128655344107682) (lf 1008913529518686238) (lf 128655344107682) (lf 128655344107682)) (node (lf 57729796874309) (lf 9371846801737359360040) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 140747018862606) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1269787) (lf 3244301) (lf 1044923081460154400) (lf 1269787)) (node (lf 106114751783081) (lf 1116999922454822970) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728595) (lf 8412616119798322495546) (lf 1728595) (lf 1728595)) (node (lf 128108608430249) (lf 15838576700) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88521357582479) (lf 3260741) (lf 990899676335702084) (lf 88521357582479)) (node (lf 16711622837) (lf 8412426952121298173980) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 16577495108) (lf 16711753881) (lf 16711753881)) (node (lf 1144045712428351662) (lf 8191048000041778364428) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 11074183301) (lf 17249018101) (lf 8560081961807954444302) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 3383707) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 9298275991627431346204) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010329681) (lf 1112519963132674118) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 83418980840616371656237074) (lf 9445881521099734106302) (lf 8560009910810986151962) (lf 83418980840616371656237074)) (node (lf 11611185293) (lf 1026927928699289640) (lf 11611185293) (lf 11611185293)) (node (lf 1925325) (lf 8486313016404165951532) (lf 1925325) (lf 1925325)) (node (lf 8707908163813707907236) (lf 96767358402586) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 18143888236557) (lf 3490073) (lf 8781442902787499622436) (lf 18143888236557)) (node (lf 1482805) (lf 1117002671837872200) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 9298167925027583557696) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 15906726115) (lf 130855172161606) (lf 15906726115) (lf 15906726115))) (node (node (lf 8191210140627843072142) (lf 3391829) (lf 1062958370958999622) (lf 8191210140627843072142)) (node (lf 1126004372998078618) (lf 9371702679952213475356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853203) (lf 17181335680) (lf 14832853203) (lf 14832853203)) (node (lf 8657936433) (lf 792710504258076684) (lf 8657936433) (lf 8657936433)))) (node (node (node (lf 221195) (lf 16980599019) (lf 1071934784022380558) (lf 221195)) (node (lf 11745419399) (lf 900827138058944536) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 8265006123018195828766) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821469) (lf 1153057309863182440) (lf 17248821469) (lf 17248821469))) (node (node (lf 7822230220957683957892) (lf 70926889590881) (lf 999883785980477466) (lf 7822230220957683957892)) (node (lf 97318524477583) (lf 1135014320024813612) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241755149) (lf 8486403088396713525292) (lf 6241755149) (lf 6241755149)) (node (lf 131407143297191) (lf 10738073632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 51129237020685) (lf 3506473) (lf 1062946276330930224) (lf 51129237020685)) (node (lf 516119) (lf 1035951072684589152) (lf 516119) (lf 516119)) (node (lf 9003002017000365523092) (lf 9371981927318366765128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792429613) (lf 140752387571806) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 106113677910173) (lf 3318163) (lf 1071984262045827152) (lf 106113677910173)) (node (lf 68723839311901) (lf 7895990175650529263644) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 1071955127001006092) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056437) (lf 8560172032700990390284) (lf 2056437) (lf 2056437)))) (node (node (node (lf 113261375774854) (lf 114852675792889672658419772) (lf 8117288049742616723476) (lf 113261375774854)) (node (lf 128104984289445) (lf 954870333855924252) (lf 128104984289445) (lf 128104984289445)) (node (lf 98530627489893313900199942) (lf 9150359772062875484200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162520133) (lf 130851279847436) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 14429642887) (lf 141304224751809) (lf 8117360113933724549152) (lf 14429642887)) (node (lf 3288719401) (lf 900827139937992756) (lf 3288719401) (lf 3288719401)) (node (lf 7449862223) (lf 8412616113201252728878) (lf 7449862223) (lf 7449862223)) (node (lf 57731273269289) (lf 140748495257636) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 990878240020267148) (lf 3440955) (lf 8707908134668730171440) (lf 990878240020267148)) (node (lf 2023575) (lf 6346391613663047041048) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 16577036300) (lf 14430150809) (lf 14430150809)) (node (lf 8523735143) (lf 5903624713299868942348) (lf 8523735143) (lf 8523735143))) (node (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 9150422815860589019164) (lf 4228341791) (lf 4228341791)) (node (lf 139103322218653) (lf 1112485875721568288) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131093) (lf 9445732841830971326476) (lf 8121131093) (lf 8121131093)))))) (node (node (node (node (node (lf 286725) (lf 7852564565) (lf 9445804899425009385484) (lf 286725)) (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 9298023790048298139676) (lf 12953575611) (lf 12953575611)) (node (lf 9298167940976811278492) (lf 1112510064977739808) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 5435940877) (lf 141304224768237) (lf 792714903646765076) (lf 5435940877)) (node (lf 1044931881915957412) (lf 1116999920441557020) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127007083520135) (lf 7822257249148155150376) (lf 127007083520135) (lf 127007083520135)) (node (lf 64328477483045) (lf 90169483231246) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1261038683667218452) (lf 9482770506747171569856) (lf 1044923081459990560) (lf 1261038683667218452)) (node (lf 35737416605737) (lf 1035935128759353396) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893165199) (lf 9298023803242437673012) (lf 13893165199) (lf 13893165199)) (node (lf 66527500738601) (lf 120958090969136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 52229017165847) (lf 3309885) (lf 1044942872669356092) (lf 52229017165847)) (node (lf 3825639449) (lf 9150395792063801491480) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 16577151002) (lf 14430052505) (lf 14430052505)) (node (lf 110621361574202983892762670) (lf 8117234002149041668108) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 873787397950718084) (lf 974935) (lf 8560009904213916385294) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241712) (lf 9150548916650155622428) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140202699579551) (lf 135805658841148) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14161191059) (lf 115457138711704186634616894) (lf 1153002877057892372) (lf 14161191059)) (node (lf 59926672416805) (lf 1135014319085289502) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 9150593959243499175976) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132933) (lf 9932603412) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 102815008792731) (lf 3260687) (lf 8560280130087163756576) (lf 102815008792731)) (node (lf 105564995961004) (lf 963877535526600768) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698586323) (lf 9298113878533520130106) (lf 14698586323) (lf 14698586323)) (node (lf 1117020816129425608) (lf 120959433146436) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 87421577519247) (lf 3227975) (lf 1153029265336959044) (lf 87421577519247)) (node (lf 16711622825) (lf 6420223628153316507676) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 974928) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7449976881) (lf 720652911562194956) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 4764852231) (lf 17249018041) (lf 8191237152325639897102) (lf 4764852231)) (node (lf 1368103) (lf 3539327) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 9150341752166807830558) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70925010313249) (lf 135805524607056) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 99516071190675) (lf 70927023841401) (lf 792718202181648410) (lf 99516071190675)) (node (lf 130304007577741) (lf 810742495423397932) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 9297996777246626889772) (lf 1925315) (lf 1925315)) (node (lf 61029942616135) (lf 120956614574106) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 51129237069845) (lf 3277083) (lf 8117450188125295378468) (lf 51129237069845)) (node (lf 93091568007182266614972436) (lf 1026937276360065108) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785989) (lf 8486457146985404858440) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958123) (lf 15838576720) (lf 1958123) (lf 1958123))) (node (node (lf 53328528793625) (lf 3424599) (lf 8707908146763358076998) (lf 53328528793625)) (node (lf 33539064504365) (lf 7379472334386467536924) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070875) (lf 1112477078286237708) (lf 14967070875) (lf 14967070875)) (node (lf 8657707057) (lf 8191147079233580695564) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 112160656171140) (lf 17114816699) (lf 8781650056275731136526) (lf 112160656171140)) (node (lf 57727649128485) (lf 1116999920173121560) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 9150539910550412492830) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 87970325725196) (lf 6913040483) (lf 6913040483))) (node (node (lf 5838659603) (lf 8658034785) (lf 8191345245313766752282) (lf 5838659603)) (node (lf 11745419407) (lf 900827139535339566) (lf 11745419407) (lf 11745419407)) (node (lf 15906611405) (lf 8265105209906579554348) (lf 15906611405) (lf 15906611405)) (node (lf 9076870067985174806694) (lf 130852622024736) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 121506840682651) (lf 3522863) (lf 8707746005082144538672) (lf 121506840682651)) (node (lf 1515687) (lf 1035953271707844708) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 9298185950421209350228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 130307497500845) (lf 140753327095916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 106113677893785) (lf 3539297) (lf 9445732885811436437596) (lf 106113677893785)) (node (lf 95507501207548606221221916) (lf 9371729701549977747484) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105181121531399715726983196) (lf 1112510063769780238) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023651) (lf 990868890010124300) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 548883) (lf 16712114405) (lf 666610814203101198) (lf 548883)) (node (lf 29139809902597) (lf 3457393) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819325103) (lf 8265042150715703230492) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 135800692539428) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 3288604685) (lf 141304224719069) (lf 1062930883168141332) (lf 3288604685)) (node (lf 11745468579) (lf 878296495940796446) (lf 11745468579) (lf 11745468579)) (node (lf 8486430125394151096454) (lf 9297996775047603634216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 108861181181966) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10268893333) (lf 3162371) (lf 8117450185926272122912) (lf 10268893333)) (node (lf 401453) (lf 878307492936286266) (lf 401453) (lf 401453)) (node (lf 1071978770998018190) (lf 8486403092794760036404) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7047028777) (lf 130853695766576) (lf 7047028777) (lf 7047028777))) (node (node (lf 52228882915343) (lf 3440961) (lf 1044943972181000252) (lf 52228882915343)) (node (lf 8120705081) (lf 6346391615862070296604) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 16577200160) (lf 15101239449) (lf 15101239449)) (node (lf 140203773452495) (lf 9445399575458545303564) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 4630618117) (lf 2023639) (lf 8707601871202370748430) (lf 4630618117)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228420168508112928) (lf 9298167905236374257692) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9371954918371161129118) (lf 1044942877702815812) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1220629) (lf 141304358985919) (lf 9445732846229017837588) (lf 1220629)) (node (lf 33538124849165) (lf 878300894658461736) (lf 33538124849165) (lf 33538124849165)) (node (lf 647235) (lf 9150620980841263448104) (lf 647235) (lf 647235)) (node (lf 128108474179749) (lf 120956211920916) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 837756402579759250) (lf 3277077) (lf 9445732852826087604256) (lf 837756402579759250)) (node (lf 483379) (lf 1116999922857476160) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 9150620990736868098106) (lf 1744981) (lf 1744981)) (node (lf 1117020815994978472) (lf 130855037943876) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 122608365592731) (lf 3195211) (lf 9445732872617296904260) (lf 122608365592731)) (node (lf 34638710399003) (lf 7822176177757792567324) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869907) (lf 16577708126) (lf 6241869907) (lf 6241869907)) (node (lf 8657952849) (lf 8707583855704349605900) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 11208351879) (lf 8523849851) (lf 8560181040999756775438) (lf 11208351879)) (node (lf 6912598055) (lf 878288798956634136) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 7822194193255813709854) (lf 581699) (lf 581699)) (node (lf 12987084341976450596896) (lf 1112516666074136668) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 99516071190661) (lf 8658083961) (lf 1044919782925107226) (lf 99516071190661)) (node (lf 11142112670088899641358) (lf 900827139401121836) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6241787981) (lf 8265006130714777223212) (lf 6241787981) (lf 6241787981)) (node (lf 108203214782563847118569510) (lf 130852219371546) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 18143888187405) (lf 3178785) (lf 990882084149657636) (lf 18143888187405)) (node (lf 1098979476296319140) (lf 1144030866671910996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832803989) (lf 9298122893429356281928) (lf 14832803989) (lf 14832803989)) (node (lf 8389501035) (lf 127558113624156) (lf 8389501035) (lf 8389501035))) (node (node (lf 4362346525) (lf 3244381) (lf 1071977664975962192) (lf 4362346525)) (node (lf 68723570860077) (lf 8486276978811053899804) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 1112496869495832588) (lf 1810525) (lf 1810525)) (node (lf 13577380159482652917808) (lf 882782497342455820) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 1171471) (lf 68727732019261) (lf 7231817312605183361044) (lf 1171471)) (node (lf 10920940896786378440740) (lf 878294296783290396) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7822338331541218279556) (lf 9298185920734395400222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772459235) (lf 107761535320076) (lf 15772459235) (lf 15772459235))) (node (node (lf 10671562903) (lf 141304359002361) (lf 6493992592248802672672) (lf 10671562903)) (node (lf 16040452239) (lf 1026927929101942830) (lf 16040452239) (lf 16040452239)) (node (lf 5436465223) (lf 9371954890327439704108) (lf 5436465223) (lf 5436465223)) (node (lf 57731273498697) (lf 107763145932836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 88521223348365) (lf 3506485) (lf 990888681219424304) (lf 88521223348365)) (node (lf 1466535) (lf 1117019164512288870) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 9298276029010826690656) (lf 14430134471) (lf 14430134471)) (node (lf 1135037413930401964) (lf 639588116927201292) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1008894837821505688) (lf 3424613) (lf 9445777922907221852254) (lf 1008894837821505688)) (node (lf 95509714830349899516968988) (lf 8264952078723155656732) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218715) (lf 98416223453204) (lf 139103322218715) (lf 139103322218715)) (node (lf 1859795) (lf 1071933684510752780) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1335429) (lf 16980549845) (lf 6493947546356924235790) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 3391859) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9298059818845317169180) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418591) (lf 135801497845808) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1204243) (lf 1153060609606975724) (lf 8560172037099036901396) (lf 1204243)) (node (lf 102266259734690) (lf 878307491057238046) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535120453701) (lf 8412616109902717845544) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 127552879132686) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 12416393365) (lf 3547567) (lf 891800692518862880) (lf 12416393365)) (node (lf 532529) (lf 1008913531397734458) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 9298023806540972556346) (lf 6510223433) (lf 6510223433)) (node (lf 128108608659625) (lf 14764703804) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88521357615247) (lf 3178821) (lf 8560181070686570725444) (lf 88521357615247)) (node (lf 12953526453) (lf 7822131141761518780444) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 16577331248) (lf 16711950537) (lf 16711950537)) (node (lf 1144045712696983726) (lf 7231817308207136849932) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 10000375941) (lf 13872528070710259515448) (lf 792711605111881742) (lf 10000375941)) (node (lf 125905692565637) (lf 3416479) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288670369) (lf 9298185919634883772444) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051153) (lf 1112519962998456388) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 46732801187861) (lf 140204578824415) (lf 7231844337501482516506) (lf 46732801187861)) (node (lf 11879686309) (lf 954870334661230632) (lf 11879686309) (lf 11879686309)) (node (lf 1695949) (lf 7822230229749414133804) (lf 1695949) (lf 1695949)) (node (lf 134705543946405) (lf 130851816718356) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 981886983952621714) (lf 3408153) (lf 792723699739787300) (lf 981886983952621714)) (node (lf 1532083) (lf 1008916280780783688) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 8412616123096857378880) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449960547) (lf 122059079008326) (lf 7449960547) (lf 7449960547))) (node (node (lf 8191075032088930599054) (lf 3342667) (lf 8781713136357328388164) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 8486258964412544385052) (lf 12819325083) (lf 12819325083)) (node (lf 8255168603) (lf 16577822828) (lf 8255168603) (lf 8255168603)) (node (lf 7315726417) (lf 7231862344203410636812) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 891803995751956615) (lf 8523833403) (lf 999877188910710798) (lf 891803995751956615)) (node (lf 15503532199) (lf 878300893584719896) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 9150359766565317345310) (lf 1728707) (lf 1728707)) (node (lf 17248821471) (lf 1112518865231642718) (lf 17248821471) (lf 17248821471))) (node (node (lf 7822122132367603810436) (lf 8658083905) (lf 8117450182627737239578) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 1035935128222482476) (lf 12819243183) (lf 12819243183)) (node (lf 7315497029) (lf 7822320301741961707564) (lf 7315497029) (lf 7315497029)) (node (lf 131407277777063) (lf 10737909792) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 51129505521677) (lf 3408169) (lf 1071946878650286116) (lf 51129505521677)) (node (lf 466983) (lf 1135024766928781398) (lf 466983) (lf 466983)) (node (lf 134705007206597) (lf 8486529204579442917448) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389501029) (lf 127558247841886) (lf 8389501029) (lf 8389501029))) (node (node (lf 6510092321) (lf 3162463) (lf 1071978764487606352) (lf 6510092321)) (node (lf 68723839311925) (lf 6862972507520915324956) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 1112511163147206668) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007715) (lf 1071933684510588940) (lf 1007715) (lf 1007715)))) (node (node (node (lf 96217938911367) (lf 68727329366077) (lf 720657308266528788) (lf 96217938911367)) (node (lf 128104447402149) (lf 878304192388087836) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 7379472340983537303592) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 122055186694156) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14429642899) (lf 141304358969537) (lf 7231916398394055458848) (lf 14429642899)) (node (lf 1450033) (lf 1144021519413788718) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 8265006131814288850990) (lf 6375989319) (lf 6375989319)) (node (lf 7047274537) (lf 127554355527716) (lf 7047274537) (lf 7047274537))) (node (node (lf 720662262378037388) (lf 3473719) (lf 1071953475720052784) (lf 720662262378037388)) (node (lf 2023615) (lf 1144050657881211000) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 9298276031209849946212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7449960551) (lf 8559928838321111941132) (lf 7449960551) (lf 7449960551))) (node (node (lf 1008911880453062808) (lf 3408231) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592287) (lf 7822257242551085383708) (lf 4362592287) (lf 4362592287)) (node (lf 139103322218709) (lf 98416626106394) (lf 139103322218709) (lf 139103322218709)) (node (lf 2007157) (lf 8707854071681992327180) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597575) (lf 16443416757) (lf 6493974567954688507918) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 3252619) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 9150539909450900865052) (lf 35738221944865) (lf 35738221944865)) (node (lf 140202833862871) (lf 135802839924796) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1812127763) (lf 1153060609204256988) (lf 999880487445594132) (lf 1812127763)) (node (lf 128655344124066) (lf 1026927928028200990) (lf 128655344124066) (lf 128655344124066)) (node (lf 1477237857281687620) (lf 8265096200508301541416) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 130307497681093) (lf 84672327663636) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 32437673631771) (lf 3260685) (lf 1062937480238071840) (lf 32437673631771)) (node (lf 106114751766697) (lf 1135014320964337722) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 9298059835337991585850) (lf 5839167571) (lf 5839167571)) (node (lf 136904835899593) (lf 15972810812) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 122606352326807) (lf 3293509) (lf 999906875724660804) (lf 122606352326807)) (node (lf 12953526441) (lf 9150296715071022415900) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 13289021510) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372022478413690945710) (lf 8559982881516640485388) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 13221666949) (lf 16712114409) (lf 8707655914397899292686) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 3408255) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194036617376) (lf 9372062967922403770396) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 120958292295760) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83418980840614172431630340) (lf 9445881521099733975230) (lf 8707583863400931000346) (lf 83418980840614172431630340)) (node (lf 15906218149) (lf 1035935127954047016) (lf 15906218149) (lf 15906218149)) (node (lf 1695939) (lf 9150395803058917769260) (lf 1695939) (lf 1695939)) (node (lf 9003056068993060733092) (lf 10335256602) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 33537319477275) (lf 3522841) (lf 882795691481989156) (lf 33537319477275)) (node (lf 33538930286613) (lf 1135017070347386952) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 9371954901322555981888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16846266603) (lf 140750776959046) (lf 16846266603) (lf 16846266603))) (node (node (lf 8191210140077751713934) (lf 3490133) (lf 1071965570347958342) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 6420241642551826022428) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846135515) (lf 17181892736) (lf 16846135515) (lf 16846135515)) (node (lf 7315529777) (lf 7231916387398939181068) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1155085) (lf 16980599003) (lf 1152999578523009038) (lf 1155085)) (node (lf 15503581351) (lf 954870333587488792) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 9150485867354883948574) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304993) (lf 1071986465699643500) (lf 15101304993) (lf 15101304993))) (node (node (lf 7822230220957885309060) (lf 70926889590849) (lf 1044919782925271066) (lf 7822230220957885309060)) (node (lf 131403519221927) (lf 1144021519279570988) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315496973) (lf 9371846803936382615596) (lf 7315496973) (lf 7315496973)) (node (lf 9076870068535266394310) (lf 120957017227296) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 51131384569877) (lf 3522857) (lf 7305793455477668479024) (lf 51131384569877)) (node (lf 319511) (lf 1117015865977405536) (lf 319511) (lf 319511)) (node (lf 1761367) (lf 9372081006510169096264) (lf 1761367) (lf 1761367)) (node (lf 110016824868412175078228012) (lf 129757942218856) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 123705863954589) (lf 3342687) (lf 1153049056546455632) (lf 123705863954589)) (node (lf 33538661785629) (lf 8264925057125391384604) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 1112519959240359948) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007267) (lf 8707745985290935238668) (lf 2007267) (lf 2007267)))) (node (node (node (lf 113261375897743) (lf 114852675792889672658288700) (lf 8560009907512451268628) (lf 113261375897743)) (node (lf 128105521160357) (lf 963877533110681628) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 6862972514117985091624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520101) (lf 140746884644876) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7895918115861830975622) (lf 141304224555201) (lf 8560081971703559094304) (lf 7895918115861830975622)) (node (lf 3288719401) (lf 954870335466537012) (lf 3288719401) (lf 3288719401)) (node (lf 6375989263) (lf 9371954891426951331886) (lf 6375989263) (lf 6375989263)) (node (lf 8121032805) (lf 11811651632) (lf 8121032805) (lf 8121032805))) (node (node (lf 990879889489035404) (lf 3522875) (lf 8781695110963702595632) (lf 990879889489035404)) (node (lf 9076653869361316282518) (lf 6641602569237720039448) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 12013649934) (lf 15101255881) (lf 15101255881)) (node (lf 7449927727) (lf 6493920523659648335884) (lf 7449927727) (lf 7449927727))) (node (node (lf 1351843) (lf 3178861) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 9297996768450533867548) (lf 8523341883) (lf 8523341883)) (node (lf 139103053717661) (lf 135800423940128) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131061) (lf 8707908114877520871436) (lf 8121131061) (lf 8121131061)))))) (node (node (node (node (node (lf 155655) (lf 7852564533) (lf 5682263785514463297550) (lf 155655)) (node (lf 55528894275619) (lf 3285391) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 9371810766343270563868) (lf 12953575599) (lf 12953575599)) (node (lf 9298154428528259072156) (lf 1112511164489383968) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 3288604687) (lf 141304224768221) (lf 8117360107336654782484) (lf 3288604687)) (node (lf 1044936279962468516) (lf 1135014318951071772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023109831) (lf 8264979106917989695528) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 96766553096206) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1261038684137005078) (lf 1157564759124213952) (lf 1062937480237908000) (lf 1261038684137005078)) (node (lf 3288703017) (lf 1116999922052169780) (lf 3288703017) (lf 3288703017)) (node (lf 16040845519) (lf 9371810779537410097204) (lf 16040845519) (lf 16040845519)) (node (lf 57731139051561) (lf 122057602613296) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 52229017165839) (lf 3350935) (lf 1062957271447273532) (lf 52229017165839)) (node (lf 8120639541) (lf 9298023787849274884120) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 10737836064) (lf 16711868569) (lf 16711868569)) (node (lf 140203773485287) (lf 8191020978444014092300) (lf 140203773485287) (lf 140203773485287)))) (node (node (node (lf 1089541) (lf 2040055) (lf 6493992582353198022670) (lf 1089541)) (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241696) (lf 9371909845535072895004) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9371954918371161194702) (lf 107764152664132) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10403111059) (lf 115457138711701987074490430) (lf 8560280123490093989908) (lf 10403111059)) (node (lf 33538393350157) (lf 1144021518340046878) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839325892) (lf 9298167911833444024360) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307766132901) (lf 107762072190996) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 120409073885339) (lf 3522835) (lf 8707854082677108604960) (lf 120409073885339)) (node (lf 105564995961000) (lf 1008913531800387648) (lf 105564995961000) (lf 105564995961000)) (node (lf 14698602707) (lf 9298167921729048674362) (lf 14698602707) (lf 14698602707)) (node (lf 1117020816129425576) (lf 122058944790596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 122606218076311) (lf 3260743) (lf 8560280149878373056580) (lf 122606218076311)) (node (lf 16711622809) (lf 6862945485923151052828) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 2023504) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8657952873) (lf 8117288045344570212364) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 4764917767) (lf 16712016057) (lf 8560172033800502018062) (lf 4764917767)) (node (lf 2751782947) (lf 107214463729675) (lf 2751782947) (lf 2751782947)) (node (lf 1153027619828400288) (lf 9297915704756752678942) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 70925010214945) (lf 130853897093200) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 86321931657349) (lf 8658083965) (lf 8117360110635189665818) (lf 86321931657349)) (node (lf 130303739076749) (lf 878300894926897196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 9371783753541599313964) (lf 1925339) (lf 1925339)) (node (lf 61029808365639) (lf 122056126218266) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 33537051025421) (lf 3293467) (lf 8191237164420267802660) (lf 33537051025421)) (node (lf 101716973625493) (lf 1035944475614822484) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 9150539933640156676168) (lf 121510330785941) (lf 121510330785941)) (node (lf 1925347) (lf 15972810832) (lf 1925347) (lf 1925347))) (node (node (lf 4362346527) (lf 3473751) (lf 8781695123058330501190) (lf 4362346527)) (node (lf 33539064504349) (lf 7822194192156302082076) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698569883) (lf 1112485874379390988) (lf 14698569883) (lf 14698569883)) (node (lf 13577380159482921549904) (lf 8560081960708442816524) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 112161729912964) (lf 16846119099) (lf 8781713106670514438158) (lf 112161729912964)) (node (lf 10920724719606218145828) (lf 1135014318682636312) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377215173) (lf 9298113863140357341214) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 90169349013516) (lf 7181475939) (lf 7181475939))) (node (node (lf 5838725143) (lf 8658034753) (lf 8560280126788628873242) (lf 5838725143)) (node (lf 16040452263) (lf 954870335063883822) (lf 16040452263) (lf 16040452263)) (node (lf 14832738445) (lf 9371909854331165917228) (lf 14832738445) (lf 14832738445)) (node (lf 1908841) (lf 140748226822176) (lf 1908841) (lf 1908841))) (node (node (lf 86322065875085) (lf 3391797) (lf 8781532981377116962864) (lf 86322065875085)) (node (lf 1515671) (lf 1117018065000661092) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 9298276022413756923988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135037413930598604) (lf 140753461313646) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 123705863938201) (lf 3342691) (lf 8707908158857985982556) (lf 123705863938201)) (node (lf 95509714830349899919687708) (lf 6862999529118679597084) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 105181121531399715726917660) (lf 1112511163281424398) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056419) (lf 999876089399083020) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712114389) (lf 666610815545278478) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 8412616103305648078876) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001951) (lf 1071955128611618852) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 5436088333) (lf 141304224653533) (lf 7305793440084505690132) (lf 5436088333)) (node (lf 12550791341) (lf 878297595452440606) (lf 12550791341) (lf 12550791341)) (node (lf 8486466154191170060422) (lf 7379562412976084877352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 9530114062) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805780631) (lf 3195139) (lf 8560172043696106668064) (lf 10805780631)) (node (lf 4362477609) (lf 900827140340645946) (lf 4362477609) (lf 4362477609)) (node (lf 663631) (lf 9150593965840568942644) (lf 663631) (lf 663631)) (node (lf 66527500509225) (lf 140749300564016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 52231030431771) (lf 3473729) (lf 1044956066809086012) (lf 52231030431771)) (node (lf 3825541145) (lf 6420178592157042720796) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 12013830180) (lf 16711852233) (lf 16711852233)) (node (lf 140203773452463) (lf 5903651734897633214476) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2483200005) (lf 2039929) (lf 792711603769704462) (lf 2483200005)) (node (lf 125905424130181) (lf 3219847) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 9371954881531346681884) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371954918370892693662) (lf 1112516664463523908) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 29139004497941) (lf 141304358887647) (lf 6051252716781923729434) (lf 29139004497941)) (node (lf 59927477723173) (lf 878304193193394216) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 6862999537914772619308) (lf 745551) (lf 745551)) (node (lf 134706081079493) (lf 122055723565076) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 981871590655615122) (lf 3293461) (lf 8781713116566119088160) (lf 981871590655615122)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 9298276008120105762874) (lf 51132995625029) (lf 51132995625029)) (node (lf 1925227) (lf 140750642741316) (lf 1925227) (lf 1925227))) (node (node (lf 122606218043535) (lf 3244363) (lf 8707908145663846449220) (lf 122606218043535)) (node (lf 11585104751533025091634) (lf 7895963154052764991516) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8255152219) (lf 15570722920) (lf 8255152219) (lf 8255152219)) (node (lf 8657952817) (lf 8781370831999322030092) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 13355835527) (lf 8389615723) (lf 8781541969884674048014) (lf 13355835527)) (node (lf 11342766243) (lf 878294296514854936) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 7895981169550786134046) (lf 811075) (lf 811075)) (node (lf 12987084341976316379168) (lf 1112518865097424988) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 117110136316053) (lf 70927023808609) (lf 1062934181703024666) (lf 117110136316053)) (node (lf 11142328850567662002214) (lf 954870334929666092) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315529805) (lf 8412580083304722071596) (lf 7315529805) (lf 7315529805)) (node (lf 131407277777123) (lf 140747824168986) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 33537319477269) (lf 3227941) (lf 999889283538616356) (lf 33537319477269)) (node (lf 1098979476296319124) (lf 1008923977362178134) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443416773) (lf 8412724213885960978504) (lf 16443416773) (lf 16443416773)) (node (lf 68726792478821) (lf 129757136912476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6509830173) (lf 3277149) (lf 1153042459476590672) (lf 6509830173)) (node (lf 68723570860061) (lf 9150359765465805717532) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817045) (lf 98415686582284) (lf 53332555817045) (lf 53332555817045)) (node (lf 13577380158383141290032) (lf 891789696731414540) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 2080497671) (lf 70926889492573) (lf 693635711844433940) (lf 2080497671)) (node (lf 10920940896786848227366) (lf 878296495806578716) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8412634141899923931268) (lf 9298275992726942973982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 108861046964236) (lf 15369789603) (lf 15369789603))) (node (node (lf 10268893319) (lf 141304359002337) (lf 7231862355198526914592) (lf 10268893319)) (node (lf 131403384938639) (lf 1035935128356700206) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376005711) (lf 9150620983040286703660) (lf 6376005711) (lf 6376005711)) (node (lf 57731273498665) (lf 108862657576996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 121506840682645) (lf 3522869) (lf 999895880608383024) (lf 121506840682645)) (node (lf 1466519) (lf 1135033563021803622) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 9372063005305799114848) (lf 14967038151) (lf 14967038151)) (node (lf 9298226494919463764140) (lf 7231763265011608305676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8265006124671624773784) (lf 3457381) (lf 9445795937305731367006) (lf 8265006124671624773784)) (node (lf 1564735) (lf 9371756723147742019612) (lf 1564735) (lf 1564735)) (node (lf 139103053766869) (lf 1071955127537877012) (lf 139103053766869) (lf 139103053766869)) (node (lf 1859763) (lf 1152998479011381260) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1597573) (lf 16980549813) (lf 693632411967373326) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3473779) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9371846795140289593372) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424664186958) (lf 1112516663121346608) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1543675923) (lf 1153060609606975708) (lf 8707745989688981749780) (lf 1543675923)) (node (lf 128654538801314) (lf 900827138461597726) (lf 128654538801314) (lf 128654538801314)) (node (lf 57729259987013) (lf 8486403086197690269736) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132963) (lf 129751902421006) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 12416458905) (lf 3383707) (lf 990879885126402080) (lf 12416458905)) (node (lf 97318524526761) (lf 1026927929907249210) (lf 97318524526761) (lf 97318524526761)) (node (lf 663625) (lf 7896107285733515526202) (lf 663625) (lf 663625)) (node (lf 136904835915977) (lf 14898937916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 105014166282395) (lf 3195205) (lf 8707755023276515573828) (lf 105014166282395)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 2023484) (lf 15101141145) (lf 15101141145)) (node (lf 1076488969238724782) (lf 693631313797922828) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 11074117765) (lf 13872496543863466164280) (lf 8117360104038119899150) (lf 11074117765)) (node (lf 125906229436549) (lf 3539325) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 9371972895929856196636) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010329693) (lf 108863664291910) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 83417800140907063963435012) (lf 140203773386943) (lf 720660608143589402) (lf 83417800140907063963435012)) (node (lf 11879686285) (lf 963877533915988008) (lf 11879686285) (lf 11879686285)) (node (lf 1679555) (lf 8264952087519248678956) (lf 1679555) (lf 1679555)) (node (lf 9003074085041039229124) (lf 140747421515796) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1286173) (lf 3424537) (lf 8117360116132747804708) (lf 1286173)) (node (lf 1466531) (lf 1026930679290298440) (lf 1466531) (lf 1466531)) (node (lf 64327672045589) (lf 8486403099391829803072) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255299691) (lf 127556637229126) (lf 8255299691) (lf 8255299691))) (node (node (lf 8191210140627843104918) (lf 3342675) (lf 9445795923012080205892) (lf 8191210140627843104918)) (node (lf 16845889723) (lf 9150341751067296202780) (lf 16845889723) (lf 16845889723)) (node (lf 6376087579) (lf 15973376110) (lf 6376087579) (lf 6376087579)) (node (lf 7315726385) (lf 738667310071709708) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 106507) (lf 8255266875) (lf 1044913185855504398) (lf 106507)) (node (lf 11745419427) (lf 878304192119652376) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 9371720695450234617886) (lf 1859779) (lf 1859779)) (node (lf 15101321377) (lf 1112518865902731368) (lf 15101321377) (lf 15101321377))) (node (node (lf 7822230220957885309074) (lf 70927023611969) (lf 891797393983979546) (lf 7822230220957885309074)) (node (lf 11879702671) (lf 1116999921515298860) (lf 11879702671) (lf 11879702671)) (node (lf 5167947789) (lf 7896107278036934131756) (lf 5167947789) (lf 5167947789)) (node (lf 128108608413863) (lf 107762877497376) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 51131384602653) (lf 3424553) (lf 8781695104366632828964) (lf 51131384602653)) (node (lf 466967) (lf 1144031966183538774) (lf 466967) (lf 466967)) (node (lf 121510330671253) (lf 9150611991234194735176) (lf 121510330671253) (lf 121510330671253)) (node (lf 7315693613) (lf 129757271130206) (lf 7315693613) (lf 7315693613))) (node (node (lf 87046201075363972919820312) (lf 3211615) (lf 1153043558988234832) (lf 87046201075363972919820312)) (node (lf 35738221912093) (lf 7379481341585722294300) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555767885) (lf 1112516660705427468) (lf 53332555767885) (lf 53332555767885)) (node (lf 111830139851395718072385586) (lf 882782498147827724) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 95668115988614) (lf 68726792364093) (lf 7231844334202947633172) (lf 95668115988614)) (node (lf 128104984289447) (lf 878307490923020316) (lf 128104984289447) (lf 128104984289447)) (node (lf 56630687899719) (lf 8264916056523206393896) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069))) (node (node (lf 10671546503) (lf 141304358772929) (lf 7305703374689027883040) (lf 10671546503)) (node (lf 26941189365801) (lf 878304193998700596) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 7896107279136445759534) (lf 7449731143) (lf 7449731143)) (node (lf 66527500755017) (lf 129753378816036) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 990879889489084564) (lf 3359035) (lf 1153018270220681264) (lf 990879889489084564)) (node (lf 1368215) (lf 1144052856904466556) (lf 1368215) (lf 1368215)) (node (lf 15101255893) (lf 9372081032898448162936) (lf 15101255893) (lf 15101255893)) (node (lf 8523735147) (lf 8707502790911056789516) (lf 8523735147) (lf 8523735147))) (node (node (lf 1335331) (lf 3424615) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 8264979100320919928860) (lf 8523358271) (lf 8523358271)) (node (lf 123709890928797) (lf 135800021450778) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389599349) (lf 9445723834631716569100) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1335443) (lf 991351) (lf 720654009731645454) (lf 1335443)) (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 9298113862040845713436) (lf 70922862567473) (lf 70922862567473)) (node (lf 123710025097375) (lf 135804450734140) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 82814444134824463330082835) (lf 2089087) (lf 1044916484390387732) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 1035935127282958366) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8412670153098246389800) (lf 13490512069) (lf 13490512069)) (node (lf 130307497681061) (lf 87970862596116) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 85232590831888008332066826) (lf 3293453) (lf 1071944679627030560) (lf 85232590831888008332066826)) (node (lf 864788446912544936) (lf 1144021520219095098) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107603027) (lf 9371846811632964010042) (lf 6107603027) (lf 6107603027)) (node (lf 136904835899561) (lf 17180917820) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 105014166282383) (lf 3342661) (lf 1044942872669454404) (lf 105014166282383)) (node (lf 12953526425) (lf 9297870667660967264284) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 16577511494) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7449976937) (lf 6493974566855176880140) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13221798021) (lf 16712114361) (lf 8781442890692871716878) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 3441023) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 9372080982320913285148) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 70925010329633) (lf 127555362160720) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83418980840616371454885892) (lf 9445881518900173848766) (lf 738675006653104154) (lf 83418980840616371454885892)) (node (lf 15906218125) (lf 1116999921246863400) (lf 15906218125) (lf 15906218125)) (node (lf 1794255) (lf 9297969755648862617644) (lf 1794255) (lf 1794255)) (node (lf 9003074083391570215076) (lf 107762474844186) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 51129505521691) (lf 3162395) (lf 990882084149493796) (lf 51129505521691)) (node (lf 33538661720085) (lf 1144024269602144328) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804051) (lf 9298276011418640646208) (lf 14832804051) (lf 14832804051)) (node (lf 1941739) (lf 14764703824) (lf 1941739) (lf 1941739))) (node (node (lf 1318945) (lf 3539285) (lf 1153030364848586822) (lf 1318945)) (node (lf 35738222026797) (lf 6641602571436743295004) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853147) (lf 1112467182681440268) (lf 14832853147) (lf 14832853147)) (node (lf 8657903697) (lf 7305703363693911605260) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 3020136461) (lf 16980598971) (lf 8707854072781503954958) (lf 3020136461)) (node (lf 15503515783) (lf 963877532842246168) (lf 15503515783) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 78074720927756) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1237015) (lf 8658067553) (lf 1062934181703188506) (lf 1237015)) (node (lf 105015240155279) (lf 878300895061114926) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738501) (lf 8265096202707324796972) (lf 14832738501) (lf 14832738501)) (node (lf 9076870068535266394278) (lf 122056528871456) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 51131384569869) (lf 3359023) (lf 882802289357127728) (lf 51131384569869)) (node (lf 93696104730989123072213014) (lf 1135030264486920288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641470535) (lf 8412724220483030745172) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104127639781) (lf 130857453863016) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 106113677910169) (lf 3440993) (lf 1071986461069115472) (lf 106113677910169)) (node (lf 68723570810925) (lf 8412499009715336232988) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556701) (lf 1153057303689166860) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007251) (lf 9445615748240659480588) (lf 2007251) (lf 2007251)))) (node (node (node (lf 927837191354310790) (lf 114852675792889672121417788) (lf 7231862348601457147924) (lf 927837191354310790)) (node (lf 128105521225897) (lf 1008913529384468508) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217821735768159698950) (lf 8412499016312405999656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 55531981545509) (lf 81373390077966) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1253401) (lf 141303956119745) (lf 8781442900588476366880) (lf 1253401)) (node (lf 4362477615) (lf 963877534721294388) (lf 4362477615) (lf 4362477615)) (node (lf 7449731087) (lf 7084387492795500675124) (lf 7449731087) (lf 7449731087)) (node (lf 7047258185) (lf 107763951239216) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302559) (lf 3178813) (lf 8781713125362212110384) (lf 1302559)) (node (lf 1515577) (lf 6862963498122637312024) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 16577052686) (lf 16711950551) (lf 16711950551)) (node (lf 8523735087) (lf 666609714691473420) (lf 8523735087) (lf 8523735087))) (node (node (lf 15235063971) (lf 3244397) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 9371783744745506291740) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976811344076) (lf 1112496870838009888) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389566565) (lf 8781695091172493295628) (lf 8389566565) (lf 8389566565)))))) (node (node (node (node (node (lf 286727) (lf 7852433461) (lf 5903624714399380570126) (lf 286727)) (node (lf 29140078370853) (lf 3309935) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 7822320292945868685340) (lf 12953575583) (lf 12953575583)) (node (lf 9298167940976408625308) (lf 1112518861070893088) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 5436088335) (lf 139105067180253) (lf 882786895388966932) (lf 5436088335)) (node (lf 1044936280432255142) (lf 1144021518205829148) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486466157489772093634) (lf 8486340035802906968104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 64328745918533) (lf 9529950222) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1261038684137005076) (lf 1157564758855778496) (lf 1071944679626866720) (lf 1261038684137005076)) (node (lf 3288703017) (lf 1135014320561684532) (lf 3288703017) (lf 3288703017)) (node (lf 14966972559) (lf 7822320306140008218676) (lf 14966972559) (lf 14966972559)) (node (lf 8121032777) (lf 127555160834096) (lf 8121032777) (lf 8121032777))) (node (node (lf 17044242358287) (lf 3375425) (lf 1071964470836232252) (lf 17044242358287)) (node (lf 4362543145) (lf 9371954879332323426328) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 12013797408) (lf 15101239497) (lf 15101239497)) (node (lf 131407411994799) (lf 8559955859918876213260) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1409392645) (lf 2089207) (lf 738668409583337486) (lf 1409392645)) (node (lf 95119098552453) (lf 3506553) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288176160) (lf 8412724189696705167388) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8265145767599913156766) (lf 135802840023108) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14161240211) (lf 141304358985967) (lf 8707854076080038838292) (lf 14161240211)) (node (lf 59927477755949) (lf 878296496611885096) (lf 59927477755949) (lf 59927477755949)) (node (lf 647245) (lf 8486529186987256873000) (lf 647245) (lf 647245)) (node (lf 134705812644037) (lf 108861583835156) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 102815008776339) (lf 3178773) (lf 8781641058972081029152) (lf 102815008776339)) (node (lf 105564995944616) (lf 1026927930309902400) (lf 105564995944616) (lf 105564995944616)) (node (lf 14698569875) (lf 9371954898024021098554) (lf 14698569875) (lf 14698569875)) (node (lf 1049465172316979368) (lf 127556503011396) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 105014032031887) (lf 3490121) (lf 8707854102468317904964) (lf 105014032031887)) (node (lf 9150449853405299277976) (lf 7084306414808068325404) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 14765416540) (lf 1794139) (lf 1794139)) (node (lf 7449944145) (lf 8191075021639542636556) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 4765048839) (lf 9445854497302812360888) (lf 891790796914212878) (lf 4765048839)) (node (lf 3154452519) (lf 107215269134347) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 6641602572536254922782) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695248) (lf 135805658841168) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 99516339658901) (lf 70927023841377) (lf 882790193923850266) (lf 99516339658901)) (node (lf 1062946280693858444) (lf 878304193461829676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1053962173398220994) (lf 7379562415175108132908) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 108203214782563847118798886) (lf 127553684439066) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 51129237069837) (lf 3326235) (lf 8707745998485074772004) (lf 51129237069837)) (node (lf 134702322458773) (lf 1117009268907638868) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804037) (lf 9298113886230101524552) (lf 14832804037) (lf 14832804037)) (node (lf 2056427) (lf 17180917840) (lf 2056427) (lf 2056427))) (node (node (lf 6509830175) (lf 3490135) (lf 999920069864292432) (lf 6509830175)) (node (lf 68723570860085) (lf 8264916049926136627228) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846119067) (lf 98415686418444) (lf 16846119067) (lf 16846119067)) (node (lf 13577380159482921549872) (lf 8707655913298387664908) (lf 13577380159482921549872) (lf 13577380159482921549872)))) (node (node (node (lf 112161730035853) (lf 9372081034554964132026) (lf 6493947549655459119124) (lf 112161730035853)) (node (lf 89464347826477860678582308) (lf 1144021517937393688) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377182341) (lf 9298167906335885885470) (lf 125908377182341) (lf 125908377182341)) (node (lf 106993846205060452603936802) (lf 96766418878476) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5838659591) (lf 70926620958785) (lf 8707854079378573721626) (lf 5838659591)) (node (lf 12819226767) (lf 963877534318641198) (lf 12819226767) (lf 12819226767)) (node (lf 15906480269) (lf 8486511174787770613804) (lf 15906480269) (lf 15906480269)) (node (lf 7047274597) (lf 96768029491236) (lf 7047274597) (lf 7047274597))) (node (node (lf 121506572230805) (lf 3424565) (lf 891809488611885104) (lf 121506572230805)) (node (lf 2023609) (lf 1135032463510175844) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 9298185957018279116896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135037413930598572) (lf 5460875833932270125068) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 123708011454621) (lf 3375461) (lf 9445777921807710224476) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 7084360458003596869660) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105181121517887267174711324) (lf 1112518859862933518) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056403) (lf 1044912086343876620) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1106053) (lf 16712114357) (lf 8117234003248553295886) (lf 1106053)) (node (lf 55528894341157) (lf 3539313) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 8486403079600620503068) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701855) (lf 882803945067020336) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 5436219405) (lf 139104664527069) (lf 882786896194338836) (lf 5436219405)) (node (lf 15772016813) (lf 878300893987373086) (lf 15772016813) (lf 15772016813)) (node (lf 8486466157489704943750) (lf 7822320299542938452008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 120955809267726) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 101715631349909) (lf 3227907) (lf 8707745996286051516448) (lf 101715631349909)) (node (lf 4362477609) (lf 954870335869190202) (lf 4362477609) (lf 4362477609)) (node (lf 663629) (lf 9371954894725486215220) (lf 663629) (lf 663629)) (node (lf 136904835916005) (lf 13153894460) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 86441664369572614550765582) (lf 3522881) (lf 1062970465587003452) (lf 86441664369572614550765582)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 16577232932) (lf 14295834777) (lf 14295834777)) (node (lf 140203773255855) (lf 6493947545257412608012) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 4630683653) (lf 13872528070710259515496) (lf 7231916388498450808846) (lf 4630683653)) (node (lf 99517413499013) (lf 3375485) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 8486529180390187106332) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371950412022486253726) (lf 1062957276212330564) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 46731190542357) (lf 141304358887615) (lf 6493974574551758274586) (lf 46731190542357)) (node (lf 59926403915789) (lf 878307491728326696) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 7084360466799689891884) (lf 876635) (lf 876635)) (node (lf 134706081079461) (lf 127553281785876) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 981886983952629915) (lf 3326229) (lf 792723698397610020) (lf 981886983952629915)) (node (lf 417811) (lf 1144021520621748288) (lf 417811) (lf 417811)) (node (lf 51132995624981) (lf 7822320312737077985344) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449976939) (lf 13288210502) (lf 7449976939) (lf 7449976939))) (node (node (lf 122608365592719) (lf 3260747) (lf 8781695121958818873412) (lf 122608365592719)) (node (lf 94905178124558541550665754) (lf 8264898035527627112476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869851) (lf 16577790056) (lf 6241869851) (lf 6241869851)) (node (lf 7449747505) (lf 6493992581253686394892) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 13355901063) (lf 8389615675) (lf 9445624756539425865742) (lf 13355901063)) (node (lf 11745435815) (lf 878296495538143256) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 15101321437) (lf 1112519964609069148) (lf 15101321437) (lf 15101321437))) (node (node (lf 117110136348821) (lf 70927023808577) (lf 1071941381091983386) (lf 117110136348821)) (node (lf 91277957943850287122137102) (lf 1008913530458210348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448781) (lf 9298023798844391161900) (lf 5436448781) (lf 5436448781)) (node (lf 128108608643271) (lf 90170691190816) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 51129505521685) (lf 3309861) (lf 1044925280483409956) (lf 51129505521685)) (node (lf 1098977826827436180) (lf 1026938375871692886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295802005) (lf 8486511190180933402696) (lf 14295802005) (lf 14295802005)) (node (lf 59930565189677) (lf 130856648556636) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 4362346521) (lf 3293533) (lf 1044957166320730192) (lf 4362346521)) (node (lf 35738221977645) (lf 9297933718055750565916) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605909) (lf 135799081926668) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007733) (lf 990868890009960460) (lf 1007733) (lf 1007733)))) (node (node (node (lf 3154370575) (lf 70926889492541) (lf 8117261028144852451348) (lf 3154370575)) (node (lf 10920940896786848227364) (lf 878297595318222876) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8412670170696942895236) (lf 6641602578033813061672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 9395896332) (lf 15772475619) (lf 15772475619))) (node (node (lf 14429659287) (lf 141304359002305) (lf 738678305187987488) (lf 14429659287)) (node (lf 131404458745999) (lf 1116999921649516590) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 9372062976718496792620) (lf 7449747535) (lf 7449747535)) (node (lf 8121032807) (lf 11006509092) (lf 8121032807) (lf 8121032807))) (node (node (lf 121506840682637) (lf 3359031) (lf 1044931877553176624) (lf 121506840682637)) (node (lf 1564839) (lf 1144040762276560998) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 9372081019704308629600) (lf 14967038103) (lf 14967038103)) (node (lf 1135037413527748780) (lf 7305550241306580729868) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1008911880453079196) (lf 3506533) (lf 8781713156148537688168) (lf 1008911880453079196)) (node (lf 4362592315) (lf 7084387479601361141788) (lf 4362592315) (lf 4362592315)) (node (lf 121510733455517) (lf 1112519959777230868) (lf 121510733455517) (lf 121510733455517)) (node (lf 1728691) (lf 8191345237617185357836) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1204359) (lf 16443547861) (lf 693632413309550606) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 3506547) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 8265096193911231774748) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 1112519961656279088) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1812111379) (lf 1153060609606910172) (lf 891794095449096212) (lf 1812111379)) (node (lf 128655344124076) (lf 954870333990141982) (lf 128655344124076) (lf 128655344124076)) (node (lf 57729796874311) (lf 9150485872852442087464) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474425541) (lf 130851414065166) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 828750302635278484) (lf 3178765) (lf 999887084515360800) (lf 828750302635278484)) (node (lf 106114751783085) (lf 1035935129162006586) (lf 106114751783085) (lf 106114751783085)) (node (lf 794705) (lf 8265042167208377647162) (lf 794705) (lf 794705)) (node (lf 136904835915945) (lf 15570108476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 122606352326811) (lf 3227973) (lf 8781541999571487998020) (lf 122606352326811)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 13154803780) (lf 16711950489) (lf 16711950489)) (node (lf 1144045712696787118) (lf 8117261023746805940236) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 13221601413) (lf 13872528070710259417144) (lf 8191147080333092323342) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 3359103) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 9150620974244193681436) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690051105) (lf 1112518863621029958) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 83418980732527781374738436) (lf 9445881521099734106334) (lf 8117288053041151606810) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 1008913530189774888) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 8412526040109193527340) (lf 1794253) (lf 1794253)) (node (lf 9003074085041039229092) (lf 87971265249306) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 18143888236565) (lf 3473689) (lf 8707655926492527198244) (lf 18143888236565)) (node (lf 1466515) (lf 1035937878545055816) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879364) (lf 9150593972437638709312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16040960235) (lf 129755660517446) (lf 16040960235) (lf 16040960235))) (node (node (lf 8191210140627843104910) (lf 3375445) (lf 999907975236288582) (lf 8191210140627843104910)) (node (lf 16845856923) (lf 9297915703657241051164) (lf 16845856923) (lf 16845856923)) (node (lf 14967087323) (lf 16577839214) (lf 14967087323) (lf 14967087323)) (node (lf 8657936465) (lf 8707601870102859120652) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 122891) (lf 17114833147) (lf 1062927584633421838) (lf 122891)) (node (lf 15503515811) (lf 878307490654584856) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 8264979101420431556638) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 1112519965414375528) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7822230218758660702340) (lf 8658067577) (lf 990876586591518746) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 1135001672419401772) (lf 16040468655) (lf 16040468655)) (node (lf 7315628109) (lf 8265042159511796252716) (lf 7315628109) (lf 7315628109)) (node (lf 131407143526599) (lf 108862389141536) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 33537050976269) (lf 3457321) (lf 882802288551755824) (lf 33537050976269)) (node (lf 516135) (lf 1026943873429831776) (lf 516135) (lf 516135)) (node (lf 134704470204565) (lf 9150620998433449492552) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389500973) (lf 130856782774366) (lf 8389500973) (lf 8389500973))) (node (node (lf 88521357631641) (lf 3277151) (lf 1062977062656868432) (lf 88521357631641)) (node (lf 68723839311917) (lf 7822203199355556839452) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057749) (lf 1112518859728715788) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023669) (lf 8117450174931155845132) (lf 2023669) (lf 2023669)))) (node (node (node (lf 113260302033030) (lf 114852675792889672658419804) (lf 720657309608706068) (lf 113260302033030)) (node (lf 101716705222821) (lf 900827138327379996) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821735768226848834) (lf 8486276985408123666472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731139264549) (lf 129751768203276) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 14429708439) (lf 141304224751841) (lf 792721500716531744) (lf 14429708439)) (node (lf 3288719405) (lf 878307492533633076) (lf 3288719405) (lf 3288719405)) (node (lf 5302181903) (lf 8265042160611307880494) (lf 5302181903) (lf 5302181903)) (node (lf 66527500754985) (lf 130852890460196) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 990879889489084556) (lf 3391803) (lf 8707854091473201627184) (lf 990879889489084556)) (node (lf 2023591) (lf 8264843990133075312664) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 12013633548) (lf 16711868629) (lf 16711868629)) (node (lf 7449960495) (lf 5682263784414951669772) (lf 7449960495) (lf 7449960495))) (node (node (lf 6644080675) (lf 3457383) (lf 6644080675) (lf 6644080675)) (node (lf 4228341807) (lf 8412553052910864777244) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 1112519960179884058) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121131109) (lf 8560289126291302236172) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1597587) (lf 1040503) (lf 720654011073822734) (lf 1597587)) (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 9371900838335818137628) (lf 70922862567457) (lf 70922862567457)) (node (lf 140202833862815) (lf 135805256138812) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10134659219) (lf 70927023726687) (lf 1062930883168305172) (lf 10134659219)) (node (lf 33538393350181) (lf 1116999920575774750) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 9298113868637915480104) (lf 128106595147973) (lf 128106595147973)) (node (lf 125909316706469) (lf 90169885884436) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 85232590957989897477251082) (lf 3326221) (lf 1153009474127659040) (lf 85232590957989897477251082)) (node (lf 864788446912544936) (lf 900827140743299136) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 102157552558725185994768402) (lf 8265096210403906191418) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 128108474212521) (lf 108864805060676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 122606352326799) (lf 3162439) (lf 1062957271447371844) (lf 122606352326799)) (node (lf 16711688377) (lf 9371657643955939688476) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 655411) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8657952877) (lf 720652910220017676) (lf 8657952877) (lf 8657952877)))) (node (node (node (lf 882795696851353733) (lf 17249018089) (lf 990869989521588238) (lf 882795696851353733)) (node (lf 8412526040113556504708) (lf 3473791) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119008) (lf 7822176178857304195102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70925010313297) (lf 135805256138832) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 83418980840616371656237060) (lf 9408965512754617893054) (lf 8117306067439661121562) (lf 83418980840616371656237060)) (node (lf 97318390243469) (lf 1135014319756378152) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 9371756731943835041836) (lf 1925327) (lf 1925327)) (node (lf 9003074085041038983332) (lf 108861986488346) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944730714125) (lf 3195163) (lf 1062939679261163556) (lf 15944730714125)) (node (lf 93091568025198314593337380) (lf 963886881576763476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 9372062987713613070400) (lf 14295916741) (lf 14295916741)) (node (lf 16040943843) (lf 14898937936) (lf 16040943843) (lf 16040943843))) (node (node (lf 2214846493) (lf 3359063) (lf 8560280150977884684358) (lf 2214846493)) (node (lf 35738222026781) (lf 6862963500321660567580) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070931) (lf 806229005090111500) (lf 14967070931) (lf 14967070931)) (node (lf 8657903665) (lf 792710505600253964) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 81000834017453136196747268) (lf 17114816747) (lf 9445723835731228196878) (lf 81000834017453136196747268)) (node (lf 8486285992611741450374) (lf 1008913529116033048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9371846796239801221150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821409) (lf 81373255860236) (lf 17248821409) (lf 17248821409))) (node (node (lf 2080579607) (lf 8658067521) (lf 1071941381092147226) (lf 2080579607)) (node (lf 131404458762415) (lf 878304193596047406) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480325) (lf 9150539918246993887276) (lf 15906480325) (lf 15906480325)) (node (lf 9076843046387410583718) (lf 127554087092256) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 88521223397525) (lf 3440943) (lf 8117450194722365145136) (lf 88521223397525)) (node (lf 1515699) (lf 1144037459110920203) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104127590605) (lf 140753058660456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 123705863954585) (lf 3490145) (lf 1153051255569743952) (lf 123705863954585)) (node (lf 68723570810909) (lf 9150368772665060474908) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121531399715726983244) (lf 135799215980558) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2007219) (lf 891789697402585100) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2214715405) (lf 114852565098911132447113276) (lf 738671708118220820) (lf 2214715405)) (node (lf 828759099802173604) (lf 1026927927893983260) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127007486189767) (lf 7379508369780556333096) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971973) (lf 84671925010446) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1261025489527685140) (lf 1157564759124410592) (lf 882793492458733600) (lf 1261025489527685140)) (node (lf 4362477615) (lf 1008913530995081268) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 9297996781644673400884) (lf 14966972615) (lf 14966972615)) (node (lf 7047258153) (lf 108863462883376) (lf 7047258153) (lf 7047258153))) (node (node (lf 18144022454287) (lf 3244349) (lf 891820483057057852) (lf 18144022454287)) (node (lf 4362543157) (lf 9150359763266782461976) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 12013699092) (lf 15101255833) (lf 15101255833)) (node (lf 69826438324327) (lf 7231790286609372577804) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1368227) (lf 3260781) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 7822284264148849655836) (lf 8523341871) (lf 8523341871)) (node (lf 8265136760400524181660) (lf 98417028759584) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389566549) (lf 8781713105571002810380) (lf 8389566549) (lf 8389566549)))))))
set_option maxRecDepth 524288 in
private def p43143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea9c8c13b1f294e3e90b897c8a8b15149c387f0a69b0bac9a6538d82760534836533b83524cea9c5c371087524a650d8928927b24f451589929387288c4e1538983f608f29c3c4550e8a131a9c2c7470e8a1fc29c1c83f11fd4c0e2db9302a703131c9bfc7410e7e1fc29bec29b003201f28e0d32506f6210448451b7942246ec27c91b6942313bc27691c0937328444dc5339832e4ce29bdc16d0bfd411e7ef8081208d4de62e1812ea6ef080414d532b8cae4caa9bac8b50c554dce3ed87e511314dc64048898a4cb1374932536f806a0ae4034536d898e4dae22a87f0a6d31d0c9b253678e86131a9b2c2b924d94d8e0fd8236a6af05849ab8062a6c30e7421d535f8c6a17929aec33904354d6e00c933ca6b34c940f85357896e04b29a4c03503f64d224c0ca051301247e4c2891ea6ab151c2ff535385d601e29a8c54b0bfd4d3e4538796a69b1d0c14d8021098d4d2e91985e4a6930ae411b53478b6e18aa9a2c2eb0e8649b29a1c81311254d0622784e1006e1aac236533f8142226a99ec74305354cee05093398b8604b299bc4e502de018a99ac82b104e18ba999c82b104e1892998c2e100f1250e5028942a65f07ec163532d83f60a6a995c8ad0c554ca60fd823aa64f28044e75325886210dc1bd5323866e0cd401153218da2127c245531f8a96167a98ec84312114c6e00884e700d14c6601d84dd0aaa11aa98bc4e30e7a131a98ac199033a0dea989c24923e528064ec8a00a6231384034462d807a11ba314c62d097a18a294dc827081e4a6a45dc82711754c3e42e8892a61b0e8c143530b9096207c462877d11414c2619880c7072e0d32983c11103e54c161b2836103754c0e3288602936726cc25852c9881210f251bd2c9146d0ebe195811b075d4c0619583aea5ff0d941b081b0a5fb261c97dca39146d26264c48422a5f320941d18846a5ef16d40c5811ca5eb079c2204995945a2652979c11d25e3485c48b52ef923e26144ce49679446259a976c0b1068125d651c8974a5d7402484180831ef54ba673592e781063a22972c14720d54b8e12986dea5c30dc408b52df8d2a1fc296ed2b306814a5e41283a3252d4a8e9518340a5b7209438e8846a5b31f0c3dc87ad23b94b5e4129296a5ab14f43f852b5903a0e1495a52d382220342968c4130f2926fe40e87f9242620d496489be92db056c7cb4913922625b21a0c32906814b3e4138857116d4b3651989b8a5970cc41c9881506994b2651c8a1ca5770e3c40e92baa58f4ae41364957941a255a962c98b1443288c51052c3902222524b8c06f12e14b0608292bf9222289a1a7c331069d4af642b8892a57709b441a92b992ae283451252b786620e4c1a652b5906a0cfc959c965143d4ac6046928e836f10540d841b383660dc40db5069a0d2051c84452af902a22524c7c913131d4ab60418ea8a55719a435a4935944624d2954c0ab020127de50689f6a54f2094405929d06c6211a952c825101e0e6442352a3a53e0402508ca331265245648a8a110fa94a8693d8930a53f2594499529d8cd21b7a4c4c98912cb28cc4b2529b90c622ea4b7c91512de0d724aaca2312a927c651c89f0a53324d4511898aa52f20244234a0b941a282a94ac7e906f54a4e1c6826d020a24de4ab8a0d126d4a4642b87f0a51f020c740528d904e104c45d88bd0fd20b6c1bd528b9e023bfc2498efca513215c44a493981f60dea488c91112714a1e77784931dd54a16199882710c61fc21a5c33106954a0e42783ad86560eb2940c0831ccd49fe0418e90a4fb39bc0408f00a4f728e44df527990ae22e293bcf2f24eb020c74552739cde39ac2498e6ca4e31cf4936526f8cb604440b681f2a4db07ec14a526b83f2097a495ca051255226e2de812c86930cc41a4489791361f6444b526990222264933c7e50d6d486640988988d7f10a41ae9219130d1ae641482570ce21b72222c6b90fb61afa220c44506c21102932c16d0aaa17fa931c0a1025949860b7925f806e018a92ec8170d69496e47a8409117549661d08286a4af05ac92952558192494e0198062a4a310d4217837aa49f15b4244524d858a139c01a8064a49727f44cbca1b132d49261cd8287248f0dbc21e45679046159a922c4e5006605c40315209806e48224b8c2cf12bf0d744af8a2312e1122e228848aa48700dc2708064a4830afc0324961941a2582144c2530dc10a0e1418363051148fe12d86690db948f61d09210a4770b5c3ca5239872610fa91bc5e5246b246c919ca05139948c622484d30d1600c422e522f84ae09543ca522d90221fc2915c737098d48a6018844908ba0864913c99b129f27644a752258b7e1fc2911c41106f548862e184c6a43f21d43ad45cf8b9e1d6a90ec39d0885486e2b187d5138228cc509499f9456267a90cca3912dd031620a8857018924865158920a42f28ac49e52159232253650d894c93bf27844ef52138a36158a062c8270c3e23b445d40c18182031401152119052094c1bd520f881e218c1dc520d90061d548fe520b8a1201f2904c4e108d9481e413878d240b096c37142cd8ef6092c16652038dce1bfc655520184a61b728ffc57301de16928fec6e70cc61a3a8fdc37f0652083c1e7833ea3f309f413a837aa3ef013c24751f586fe0eec21151f38cc61b1a417c81d105d2e0e1bf83891705) (q (ReplayFast.packedGroup 6 0x182a21c2b500c1497e270925ea8830ad4921543f8942122aa1ec4c50f2150ee16b8324a69f07f49a754398cbe168aa1bc15f24c550d625e82d500f550ce0fc8022a86316bc08f542f88720c92a16c97b148550ae0ac802700bd50a601d8470a84f057c979542580260a52359c69f0d661fc22aec5c3143514be29984608a3f14bc2ae80990a3d508e405870f0cd21adaa10c0090429502e01c940aa83f0acc11d400ba42e16bc005811ca83b0b441bd541ba42e16bc090800b80162432a0cc5af282f025c09054158d8611eaa09c4dd0076155423853c9a3f20c929e2c5010da21e529cfc5b51461043e084810f06f54dd62808488a69f1a643668672a65f0b84995c50900f54c8625f8294a627140c026807ca5ef006414d52f38142034a95ac5b90b761a7c3f8524f8da6097a909c743267a4cbc14b51ff8da2122a8fac04d132147ce281804d00ed46de13c83269fdf14249be45458666151251cc7e1278928ce41591fe9463009c9794a2d8ff64ad2515c2b32825288e3a0934e943714149954a198a0a4dd250bc05925ed28564109312942713fc9274a11904247ca364c8210d911b2e41086ca8d8f2084363445b8892116a22fc44908bd1186224846088bb112422e43b186560ec22b0c8230ac1158e4118562941b208c9094833903a20ca41bc81d106d20c640e8830906b207441a456590461592451c81f1145229640f88a49143207c450447d889611f2090c0590241047e02c811e88ef112c23b447b889611ea08ec05902390cfe194833e86870ca41a1407180ae01c223cc44b08f127b61f791f480bf015402f49eb82be4f224f0c9e1236d27a6284939e93cb141c7f749e189d628424c8c501264102764c8809c92f726444bd49639322258a4adc99112b525264c889489277264449d4985944627aa4a3c985128d24be4c2892e92e728b44b9400d945a00324e3c9e1138d26ee4f089ba934f27844d349d9941a27b24e9ca33142526d65198a30936328cc4f44977946625da4aeca3912b9260e4ec8982921f286c48749a39436268a486ca2b1219242e515890a935f28ac4e947d594321f524d6ca170fa926ae50a87d48ccf2794333451f936a147a258c9af096126a64d684b092e726ac2584925936212c2486c9a909610d764b9835c813b249404e400d921a0032487c90f0019242e485800ca6170ffc98552e390524b8a93cc82724f14b6e1d192da8c5b113c31652a78e1e4a9a94ec8292539496e413925aa47f20a491f428990520a22247c451091d121e2288486a3ef11448fb48b7904e22da5c1c38b170522fe41388be9173209c45c452988a614a2423c825108d11ae227846a917b209c45e40a9866e02a21a6c33106991b7e41486dea40b20a490246e390521b8a36dc8290db547ee40291faa40320a490046dd90521b72370c8290dc11236228848c89131144244467388aa19ca234c44f08d111c6227847088df113c237446d889e11b22b9c82b0ae5501e2279406a7bb14249ee5319889e4c62938c2bb24e148262279208a8270b540c9807b097e49b2a08c04d0a06281616a807893af28144eb52f380aa04fc04b92f300bd503e00e829102615036159926ca8170dec087834501a1502613c823aa80f00f426e85530d6611c2a02c65b26a9500e28084c6a72316ec9c8540188a2127498c53ff83220dea9aac4dd26a94ff632d926f0222152c21981eb262a012c16c807927f712cc25e85fea7f3064c44d81ef002e0294216843300ea4fde16c837a940f276450353f58d2e1a9c3f853f389ba113c2a38470a7e30acc16a81fb052649b425f8747077201ea9f7c50905c21e52998c50926614f9e27293e6a7db00e411d53eb83ea4cf29f4c4e502de4f9e15a8066a4c3137493053e581063c429f1c81111254f8622784dd0a8e00f423553df8e860b5c14a424190ea179211cc241002608e29eec04b05da01e29edc81111314f661c9839d01a14f5e0d1837aa72316e43f8520fa41e4e7a8dbd1b709e613d48e95327a64e1d6a85ad0b502a24e4285acfa3028a42d29b8c90526e2241a9eac83f0b4924fe516893ea7a70ae49a253d1a7a205240aa90b4a7a3445409d90d6a79f0e6c21d53778e8a4dda91ec5a50e5648f439153cd8e561ca433486e2a797064c9c94fef8b8606a47f75395a72a3e7c7c8813d1f9d4e569ca813902a643229cad101028e42c28c4c453098d438e227803d08d940668c0886d2311401680c814902b6401280cd00f02824062256c333241d12ae5928b2f119a2caa253c02f095a12ac25385330bce116c4e6c9cd140a26627f7d39502593e668718fef02923e62871c14502ba438a9e4c193267d4f1e43088baa16f0b9c1bd4f9781ae05e22a2c6030bfe2174409854487730ccc20683b89f1b3e340a8813b02aa3e5a7c6d0b702ba05247c650b79f4a051485b53c58fca1d0436f879aa787190c2f253c1809601e29dfc33307714ef63a18294a777190c69c53b98672035a9dbc16b022207aa9dac2b924854ece15c93b183f60a624faca2313e94ebe0f781eb073a10f29d6c5210fe14eae07e80b4a6a3193c9a853a98ca64e0a9d3c84312054e9616382eb27471d0c9964a1394261f529d0c03302ca028406c539f85d64e763a18796a737006411d5399867203629cbc133272b005c03b537d85d61d0c9be539385d6) (ReplayFast.packedGroup 6 0x255c4b45581ab02498ab00c19f03e14ff60b693fca7f3058c9fc55fb8cb657eaaffc1632bfb16f42ff55fb887220fc4468908abf313142ff55f780924942afac03302e201a2af9c53d0a925422af8c5c32bdf059493155ed822a04341bd55eb832e07aaa35c50528d557a60a385af0bc1579e0af819724c557960c981eaa99f1a94a6755e3904a1c92a83c76f0ed22164a8355e184f2577e1608326abbb141c0cf8076abb7223432e8603098a1d92aecc19703dd575e21c81f28a8717f439d87390aa6150c3f855d588720c9aae9c5292af1574644685fca7e71ac49f955cf8d620b04238948f0ed153a639b82e10a124f74a748768ab9b141c31355cb8caa189aa48c097292157260cf932ea92b067ca4a55c7811a3f42ae2c0831cd14e062289380ab87170c0dc52218e864882ae0c7370f2d567640c959ca9df1d0ca7755bf813e0deaadec4e700c556ee0199442ab7353b430b55b790ba4efaadac54f094611aaa62c4e7298956ce01984e700c956be15a95aeab6306b403b55af85aa019403c84b900320a52ad6c6690fe156ae2e08747098d56a62e085bf2af124965008924ab4f141c03b55a58b82131aad1c0310d161182ad0c5710911567e019816500c54d462db817126a15676118834aab37059492f55718a9e55c29c0c50127015666272816900c5565e268853329762734a44559590da190c2f45593870a20c2ac8c56d2b0e1b74247558f89a6116aac6c9af1391562e30185ff102621643f85589894247fa3c2c5b70ada193c24787850c49561e22884a11425561604b954aab07218c20788b8935b277c4d65581881a04c2a5dc02f297555fe4da8878aafb0b0c032557b8b8e1714abcc69b0d5a1fc2abbd2330961530e49f94c2aaeb0ad403255738a8e55c624e846aaadf05a492f556d8d5608f2ab5c03709c24902ab4c6cd29a5559e32785fcaacb138c3b45563923e017a9b6c8872a124db2ab0c8110d6d557e27c890ca7ef01dc9fb8078aabb0e5c1a6550baa16017a176c2ed05de0deaaadc1fb057608ea85bc2e3216d55660d681af06f54fde20893f6a91318dca44555782ce55560508130aaa711ac236869729195546049800901b20ce410c554f8446008aaa6c97b0fa9552e0c085b50239552632c85fcaa8f0124aa2c04b06f554ae26f952aaa8700f425b85c70b8a1acc238541589ea50529ebc1a727ad5506a8484c69383146c2b18539259a2702a9fc03b2a7b137c2a7846aaa77006411e553992de254413655378226042c1bd551f88a2547a979c16725e554d6028837aaa67025c05b55318e7a0adc3b4552f8ad214a2a0fc1fb283d54b61008672aa571ac4a63552988160bc28ffc50123fd549e3519208aa4b1b44393552389ce0b1401a8068aa430af4033551f8e6e500aa8ec4e70586019aa8dc6d5091954664948940aa2f062c518551585a20a529aed35d08c1544e42e83b8aa23152c06a550f8cba180aa86c4f50d8611daa85d2ef08b9542639d95078e721fc2a82c0d101a6540e40d834aaa031dac26388690b4e179aa7fc819069d53f604b813f142d53ee10086baa9f308dc11d86af069953de446876aa6bb14ac22c935d01a953d648f89b2a9e74e443f8873b098d53c63808bb4a9df0bac14d54ed92e62752a75c44f09be131aa74d29d0f29539e2b58528a9cb171c1db8130a1c7137c87153c58e6e4f12a71c01d0475438e35890e2a7db4fb41a640db8ab611e206ac0db00220352a70c5bb0b7a4efaa6fc73d056e0a52a6ec11503e5532e27186af0d3a532aa6dc19300f953662e287f0a9af4cbc17093dd033a066498a91f908660c92a6ac2eb24e1534e27187652313223c443939123121fc2a68c193286d533e1608279007208ec00e80d2a99b138c350869529974e4430185ff110e4b52a64c13f28bd531e39b82c10ed151be39e82b728dd531615e8064a9771344a5d54c393aa185aa60c50300f152f624a94bca6a714249a954bf89c622343b254bd8d0a1172a5dc53308b552e61ca834ca96f0e5440d834ca96b0b0c92154b3907e197c48454b1807a1ac423854af9212241ca56c857117d52ae2078863117d4b7e35092dea95319a436e49ab8d1e27644d554a791d62252a52c4b3097e1da2a51c07700920deaa50c54f08e1527ea328298a93b4efc42e876aa937250c25854998cea1da2a4bc7370ed15256283862aa9270b5493854918b6a26cc4a3811ca91f1cec39c948d8a7e15343f8548b8b5e0482a44c5a90bc1520ea41845ca90f267c4c954858ae203eaa41c993133e11eaa40c6a50ed151fe42e842d08724efc0b18894a8fb07d414c547b88164efaa3cc1250b8a171c14c82010fe151de26f86ad0eda204c238547590262252a39c319052951c62db84ff262d51be26f86a30ed15146a289466a8db00d415f80609437286c456943ca8d722b4312546982224f5632f93d4a8cf025c0a1811ca8cb21941dc546386f6518607880f50045517e04b811ca8bb05bc2728066a8b700cc0305459902e1562a2bc2b5289a004c0305455902e1af2a29c533005e135c4a09217132e2724297874d0bcd1d3e299802f09ae1d443a785e7139a14baa28c93d0a5d513e3f586bca89b0ad49ef544b8da2121a9c9c509272548862829220a89315b4243544787520a62487c295052e07d41d4890f12820482a22c0350572))) (q (ReplayFast.packedGroup 6 0x7c4b15921305ca4c9406e8b7916fa2dec65d839116fd2df65be83830162337c5bfd62302092df65c08b7f16fa0e1441983c7109e0fe450e897507592de66238c5318962de41c880b12c493e3e0ec89089ed31f7c3eb85a7096e5a74abc96190cea1a8415b96951f763efc7e28f691f863dec7c7802f099212640c5809708ba24f408e5695ad2a40948199039205e00a426784992a155a56041908322da430cb4a915c9edb3f540448f6cad1f1174913821aad171a549c85683905620942cf40f381e6008a9bed37d04660b5c113816f097a16f41489647ac6e49f6940927cac1f35dcb1b80811b21527e19a8201272108ce1199680a6fb16f42dd8227241f5874b1581f085230bac03c8019267a0ccc90742278b7616f425e822705d608ccb07937d111a5a74a3296ab2d0108ce26284bd1052209c3cd42278b7a07aca328227046616dc2de81eb260a131414c829703f607fc148545fa25e5a2c7dc5057a0ae45667e38f7501123fa282bd057207745c4041903aa0af023c0409056a25f0ac4157912ea27f44fc8ac82ab226d44fe15282a1227d119e14f8fb6844f16f40f59465044e591c445945e844f16dc2de81eb046651949828013044e4cf4172829185ae09fa119c1eb0b7a16dc260823308ce527c206829128c206eaa4fc467046607acb23888b293e1802b23c5bd0b6e130468c81bb06f203d407896472d01527e0f5823308ce17b4a2fc1f30b7a16dc25b84c1086210e403181bb06f203d4078802303f60a2c16396812d565a72233c1eb0b7a16dc262946505320a5c19a820105d206ec1bc845e846716f40f584c50026527c119846703d616dc2de80132d5a06ec1bc836d098a519499e878d2a5a117e9c8888b0a921802119c46703d616dc2de80132d5a06ec07b837906da00940be85a7098a12f433a82332d564e44b5286692d5e1a5c34a879505920b5c163803303e623bcb4186010e5214ac248945f08be3c84b42ce8901123bf2a2fc9931242485cb59945f09e20224b478070a8bf39fcb5a90092d0a517ab5ac7bb1d295ace4c989211d1a5a9c79756af8b6e07ac2de80132d5a06ec1bc836d2d564e4433484bd01ee5a942dc85bb2d5e55e40f99683094a168ab58d6b11fce13247ec56b189aa133c8ce56af846611140f9843924c20b1ab55c88b102e1802233c1eb0b6e16f400996ad037603dc1bc836d08ce131425e879705ae5abc2f696aaad5f131425e87910c0223fc40693910d9a3c1c74980891e815ab6208840d267959e62a4939088cf07ac2338601111659e4b55c59f11f207cab54c60b141934661b984112d01119e23381f29463136c51844678a9217b40f585bb0b7a16dc26284c1086210e4b15967903760db41bc80f501e24e4410082990046346401b803d08ce5a741634d19897a16dc2de843103760de41b693912d4a0dd421b85ed0a960d3468c56a7808613dc0384d19887210dc37282871a315a9636b91f69a3316f42dd962b0dca12942d196830cd23464b508f212d47125479756a18932125c78f4d199a323c4428b8d1b9a9a1bfc6484d199a325a8468d8bf1078e304ab50c6ff18fd346e1ef83c51a35346668c8c0d078a3422940c089250141060409040acff466c0c59040acfb59fcb3e569f8ea62f3a7d8c2a905460a9c7d8569d898a12dc3b255938ff6564ab4dca2114115a664ba8a2ead2f1c243798d5699571bc4383870b19555a5626a9516ad27131425e96919052209c3c8568f80863bfab46c4c5096e01a40098298ad170ab47d75689809e122ab43c03901a15a16804814120595a0e26284bd11e61e42b40d33d26ee0cd49c855bf8072035406983312b7d59fe383870b0dfa32a2b3ed67d0dfe1c246aa567d992e1bec649567b8ae612042d25679905616f42db80f7037651941b4841126ee4e42b07c5bb0b7a12dc26084bd05d6583c9be946524264cf40099336a6fb07b4b15937cacef1cbc277890caceb22b43cb5673809a284ab38d2350bc159be2d484ed12e5181e021847a8c03180425b8606acdb0ecc1db88b8acd72174b0e5669a46617a2b33c89f0c3159960088062acc7058c44d5661808611e2b2fc5c3032e189ab2ec4e502de5482b2dd419017a0f1c2f3565990ea179aa33c5af28cd595e39e8298acab0af49215653939a179ab28c94713a1593e256933cac9b245c02f564b88b627342f0564989ce494ab23c28b004555f6273957ca53f0d0c94f81028edf1fdc41747678ece12e43b7564584b61b7292dc8570c36496ab21c1050c9624ec4f1564180464c8c12a837aac7f037c0e18104a4471fa43f0825b244558f642c885b098d54f601d849d2a7958ee1ff88a0ac731ba450856379cba3a140478e8cac6b0bbc0ce807aac67113c26e84c6ac6313940b785feac5f1d0ca06562d8ff620d2b15c403277d58a60f3843ea9830134a60562790962282b12c7f90202588e95f8832ac43037cb0fc0b10201587609183b8ac3720fc32f859eac331cdc3b5561790ae22ea9afc5a926bd58562db96138a0a131aa04c03d03f61aaca045611a722221c2fe53f3807a4fcab07c2d50e861424998932f098e00640c9946526794fc651593f0ac1b217414c560b856607ec26285bd0b7649b414c82d3277d582676980871d0d581e15f8068ac0b105445f55d18cb25742af5c1612bd5490601a9240ac07) (q (ReplayFast.packedGroup 6 0x5282af3c5c32bcd5d1635196beae8716f40b19404ae831a8c236573f8b52179ab9ec73d052952c626f94b0aae71374ab94ccd89ca3332a32c12928c95cee2b6859caabf16a4aaf573994724efab9bc1dd25c150b627f85050db51e661fd8853075a50b445047938f3212fc3c952b3ae364accac956c38c6659dc4e496c2ae6b0284095543388a20144a19562f82b2055c789478f8ade189a3c4c7890f1e131a9cac2d72c5d21ee427887a90f31ff4427875310f13e367c69394ae67183408340cd90360334aae573184961dec508572f8fee1c0cb96c38f10615cae1c78709106d5ca63b888a0ae4f152c1a6570187f65c02b92d27b145d5c8e2c880d0ae430384080571f8fea1c24418571d90020d02b8dc7fb067d5c661c99717902a0d2ab8ac0c702e55a5e3fd9696ae271df446988532c755c4620988bcae1f212c451570d930e5c2e97d88a0ae130e24521898f08514a6694c80feae0f26d450f5215a42a0862b82c65103d95c0e42988a2ae03214c30788a2adff101c21f56fd87320d32b7dc399101e0d2ab7cc98112355bde40d80cf256d5bd697d8950ade7136c02f49a9932e26a2964c39f11e64b228c2c19302c24d5c0318017096601da7edd185054a3f6ab78c16900d1026e04d80df02395bbe2b886d906f515162a28130ace71144b3956ed85720192b69c41d2da55bae1cb8348a21f0244887544989fe5122b46c56d2d1959be265966eadd3010ca0a56e78986008ab72c2e129815b8e155805ea6430ad499056e1901e4c22b6fc0fd03d94e6e007939aadbb006435c848aadb71b6c37087e526ee4e1c1b785c3277d5b6633486daadaf03f431881f0adab16bc0bf811eada721c41f356d1800a0472052c0a5032204b2b67c04d23fd5b36357869d0fe15b2e1c28342ad933d0cad7c0871d2909961c682648d93092433186c8a7630aec9d854258d4a139c1629496a6430b54a128065001e004c9908078a84b0b5425984b9284a56bab63c2b509ce1cf40328013293b0a5414c82d329395b160aa86372d8716a426b8240ad831354015845aad7f128c2a38cc0ad7b07ec14956bb88b65ae64e685dead6f01dc0f8804900964c92b59c6a50ecd5abe0c991f2ace359c402f56ab833e47cab52c451093a284aae8c4e32ba15a762db9316ac3f0e0cb0f410781ca283207fc10706aa03fab4bc3851065546e028951aa87320fca1c5535809e54d2b4ac4e108d557f620a8132999b05a4afe4cc999921164666568d8b6e13fc3125681806e11c2b30ca330b3558de00e801301ad58961339623a57220d29c4d389058d583e28d8538aa77101c0da8365087d527e38192baa8071144a01544b809a140c244537d8c264bc607289c0a5d71404a2552e1873a10fa909c9b1143d3f1e007953a9f1f0e74970843e9a334acc1a14cdf89ba11c2667c4f72cc1330e04b8a16998313742344cbd8ff220ca656c5f31026224264bc61f082a22f2359c6b318a700f42384bc187aa0f6c1e48cfc931b26346258bbd07762f02625c98d077e0f146574b79ad2e325c3778c948243025c013812125e2017a4c6cbbf195a0f4466047e3a27e3f1a119c5170a2a335a113c227199e32f41dd8cc2844f089c66083c7195d089e1e083d3195903a66a3875719a500fe01f937d044e131425e80e9086e23bcb498797021a3f0a074c227007e222c07485f103dd03a62de85b728ca346411982eb01d117be4b0898c8b1f03944df40e981d606ea01fcc5326fa3e3c11385bb0b7a12dc5bc960f0bde4bac01f936f18965a3415e80e900c6004c99e82e504fe337c086858f264a1f8c41386bd270659f46d74cdf8a92583a074cf8f121100fe975960f1f1e314c9be82270b7616f425b8c4b121210c490996190576337cb4988172d02527c1728fc301d2043c01f5213844e3e3c5bc85bd0b76312c484937d24260b94b49810d26494bae08a822698a7151c6294a319d523d0c5188ec098a7583c2f8925f18a503a626080ed01d2008a629d37d11164bac44685b90b7616f426284b7097a314c23896232d261aca975c4c519765a4c9c84c53911622342dd85bd098a12f4009803d18a620a4b1292eb2d01589616b82e9058e4efc14c56238d6e08043348c538f221e542568c52ac1f3e3c113860103c62422a2fc16d0aaa00ec06c537d8fbe0ccc11982eb05ae35ec6d080891b213e3e4128839044e0e942de84c5097a04347c793911f864ddc975c4ad0f2d40b6b508f209f870b94174837a9f1f20e419982270b2216dc08685bd06d208cc17581bb05ae3e3c30088f903dd3e3e0b7960e9ed31ad415d86ba99771a5c65d4cdf911a5a7265dc6cd2a59314e14c82d7058d312e256962b12052de621c89088523098c19e821a844f089c0b784bd0b7a0a445bc8b7d96fa0bcc73780892c6d2e06269867f093211725bec2f3010258da5bcc5bd0b76089c90784b7097a13140b782910be22df45bc829d052e0b5cb0c945f20ad2df62de8227097a05bc148960b16f92de69be84bd0b7a16ec113816d02de0a442f885ef026a16e42db8f6916f210e45bfc83912112dee977805e96f3415c16392eb16f22dec5bf8b810106409419e902c97033ee419e8fae96ff3c4419e913296fb58dc9408f0096f70b1c5bd81f110723e3a5bdc437069232f43a98cb696f31fcc3ef87d7037a230440c880b1f1e) (ReplayFast.packedGroup 6 0x39bc7a181371e02124422b8f2f1db24e8494380312b4614ac9f58ec112fe3cf4788841b10ea1e8c7a295ef27765d4645689e8a7773cf476c8f47112e11049dd55ef8ca65ffa4bfc2a30c9e13949a885b70bfe17f47548f11026a21a404b841b067a0fac4bf8929016a03f43dc85a5107e3d1a9f5c52b0352170caf78ea90a663cf43278ccca7435fe47a141379e02115cbfe93a11e5e4a1c76c8f3f1d8213cc3d181810b6a3d1409b92451e7a18dc78896c5139226bc30c889d13d104de76082a30d1600c4bd08ea9128a04dc4a7898305d63c4420d833d07c608641d493eaa7433c0422b8f2f250e3b64ad1868b0a5660047548033014205949d080d3072e5d4479e8f112f125c5c0aa88751865600629585331e7a333432c97ff8f723d1abfecf012ff34f4cbfb57f1afe21964442888b25aa3332bf0c54b2ea15f6e4e496c4ab73185c249958aa75322b49d4558baf56024477f532782d245d62de86048c2f5f6402697ef1cde561c7a185030922013424586cf0912156cb6784510892134cbfc90f722da45cc39784f90ae215acbf091332b461a2c2959327218601640c085b5136612c4adc894713ae45acac2861709ca420c318863d02e217fcbed9174a64f1cbc78882ad0f3e45d4ac5916b2d8a21d499357fb94021d6abfcc4912d9e5fde3d18f44afeb01642da949b2b09562e27281690b7a562abf9c5bd025d56e62d486372b715fc627281692cf31964b3c579f80b25e7abc5c5c32f155fbebec84912d9e5facbf6cf092fcf1e8478557e1809a114415c803503f65f8401190b704f608ec11b86a9068a1fc405487472fcd5fae3dd97e981223b82bf0c04d08a20ae401a81fb2fc2008abf3c2b9006a07ec9d9827b076e08ec35487f0afcb399c0488e62ab171964ac584c6afb35f647a097d70f6a3c02bf1c2eb29815f6624c97d8afc34c4c1498127881a049c0da57dfafbe5a8eb518f40afbf12642498f34afb35f64beec0911e0d5dde2729776afb759e44459390acf3180cb3c8600afb33b6424c8edeafaf3d0c24c8f5aaaaf16f4aab57d582a2055c83b57d385ba01ec2038322aa9f08d4aa757d184724b2c19354e38022538abe7c331066a08fabe6c15102ba4452be5c17b2f1605dabe4d23500bd56c602495b0af8f16bc0a385e4af8b12dc262876aa203012c9fb5079905220ac026848ea0e741e40ae815920e541e6880815720f15f0e0a281571d355f0602f92ef08b55efe16e819d00e95ef62d785a91d895eeea5d893d28cd5ee6319863f1eb15ede21c8f1caf6b10cc13e8326af6713ac2768f3281eb0b84bc796350e6e14243cb80f506461fa421c88baaf633a7476d97afa9764bbca1557ad9dc61eac77257ab89263b5abd4c61f0c46167a0d6c049035a15bc04f810b01f544ae319863f22555e9e30080d5111e0d2a83dd12302b241eabd2c829091d53ce27194f2af47138c3b284c50bf95dee259977aaf433aa476095851e7d5e7e2da890caf3b16d40c0811eaf371cf416a8296af330cdc1998130af2f18ec32291e2af2b01dc0d193f6af2725444ae82ceadf3017cb7c83e2af2307eca3d54d98b8e5362a3dc29928f60a52bc7c507033e01eabc6c015004208dabc5c0a102655e2640c834aaf0f1f643f286baa9474c54a5140f585c2142439b93ef26621e5c190832300f603d420a839b24215e1641580f706f5578e41495e2af07068c8fc578187265bfab8fc32106460e6c14254fb8e7a0a649d894faadab204435d567781d64fdaaa9c67510d21d9a148c02d05214a7e1c1929ea8f3128caa95451898a51e2a0dc02f28a1312e02c941a801701640054bc19782312aa8bc5b52a2d048609f8120ac531334b3b55db89c6576ab10c3832c41564627f95908f0b13fc3c24a1b8a0a286aa29c4af28a51d3e257874e8a3f112c28f52b3870a4acaa5ec13d2da944be46b971e99570aa48974b7999562de201fc65d007d52061c996288ccf00c4a5e444d85825202197c44d0ccd0276197809c8a5f00bc297534d8a124d32516c32914595cde2039736ae631b9cb98571b870a5c6a303c4f70c0d5c0e1fd97028d931bb436456cb8ff65b2a65dc745197550261599408ab6b00ecada55a389a6568ab16c3852c5958d62849634aa5f16fca97535189ca4d42ab8c03b2ae150ae26c942a8abb065c2ae54198286506250ac6ed14295dfe28381af082601f2afac4e52be94ec639e93b0ad2b00dcb4a568189c25a02a96c7452a595df640a9308a69f1cfc9a752db90164b6abbdc4bf0ed55de649e845ca7db4fb411c57778b7a500abbac49528295dce07581b8a8e31144a3857718b7a058c301576f880a0bc2bb6c73d0ed55dae2d48616aed3245c4d78618aecf18d4b33576590321ad2bb1c2d70645284e2288a12a5a34b443c84195832a10b40f755978ca217fa196c32d065200a410c5311806e4c4299fc167267d559e2db95669bd3053cacb4ddd9c9237740418de8aec313fc263575f825a12f403b575d8f321862badc4e30bfd5d6606180228bd717ac26355658e7a5592babc56d09424baabaac04d2b115d4e0269586a6d7114c9b5575189ca57d40b88033014216f49d080d30c0a20541cb82b90695561609b9584ae9f059499d574d8e860a5aa99c1372a655d2e02696a4a4771d0c91d5749889616a4279890cae8f19d423454a18076)))) (q (q (ReplayFast.packedGroup 6 0xdecaf687e70fb221142b985a10ab202ac284807b266e60dc79e44a7aebe461208ec4f92f3d026e6798137309a613c08e809b094e003cbaf80772186142451144a78136613c09b984d19e6461486189a91445026e09b984d023a613c679809b001e00d4aee80770a125fdcc1a409b80b204dcc26811d23e6613c2698cf3266e26a404d98550b5e129c788814910ea1e8c8a99231133248cc2f385e50a6618c49db90a0894f134c224913322e6459c918954b1325026e4d4811900b204dcc26984f09a633cc0de806b1e225fbc2d7814910ea07eca2282b902d60194c229859097200bc04d97bb300e129c14c947b0c1e1d3ca55885d19e126a69c9811db09e04dc6798193023a430c0c989a914471e8c86f49a9832637cc6fa8199033a14249ee95ed0f724384175874326a6197c992801903e60a6c511961c894f1124a5d815b094e26a208ec17d309e6134679983f001e00cc08e97bb21064d4cc2b411db09a60fc0198035004a04dc0cf817d309e33ccc1d983530a6196c08e583589a61124c1a411da8ba0a740b787a323a6454c2da8f11023a4282c1fc137033e05f4c2784d3309a33cc2249337307e6154bdd985b2fee60d68b6913322e613e4c1a585bb056616684198578f464282c2ad16b30a71e8c8e5583fb09e04dcc268cf3307d61460b580d0b07f5fbc0be97bb05d660de2d793dd0a1206640ce84d300f236846d28ea9002e57b40b580d301a2502c29598371dde568c0f98f11133218c40a4887526955fbe99b8f3c823b025c0a0833d023a60fc4a080fd2fdd613e6798f42b09b33cc737584b908a1ca2c24c551068e035abebc78d0e4933ce679849909265f5c7838eff1e125d54bf35847afda60f6b289466afaf1eecc2084930f765f5cbaa8f36b06b01642da872f306960ae0b59444b00f52ec4e697ecaebf003c008819302c25d7abf6c5af0a66050c2f053598cbe4d629e9c34501a933ce09b982b19e65fb42848f09307a3c0c9e9800f006601dc750817d03265eec75c53d38992461475c85af27a60bac773978f1df648c478288750292601c4cc4cf38f7633cac22c065096646140cf86552bba006403284b7097218ac14c886328f557be28482eb26a601ec00c81932bde4cf2c21c82b104e18a2c1bd3dd2c6a14241988393294533cec1b8cf330831ebc7b0583f8282025c0f581f302fa105c08e89451282260c49483eb017a21a4295860099e736cc6d885092c6a4f74a518365307a3d34319830106261f0c7b1865f264a0bac679583da66e60ee0079352b06f36c46d98f55033e1954aee978f305e3d8428395b1009660dc6d98db103e24c94c1cc7ab1ec560be175978e943720fc32f819f115a286c31489070da660bac1bc115216d60aec158e66b06b26a4918583382da034ac18c87502921792c17c56f264950fe281943eb0571eec73b582580320b1c14a57f991de49e2bf8c1932cc55fae066834d102a1802becc40508794e1e41285a282e35c5c06a4137826e4e1c0b897eaaaa3134c22e924ba4961d6a4a4c72f2abd063e20e911e813752ec4cc92331256264c90b853309a6050c04b85af2f76506405b85e10bce026c1fc886d031e192c4a489e2aa971cbc27a890c92e71cbc27a8972a43714c4296921a82e33c047a1817100625fe20b8cf011e8605c4bfb8f432a963cfc2798f2f2eaa4d32aa5d7d91e854d363da8f4082e33d0c78081712fed0f8e32c860282e35fc44cc9233132626bc90b899b1306253c7a18f011db21dc4c128f3f27a63bbc34582a307c63b04bd081810b6a4d3401981710a963c44aa8813b2a9560967a197d91e015fc67808f432fe25fdabfcd7f91ddd5fc67a1923127a63bbabf5d3871cdd5f9620488bcaea31504c125387826e5f94bf5982b2fce5fac768850930564f4c77392311326266490b92332ea23c143db8f0d2fe24e1c78157f1ad8a3bea9c3cd911b2613949228ea12b0a3ae42de93872fe15d463db97511e1960b6a5d8533029e59a6b348998b0575fac78458298db2123ac13c0a103696096051952eb04720fc392478588a21e12c10c56928d5607e44585fcb01f0164c07581d8c663b72c0dc56d091d6066368848eb02f00d415c93288f0b1e14b0a5815808201e2aaac1652aa9285625f807893e7274c4f98a14b027245450e479b8a12209c41482eb0e861e6ac08c1a923e5603e2d79628b01b05f4bdd580b8e5e524602c9490b013101c21d58078c664d2a060c4b5018160161e992b2b0074ae4418426ba57209aac00c331066a08f28b4c4eb09da45a2bffc87516cd5ff64a097ef925202d2bf0c8ad0ca6241a7d3c5071f4d5f76075837aab73008c04f90b6824f01e425d84bf0a0e008c14d807501e303c4093558b8f661e848bd53eb8f5e1f048f753bb8c46240a9d0c413080a240a09bc13720f236946cec4931b3941e62819078826f4fac9dd8137133248cc4c989af242e266cac58f011e864e84bfb95b92fb31ee4ba88f46aebb06a403d55ef895a27a2adcc77113063cbc76c8eef1e7e13cc1f18ec12f4206042da9245269b3cf431b96c5027a1ee4bae943087c70a8c788841b2d8a3cf427285bd2fc24d3475483a9029a0cf41f153978a0e06a49cb558ba7763c047a197e32fed4fae73793bb89265fbcac5497fafba3b7a09bc1371b42364430bc0911b0d04debec86172b72) (q (ReplayFast.packedGroup 6 0x247448c89972b4614ac4c18f1110de0b5ca1d8417086662741f583e706720cf41d48ea9267a0444b1b452d9b4606f4055811102e23cf444b85310a5a179448a88e9126203fc5c258a1a5a254d2c4fd89314065d8c01584d500be627c13e989db13a3c42c4fd43b1e2210ccc4ec15702ba3aa40b88f3cb137280c77751c18d163bba501d89b01064704501589b8106280c24998933133614c7455893b1261b5cc4bd87b1e8d62564cc892b017d624e3d0989181063a5ac47c0831d0562363ce879f23b5622e0418e92b1130684313586b8d9e54b2bb1d86b2ec536b66d78dad06f50c7613882d10639621e0b683a6b10b209c3c9588381063d02c2ec68b0cfe3bca501ca0330ba61ae15893e4a153055c0ae90a8b0bb280c041985d31063c44041986b24de10cc0b8586b805613547778f3d30d648c20b8c11102da152c0b883a6b107020c7548f11010600ac26a815700be24644cb92311ddd62062d48f14a8170284a05587d9d525ebc79e585d94061b5cc2e939530fa280ac3fc2b3053161f6041987b8f3e3d12c2ec0831e8d280e5018e8caac7585c3cb552589425492501c7b714054d760418eeea65300e4994530782ae017a8a7c86f1e21280e36b8e98929b485ca334949904a209c48346d792926174c3e987b0922197cb5184510e92115c8a7843900b63d046d08eef1b4a0abc3ce8f450a025bbc36b84e91e7a58f4501872d05ae1e543cb86d9115e23acaf692190b491b5e2488da51b42197c21c85012dde253439682d70dae1e543cb86d913fb22bc47595ed0b492536157865f092200ac26a93072ac61c2c4fe8ea9129a265c0b6811126b961ee32f802b09aa453c22e899d123e3bbc157805f026a10e40f9987b1e7a05640888ea8b0f700ac26a914f08ba267448f8eef055e017c21c8f1102ae61eac3ed85d129261f47a04a038cbe19fc26a8a03260f36946d0867f0eb61e7443496ef1e89280e01584d513fa280c4cb891f0a5e017c9838ea8b0fb4e543ce8f44b0f749bc75456ef8a0224244828843115e54d424496ef0915558e434875b1e22280c0ab9562b0f3619422e58758e5e4e547a25873aa6a284a983c135260d6176041985c8daf14042a4853d26fe1e5c3ca88a70dae1fc2c38c2af1d0561764a498578f663a4abb1c2b11d0d470624c8e929293615cc38987512920abc77749498cbe5d8c4a484911e8a1cbc777868b08721d2401584d508ae4704ad1852b1e2220fcc3985a51212098408888691d521d6c19e89fd129a086a8e0c72f1b42369421c899b133a280448f91c10eb5174e02a899b13262674500890d123e1d6c2e9805e92935d8c21c802b09aa01542248eef1b4a36847a2868b24621cbc4c9899d2aa2252448f91c190d2017c482813503e647040f749498cae19747a28f3f12923cf2bb1c43930ba0a74bb1585d88721d2422b9879092236946d0865f107e61cc4838275115e47e4af685a301ee07c2420c5010da22104b44985d23f161e601584d51dde36946d09231132626744cf891f00be04d4c2982d71e5e50bc30386c11e2248ec3c98145097a22bc76080a523f161de199933cb0eb3a34c38c08330e161ce32f883f30ce2422c38d87109263a2cc2987a11d2d61c6041987130ae00ac26a8d7b1afa3a0c15792310f42267474b891f00be04d4743815d028a3a3c73f865d007e02940ca91f8b0e310e404187a128763a5ac37d4d9026561b641f94aeb0d705745bd58698ada13fc3135867b0b620443955865933a618e48f983700bd618635488150471617e41f872a9083140436891ff0e525a24028884106f6617616f88af0f25616e39587290cd21af2087c10f2b7d6166345875ab0af10e413c82b3064d470620a80eb238247e41688324b0ab20fc39458538a021b4491d52d58a924b529e1c86d2785613e01585fd0c0614ac09a97c0b09b22c44835845895a3fbab26c13f023a5932c1fd09d21b64e7c8e75105828a04e4882583b85623c424d4c99d123e26a402f583782ba3c424d4c1571e21026e4d4809b1e01609e32f8904b04b4c94a5757f3907e197c483576982c65fcab2cc5330b5259629d1c1451e2128c604f9826813726a4bb4809b2fed0e9e32d854b0c01026e04d805b074e0bac3a1982526a507b6088865b02da18040f6971901a90e9e1d385090136016c22b8a3100720bac3a19353274601ec00b801b28ca60cc27484c6b06704442a5983294630e9c284809b2ed20aa44d482eb2f1e01ec79f817d032628c42da8ec0874f026c4d497ee8227211408983a6b06b13ccbcf57ef81163b62bb4c9a91e8546ee8dd91d8aebf1e8c3da91d883fb11540fe8022a76f0cc406b514f8d1619fc8a751bb892a46ea9acc7350b6624329a2c25b0dc145a640886bc943728dc45049a9813626a49db8f090f423c2c9a28d910f663c1c6c987a11e161edc7868a1b1e0a5d548b4883f0cbe142426a802b0a2e58d49ee95ed29460d9421b935903e6241c0be8193026a227475c805f0b6a5da2a0dc65b0c014d1614e82af268a3b9a9dbc9a9013646160468ed099e71d1c14a4a2387260dea4d4c08f01351d3e42285a2813733cc780809b19e65fdcc2741378b5e506a04dc137309a129c6798ec1307633cc04d8137092261347a193dd2c6a14242538457266e1e6c175935300f65e3ca60801900925a8c99e83330772) (ReplayFast.packedGroup 6 0x246448d89972466117433a989f1d22579c73f82b70ece21a428b97c6b13f16a431997d527ca1354015867530f6017c48d92330bca21a4c4ec2b70ecd626e3b98476b12721c49af573b8caa5ceac46d4cf2f4f4ac474654cf8a9605b4088865b24de533c21997a6a02f060480b587b82ba3a1ac3bc4c50c09418e2779062a7cb4f94c418e9327cb5f54c3b93e505565f549ae8e8330ef00e413c86a5283d61d643885e8afab011cc0a97d4b0c7220c3f853e5a7ca3a1ac0ac0831e855f560238e94af435d443f8566789fa16d40c59666aec745541908327080a494497041ab83562862b3bc99f0d82010423d5525811a5492b00c2b305a60c82ac7c37b1dca0c94aa2c4090f2d5496041901ca8775f547884ee585b63b929dbc337276d4e760a5805ea73720a44128728a2ab0cc419a82369dcb0b7c1bd4e45829605447514defacee01da684c2d51bdd310e0a9814b1d552dee74797af1cf9288e0a881531e25241619c83e88d0f47e419045b3abc616ca33ccc130ea630322d9c23d0b630cc451144f3875206be16b933c808f047401584d5008e342476c8f410cfe11744c9899d133e247c03f8e8d1dca0abc777939505aa5044a068f451e5e12fcc0a941483470b5c9ce4047823a00ac26a8055089224146848ed91b46367c72281af1e7e4e6c777827930ea45540d193131e5e13cca1d8ea90296017c48e89171232260c4cf890d132e16cc2d8845d0d0e19e448a8951143a3c44023987b12ba482c19c8b7a808f19d42798eef04f21b941798f470ede20fc39286c108f611dc023861104d2310aa1dcd09120a45540d193131e5e047476c8e4527363bbcc3a81af1e7e00ac26a805508923c440a8805f122e60d4ba48ec1267e3cf20d1d1551a12047476c8e4527363bbc0d7802b09aa068cc3e8ea90296017c48b8919242e265cbd0958f0a5616f49ca82b3281a07ec149987b0972048c7a386590bfd068e8aa8d09023a3b64722939b1dde09e40d78da11b4a241401c82b3281a07ec149941f046e130c3a3840d277e03c4aa78345034655129cdc02b09aa48c44ce891f1dcb017c0a88f10835f2414283915500f645546848905023a3b647228ee51dde06bc0d482b3281a07ec1498747277d455616a890496f70064007802b09aa08f433a8f1108ba05445bd4ee580561354918899d123e017c09a813913ca3b02722cd09307537be15983209b1f16543004d09811a2414684811d1dae363c27593950a120474767923113264cc44cf804108f61b0491d4d8f823a34ce3d08ee2942b09e415982d5281a4e6c50a4d09a82224124aec86f083e0faa482c95d120933e60468ee49407020c74c495d823a4ac2482c11d0bdf3a3410ac07f1db1047610a943b29820474bef82152876530408e8a030a6220fc32f91550872241c48488572f1e52bca5596052f7e01ec00c84bf053514c67a384931e750ee60c98132823b085408e933100324cbc0c9828985c24cf44f48863077104766c7890508ae0854a1d94c1094a0474501806b037a0bcc3a484450a623d9467c84391a660fc42f78c930512354c12582cf12ba261c214837f07163424b7d8d548bdf0fc41238387059e17bc2144905823a280ca1d890504f250bc7b24905842a50ec501811d1eca36d421c832504ea09f448280750092006400b807b097e12f4a92829b1c8a0ecca6897f123f237bcbd78e4e9c8b00ac26a8ef71e363b2c918814516f52416b129314823b04741dac79d0f423d0208ec21527e250eca92821529825e3c4f0811d08720c9413e82750e92241425f8e450cbe392421c832504fa09d4bc78949262a01d400c8049076a0a6a724c333066a0a6a722c4bd09661cbc01584d50cba613c43495510d165802482d78f00f6197c397802b12924c543f49605120a21a4aa8868b1b1936e60ae814521ad0ed6a5591f9076a4dc208ec72f1406085401584d508923be46dc868b24621e844c985d31c92475408e91cd1c8a4382b12c65f129158063d08eeeaa4b50ec501829d05625edc191540b82be502aa1dc2d504293676460988d0f624762501ca03065b1edc1964b858f6e61ea501c2150f3e280c7a28da11b4a535a501c79f14060854a0884931e7236746cd94d685bb5e3c16e8655033e610caee804b0a0e2e12501c21527e2280a9fcc24921bf0e3cb124e458cb64fe26c7d3f104292e16af694a308665802501c02b09aa363c5018b85246226743db9862970b08543cf8b851ded280e1588a030f563c426c7c8c1042a00ac3cf8a031c8a14246c7872d21be1a2caa8886f0f6e3c4286fce45170a0852722c79f1406085401584d51dee48c44ce891f00be1edc8e58e451c8e196c9fe93f9214204fc86f4a03842a0abc5018ef6a5df0b54bc751c18d1655426c7c2e12f1e58d4b488d8f0f2d4556998801905c21e6cc3b94d69b1f535c3f488ba970b363c6c694d694070a74998801927bd1cc626a942b25de14ba36bc19730d114c6345867f22a90856c499395042914b636895890a024baca9287290ad61aa4422937f3141085650186d71e8e280c10a832d8f623d0210aca030dae3d1cc4d989314064704bb186d70e9200ac26a989f123a246448d8a01129e265c919832d2b4614c4130827d042a086c0fa81f727be0c6c788989d10de0cf43ad8ea9095e1cc42964531aec6624c501989b313e))) (q (ReplayFast.packedGroup 6 0x3d0aaf9c0051896502479055cf8946617aae6c03d09ba11b2625cc4b13ae312c002927710d556162e181a92b99312e6258005011a124c0239415a9263b82625cc4b13ae312c00294091cd5312e0468c4a9c8b1e843d38f5a9897001476a8c4b0f423b82625c03d1b0e362c26f95ce93cb1aac251872a800b312c002845713ca07de6d281f693cb39144eb94151c8a00144f2886aa9130ab473449e5892609f472f84c91ce219046f498071ce639840bd89e4a82b391473151c58cb2223427197a32be61d92722c08d000a3704be18493008e3b8413e97b0800b0014625ceef1d9e023473249a589461c9a362c88d0ecd19de510876e800f0604ac285b53159001636280070cee00146258e9d1cc63b6c0ac84730ee205ec769833d134a37063d38ede9b131cf4a754c4b8cee02347388e5f029e11cc3b8817b1cd20cf44eb89a589461a8c4d2851517d1310e008952e800b1b140038677000a151c43989d78f4e39d24d2d6fb069e0d241ca87250fb60d8c37140058b961b140038677099e02342a388731dbe125c002491587525e6a002cd851b123a7472280051da519de33b886b8f4239da33bc7a10ba7023477040078d8a39bc435867710d63d0c7378f3d09b23aa401487711e22174c155833d0a56001c439c4df09461a0e35184688cef3d0c43985471e863aa43b88f1105560cf44d284a3000f3d0436198b1056e1cf400986b9197251dc1a74005867a0aac014805509ea112cb7189171232267c49494152a1a001c0028045238a02f433b86830a3614dc4db927b122a4d642b149a588e61dc466086a30d5a5b647a0834f0d86342a439c4df0922151c6e0846a90d73b647378ea900aa112c26d82af273a245caa5887310d61e742518f4090e73aa47378ed909b60abc9ce891d1306245c397814b00aa3cf4aaf85af1e7e3b040d48f1102f621d419e937907520fa2435c05509b6112c7548ed9055e4e7448b954b0b4e2474500872f09ba151c66086750eb61e7c43495491e8d1b167908ed5011a39aa333c9a513ae18520fbd3211e4207dc3628f431cde3b6479e815309aa368427a84730ee23c4415596e3122e24644cb86671e820b54bcd98b1056e00640ff82010dc6173c3bfc3a91cde3b6479e81531d8205dc2568c4b17961dfc5e846c59e4207dc76c8f431cde3c4426a815105565b8c48e898309c65e6c15b873d07521dac434888d07ce107c7a345d39e7a39bc76c8c431d523c440bd833d2dc6246448d8929246602f4a448093012e3cfc76085c3035204b22e7c323064201d420397828a3b06a4bc5427d89c60b54bcd82b70e7a0c8c20183210ed609f4c5541f79dde3c84c608ed9264207da197c8751e2107de345803109a61cbc27a844b1cde015415781f71e7a054c2e9805f2b46247448b8a010b9e552a0fbcd9f1b4602ac2e58f11055e0154345803109a61cbc225815100be247448b8919123e2804aa589970eb6568c43588730a3a14e44db89150d8a07dc19758c19e423b6477793211d5263043458e6f1e7a0abc39858c188e61a2c269872f1cde0abc023939d09225a8c48e89190f3e28044cb8f470eb6568c41f865910d214ac484859b0b4a10d40778116b17f0e3c13358bd902a0d3a9cec0272739530e2da94c329915a76283969caf370adcbcd58bb828a5b8e01496e2b1730cf468749db928e276ac5bc4bf096653dac5acac5041a2b42c59c33d043148563fa92baa38b055c19e921500bd470e2498499238946e68e191d7092a46e28e1c4930932470aad8c5072b61370600998b09b7f37046df837ab1630b54a6f58af88aa12d4261876b2daa1da2c56c93f13aa1862c55c88d087d62a64cb8460b14f13242688fe2a14f3f4409d8fa8a11704fc8644a31946206d40bb836501d65412837d08b02b2429a834d069028a057483758a3af125c5c3b358a18a965742bcbc6412f2d627632191c6a52b1f8494a5883907e4b82c3cc13302f1391672298791d395f0e76982ab1d9d4dee271937aa31f5f0c75d813f1d454336866814502ba439a866d0cd028e463a882d105219a054485d55c3ab8604c2c3ec53d0a515f4621c8322af7709dc138837aaf4f027c0dd56d7a9762664919892b0a665eec04b97ed02fa5b5c05b49a9af4e26a4c4157a793523a4a9aec08300fe41da93bc2c12f4d2deeb20825906f526a6bea927709aa00ac9ae8b7b1d5226a4be8987c935319d44d4845c96f7135401580831cfa2dec33a845d133a247c02f81571d0d2dee0418b7b2fa3138ca98535dafaa49dc14e97d101065e9cc32935cb0f339140ab8ed2b0cb0aac78857d1853a5e9c74182ab1d0d5e9e13c86a52fa25aca853c157231d422e845815d214d5836b06947aa4ef49dcc4197a6a99f01fc76f53e5a40a1c9293bd7a7042a533cbea97a727ca135401598a31e7a49dc33a9878a4ef627479e9865022214ac26a802b314249dc788815d00be245c4cf8ccf0ab6586c7a3989f1e7e19542cf883b112a216c42b953109661892c50c11109425cec9ea8f3f31423d1ac32c4d50056619422d58a590122252b9dc4a12e755ee6bdc8f490c723d42a67d7a7299e08560418214a99f533cbea58a381065e9ebd38e92b0f71cf4a3d55978b6e05b4acb57a7af4e61ec74658a19e22627e26a802b311b0574be49892b0f74f94bea988d09aa00ac747987b00be) (q (ReplayFast.packedGroup 6 0x598a4d5d6a5001e55ca426c065002651ea3a6c5bf0b82131428288ad2c321da43c888892b591996332874d109a26aabe3c4d92f8d631612b86710dbd56e60fd95b8b18702b4b6558c18e12564ac02c1e925c2110420283209adb236cc024bef870602c41a149f39042198c4f94be597ca0a94150913a97cb455c155913097835dec3cb498d931a2f045f78be5077a2f9a5f7c3cf07862fba69bd8c1318634dc4698d6cb18723444748d3eb183239447188cb1a7503b607580ed00ed62ce7e78f7d02863e42c56c5770b1a1222852c079082201da83dd0a520f63ea2852d8ad1fe2052c85258ad829e054c7c343ad90a60eb2c55c4e3111a5862b03c0352c0d4f9e0b493e6b153185c71258a7881262862018866a63300f413c93189af7020c6bd589786664ec2c40c04d0a06122aa88c16d02225442969c03302d64b4ac32c4e124ad4ca6c32808f1b6336c49948d90b0cb36c46c38d76a5a70cc419b92d2b0a30b0413c86a504715f0e25097c2b0770cc419b803330a15f0e3688728af57139c92b57a38e6e138cb0a578389be5e0a9a0c4a326815e0e351849f08d95d0616a8292ad47137c3518764acaf0cd41999656ab9b1d8435e556d85720dac1b4833506660a4c14c874305e1361e39e956c8c2f185c6c3556d866a0ccca9fc2bd0531361ea9f8d7b010e361aa9fcd912642361c0468d76aa4f1fb43ef833506620afc01a956b22aa1ad411f54a18a9e5a528aac2bf006a4552a44c4932fa9505601698b2835f0cd419981aea7cb128ca93515584f245529ccc7490fda1f7c1988203067a0ab434586bd196d4e5e2508052a6530cd419982b72cad4c6619a83312ad91a0e26f849f0d05475617085090e6e1e52625c169189537062e19396989716f4bcc4bcb81a60e5c06c4a3189b213548cc49d789c6541c447876693031a84a7947d584f20b0435296b304721cac44796fc8eff620478945cf85aa4c4a2b1c0110265119624f84648aab19bc36e4479a39a18dc8ea44658d56573213ec27d000a50441dbc08d1cd909f600294111e5d0816b01833e83ef15ac0534113a4a252ba002d321013a3b646e0809d000a044c77080e3013a3b4c0898ee11cc63b64267800508e63b54bd5802b03ee5f0c13e8edb02ba017c48e89191306265cb60845d0a5619d416a82b72f3662c4a5287670752007400c801300fa21a442e83e92c3a4e620fbc09d282a044e04e87a11db1038e26f95b4818349ec2b1409da6420014060809d0922038c24b8113011a39d2089c08d263239c4a9f921f1cee1aac73294890e5e132c7348d771af2055443a811281c7124473780e31e8254fc9f240e38076038c7a184df2e81038e07182af03ee3bba071c72f26323cf40a984d9243e19d43558eef0052017c48e8a01065e1d6a04ec0c1013a275c04680e283ef0a7435582792651038e3d0946f1ced0276060800508e61dc4737809d1e82038c79e81530f3a3d0ca4984df1dde5284b6c98651cde00a479e84d90d86017c48b899f2a1a156c7378f3d09b200a402f89171b42369427a82b72f3662c466c8bcb0efe007423283b681c73d046d08da50aaa504c3ce8f430d361ab49c895d10f4a3d1a04ece6f018200140718f3d02a607dc777809d28de3d0a04ec02909b201546cf8da3015613d4225872f055e017c48e89171402260c4cf954b2e92169c2d585ad0b5e3cfc7608507014206a40998f11075221d416a875b07d201f4344867b040a01043ea890b013a11e20fbc6ab243d038ec1d80c18182038cb518c4a81c703044eb9782818311cc0719273011a11cc0719273018207dc79082790056173c788949305623d0a2e7c00500723cf40a984d900be247450082d529265034a0f8f111e861cb44c040e3af06023406097832f465e0c3d08e771aee35e400282d531620adc00c8013064601e403a85cf080e141c518409d81c60272bd1c08d292621aabc1ce6f03ee5e8c79040c1af0603044ebc08d13ad5e0e060808d01825e0cbd8c7ab1cf55e0e0028d7701825e0c6bc91c531425a2e350968aaf071e840468e76aba7124c02340c1800a11cc73781f71e425ec4bc184d50056011c2488f110a961cbc13c80551b4a112c239877102a20ac402f891d122e2804aa5879f0b4e3d1c32c883f30be4f342d28675009607e43ad88690bfa030430043b78d5a51441db95d2a6db141c9b6521f8076153c251846e93ff217444a49818cea487a089c03b05aa56d42a784a3096612e4237807900f619d400c804b00921d6c14d89ff075210344c083e707d247e41bd84170672044ac3ec6b109be5282c1dc005300f128c98c57eb89aa629a9b6c5b70c9e4ccc2db84e30a965d44ab3888f26d9526e2da949b2f3900169908004ad47124c24b8f26abe7151c251969483ef07dc7774c4b88e65a8c790445bb12a116a002cc4b000a39ba053c0a730f928561cb97ea800b312c0028a152be55ec6b5197a3808e5e0ea498f42abe73d04a4993e58f3a3d0a9cec5071e7d2856625800508e61dc413c95f31b4a3b64754978327ca3d0c50a8675312e011c24884d5005620fc32c93cd06ea0d8c7888117056216949ce852b2f1762a448c53e584f20b0435296b309c608e43b4881525960d3439c831f07324f92bc1cea90ee23cf4bc1849124ee3d0cbc5867530761cc2bc5c27930be625abc1c04724ee) (ReplayFast.packedGroup 6 0x498c26088650b8a308412887f104620974a964c2189821314128825924d92e565ca99551842184c61659558c1e18346124b95972e2e543058b9eb2a321749388898b29f012c16c8074a0832174b154f719f8202247b84f6db29e3db40479040b29f3eec8ae8083205d49ae8ac91650f4245728acc7bb0f4646827edc04b00e93f0e26b84db1fad3dae1cb834d0fae100c0f18f6b05660a3411294450b6207747ed825d1f8540eea5588fe9fb749ac7e6c04b2c8d3dae0f18403072e0d343ec94450fae16c4b15881903ba653c7b5801729c6093c7e1c0752c8d3e167ed82a705523f2a7b5c1dd03c60e5c1a6881908061f5c2d887d92c56653ca22880f0fba4b2c0f48a15019a0cc409684bd096e13142d385c32a861db49368fc304b642dc172825932a2166c24784911f0a40ec77d8f1905523f3c7e68fcb1ed63df47e984d72976015caa58992a07740ec8ac82a71f823dec7dd995390ea056c2998c1ca0770a94158903a9f0b313478a8f4932a605740ad8f84b2a72f1c5e785d7178965462c1848b0ae5653e13882d129c649b4262812ca77b0e5c08b40f1880607ec0ee81b901e2012c0118039022d3f0e20183930662209ca5585b103fe3f0c9de5759aa9e5e22128c0cb2eb10936128824cb29b04447cf55a592ea0eb23a3d4790e8e56923a5c94328a612c22efc5a90c66134429994bb13262664ba492330e96177aacac4d72b29652e3a084c68e9f15b4509986903421d3aacbc54b2b2d65269689616b28f135422e59458e7a0aec9d881fb0ed21dac357869d2c1a21749b587f10b8a131aca1c4d12dad5bc627282c32de2546e009944c8e9f546ca9a95ed0e9d462e94d8792a3073c3c78891832316011c73459419f3e021c7b5518b892e12648bf5183a306462cae98fd0b27f0b5cba6593d844a2202126c24d004564ee3fb86fb106164e615c93b309720192c9bc85f116d64d6015815d2a15257e12782f08597257c165522b8a1248aab6bc1432dad64ce0448e86836f013c0db55f9897257e2c31c5f9112d55fe3fd95932afe287a10dc73d052d084e109950911121a843b342138ed21dac350869530c5000e10d8003042564c6432947a9de33bc47a582631e0564be34586812349521ea4392308aaf155cb4052678fb2499ab90c7eb0fca17229a5c3912e414706269923123822664257934aa38300c48e0592d8fb21f9435e592b8ff24aea654c6f3195164a637d9909b21220c2c93c7090dde1bec65359258e2e4b8ac91d91932431dc4902591f8efa1c24c8498c0b23b214cc8dc77d323322843e59917941628fac8ac705041a3bcac44c36f06c209faaa0c44f2b525502b9dc56d09fe044432a97510942561cb9d94490b46154436788450fe254d42e09888b227096c36f57db8b52552cbed5911a54a169236bc6550b861b5a4edd46713b65daac87c0372416138428295a4b21b1524ab358e78e7a5e42ad2c44f2b4a51e2905c4b931cd0bbe177920ab21727d450445118a225cacc84d69b0f955a66b4c9300b20f091c17c826c91030e54b8b487d90fa1f3c440572787325c9ac82c6fb0edd1afe410838704921afac81c331072a0deac80c40703c206e2a56c413295963fe38894a8a5bb0fe4941442b844a5bea213c8eb259d0d462158351084d33f61ee83cb19f93ee625e84bf10cd338e3fd92dd2b25313e21192c52b2531366268ce3189e184c6754c4d9f7231343058c549f7318343078ce499ff0ef41eb83cf19fd3ec678c8fb119563ee2c6fc4e731bd422615e884c8297054c0a59088b08f1344c2354dd8cbe5372bc5c4d52f15543e271950e813b06f404e58af889e62ba6cec7b71b390c76159831cb06b112cc1a57ed89a25fb2bafc7bb2ebd612601c9848afdf023cbf75185811e46120f6c54b03d94fae3dd93eaab171eecac5580983b26022895c641225563f630b8da0826f134409b451f8b52147ac79c65131e556060509580aa4f4934a934bef900e2fba1d6c3fb0759029e2dc80a683ef17140fb4a31899e28c2c3fc1fb30fd50fe026943eb1f70b04b59512f871e44ba297c4d10a5d37fe30b8dfe9c834ca4720490f80b2243ab61c4cb2d8563e642f84c6b1ef1254bea58f58afe18baa13c03b0222153ca1358f38b6e58c2c78c1110066509aaddc16b2b7551ae3068f14a87b1b042ad88ad28d61414a1e58ef8a124f74b1a94a2a9bb10dca6e554b8896552ab3ac5052ce9609e21c9826b1db245c48c899f132e181c373845c93031a544c058eb88ba27342f258e9907e128c39458e78e8251e2c72c16b28d9638e25088408d0f4cc402482e12fa61a1aa2dc16b28b553a6998804d29d1634e28498d2abef4cc49ee95f6b1c3058492f58df857a1cf403284c70026519414c58ddac1a1db2bc1c991001e5e0ac6dc5330bd163662108f1cb1af12fc3b258d5aa3a0584b6358d3a6a61d0c17580190036131c03d9465267963460fd960cb19f21b443a8f1cadaf00bcb6b523782b248dca1558cd82ba5b8a89fc89d0c2932ae655913e9aeb23946ba4d3d9196234c4628d3c9aeb237c6ba58cb86320e6cbec49a7934e289abc5c02b2f16017a3c3c5bd02ce17fa2aac78704b61552a87c88d2a1d0f8e44683e2874f49bc0b695112e320e9ac64c2e1285d631e334948caec3170c2289760ad4b5e1c3b256638e7a1d1435b55ad832e))))) (q (q (q (ReplayFast.packedGroup 6 0x45c2ca8439142a1c2463e8c9d1882328403788e30bb2417a643c709176107f6414824d0dca0cc42d89251080e10b46438f8f018607f412884510dbd321e241805326561b8263bcc79043a09340788397062e10146518ca910320d3498480c328da33b412c85b10e121bbc5d98c771caa321a676c7090dde2aecbac4c79843a34a46518ca910324c2463c4ca3880a20a412d85b098f30934a368d29080a0c5c10e86e501e20e5c1988819069a030c7c48b791f3209642d88595194633b43798c789947328c3798c371caa34aa651cbb51912328c1e4805d039a65327cccf990de62af4aa74f9996d6553a7c4c8291dca48fa694c24d01e236f469496bc9eef38140d84f6b880e10b4b9a8f8c9ae730445da86f9186d34a610e8481049a1b941cb8331044208c41608b65186259f465488291a52377c12884830dbe1b84029873f0a12563a694c48101e234a49658d73079a3c643d98f109b7b0e5c0f18dbc9cab01741e48dc89ca71f5c727c11106991206240821d863603c418c824d043a0a4a726c1bf2161392e2808797098a539c9bf4d578dce1bf437d8d56824f19d437d81269c3f3eac6cecfe9010e3dd2240c4810cea09341cb81170196507a4b6cd9d12da3ddc0a48f8292db05044b64d9d82ae41a2240c0f1049a120425c987e989b31345d28bb707962e82626c6291f3231341f083c9191535c65d48703182112060f181dd085a19d412680f1072e32a441485b104b607e412e8321045e120425d84bd1bbe008c0978d55869a1f740544481849a19d4654842d105216c412d8321058208bc0ee994f2cfa12440668c5303c651b421c81e90dca0e5c0888d55069a4b2c50a87dd0fb21f6c45c86db28661204054965f1b3a35c45ca8e1f235647b48f199532155387e3d287bd23a536763728f1d1b3a3c626b8cd711c3e5f5471bc15d02ae424270fcdfb1fe619fc7eb4dfb82b63e243d58f809ae342a47c58ff52002654c7ee4d558db21292126c39706961f5c1268dfb0b61354e6a986f10e0e35c26a9cd550dde354a6fdc3970dca0a14204839706961f6cb7d97890dca32a436f86dd0a02068a126c3972dd6030c06596fb2f1203c46fd824d1bbe32a2376cc370dda2ed2703cbf517f223345fe4e05ab8604aa701cc3317ee0f2c5e44ddf84ae377a6fdc021098637ec18c829a9bf732a412d825f89860756010829a824f2af437f8b6481e30e5c20180f12dd65e241a596fb0196031c3eb87d90b6258ac0ff8de703aa1b946fd82d11c0612ec00d84b50982130c93182952e6e077418d812704be06e4b3a96da9c0707fc06180cb04a2093412e8ca9b24e480c6548d709bf75bac1cb81110875075620180f12dd60e5c1a587d70b621f640ff8de72c56031c06180cb03aa10ec0ee935724c613047e682509bcf0e5c19884512a6a09426f1c5dd0bb62d022abce93010639d20eac403072e03c41a587d70b6207fc16894df2dd65c64b7d9789019a044497081d50aad377e12e8250824f07fc025812694470ad4034455782221f745118557243e39d476f808d1e81288e51184911bbe374ebef8f269447044451186590c6216546e98ddf84ea617a6e9cef31dbe3c5c7a58f271eb6055415688752381288e2b9859b094a09d439286d32075075620180f12dd60444970839706961f5c2d887d903fe0b44a6f82f3048658ac06397192df65e2406683312676170c32992630c02374c13a8725243e4ea491e825d092209442618295056a07545118e7910d639ba511d7d514463b526e9c6532dd65c64b7d839706965e2406688ff0c46166c08884a50aae33ca684c0871fcd33ce73a8ca7a99e3a4a64ac8752305252ec5f87f51295324e8e48ff1237e52248d24c219842324c379870b1aa5324e6108c930de2329a610c6e70dfe1bf464a494ba57220ba0eaca6b14f22a1454187ff257503c61cb84031ed610ec0fd82b301e24a541688cf281e30e5c2018f6b087607ec9de83471ba63084066833103aa08ac0788d09037103c62018f6b25c203c4329894a8e8b392c6ea8e551c3a387a078c39708063dac21d93bd068e374c61083310b624dac16880f1281a1d14bd0494b819a100c7b583970876374c6109465104e20941bb833103f64ef41a381d52c564b844a598b10e7a23fc0dc875f26665d8425d805304a1252e06684031ed60e5c21d8dd3184251946ef894b25c1377e9fd95f92666503416a81b8929720949de8827068e226447f41d588760acc9ca92e127da0c64138827924225eeca369271281a5e144128827097e1cb425c8c5303aa23fcafc889883ab05f4970841701fa18c447d85950cb2194c2438de50372375c0ea8de71c0507566eb8a3100aa37940ea894b1bbe394c72697491c6d377e6f2827d230638747274dd79b8609f46ed4dd3872e36f60638116984336f41cb84031ed610ec0fd82b305a24ef46798c212c5536f61cb84031ed610ec97085b1252a1f5cb15834d26124cfc93182b3096e13142e1926d2c0e0b546f28e0511f65f146e98ddf1b8637446e48dbd1bae061443a8b9c9bbf377c701807f1bc5377e6ef807f1bcf381c70e8dfa9bbf379c6ef8e1d856221d45e74e05ac0e3794413882b172a374a6f2cde51b8637440aa8dc89bcb379470e81511c0537960a9815d1bf5374e7028dd300fe37927b5c1111ed530861bb83470662) (q (ReplayFast.packedGroup 6 0x3c41cb83310186494c7b58de50a3a16c2649c13501e20e5c40a971725960b040618c932aae04c42e38898992704d41cb971728da088462e82c104624b2c40a831b03fa03341988f9b1f1a578c2ff95f90982216c9c888930ce6317e6ef925098bb16540744c5b848e437a624c247317e0e3c3fc96229827001476b4bf39f5a00147d04bf19cba2f1673780871cc519e6a9299408a3b5cd409881dd19da31da288d1811f960564843422f897261da074c1fd01e2033419885110fae1fcc40a880f103208bcb7580ab0196031c237851d2aae491407492450c0207a4624867906361d9c63e8e0310ee116428a91411faa467c155969e90ef2f145f983cb183919e62e5872b0cf214547a04679975230445f88c130cf244bc46b884f2e0e21da624cc4906361cac78895c7220531263b38f190cf2301e28a8f1081d318040f485cb1f361cac31783190636101c204842f0ece15fc07489b78a2a0f8685a8f1081d3301c1f089b71a8a03a46a388c3220a40021f0cd5b18be34741f0811b1c9926de4db8cf51a92352c68a88c307c21df43cc49b7ac1e26dc966927b143e302462d8c5d118620ba604c613020d301e6248cd319b64df466a451d845e5bac088851c8c5f47e4395451d8c5e08bcb7580c70186032c2888819101e20543ec87d703fa03c40668331180e10bc47f923d18123954b9a8e050a3a57dcb024c098a22206440780cd06620e5c07881fd0fae205411796eb0196031c3178c07085e48f4928846f1926374c6f382571de6302415b98a29927302c7b98517239130266048dd33102324c886919d010e4112649cca72fbe39d402892530966122a604cf73181a64bc8f24c07a5c2301c18d872b056a4b842048f6b1a563d7a603c40508120fb423782f30ece01847b58e1d1a563c7463e8d291c0518be2888819101e1f6c3eb80f1066207a4603872b0e460c6418d91f904ea101c204842f0afe1984317850509fe1b8a317c62f098a0a5a603c22f2dd6031c0659443045e07f40f4851110320334b7580cb08de301c7ec910d011a4672603c22f03fa3bcc0f4851110320334b7580cb08de031c061880f102a1fcc3eb80f1180e10142d8825505b209646f38e0504a2374c7cd8a76980f07a406680f103fa030c0638c071ed63e342d881311c0a12f49e04c078afe07a464992e1118223d464e8c09182a30446068c0717e2304c411851b109620bc33e832b30253276bef8e752896329a649c2f307da10242178f5f1eee324c6948c31119630d2649cc1511863042117c511072e0d1c86585110fae20544078819068e0cc41cb80f1193a51b485390e5019a18b43ec87dd03fa045c21681dd08725eec11794e301520b049bc88bb19263f346f191a51fb205648494fcda0de3fea6f1c11d1fe23f44ca98f86992734ac7578f1d22023f32117c331072e03340fe85110fae20544078819068e4394853811703ba10b42d8994f2f763274316912305a207e4a368321045e0b04a1980232172324c53b8de31675448e1cb80f10a221f5c1a38117085a16c412c90a8a20347c4ca991e6a1cb0e5c64e8a15219707a408b4511872e0d340888510a17309c4a1983211ba608c423750a784f21cac394823120bd1446288839701e20d2c853865925c242c620290a985665af2853c0cd261214441cb80f1069657e4c3f505f99460c827cdd05f214e3e6a82fd05f2196054485c505f828a04e4881503b904a209c47f4fdd8d4a1caa7e6ce1d236208c43954f999f9a0f2c5fc8bd31f322e927e6cba117762f347ccc2471295387644b8e1d1eee3e267c490191e313e26438886f234d3dde61c88cb1879387644b8f1d235246d470e8fdc9a5734ac46e88c5185934ae61c88e3185514462888d2a9ee7301c60985d7181539563789103219604f48c646f18de242e40a491229a570e5c69592e12c020d2a695d2e1080a03c41cb834b06365af2694c45918362f5c60f8bf30a2a232cc8e4511872e0d2c0fe8331085e144413c8d292f751446217839703fa14449cd8d2986ee36b2288c42f11820e5c1a680c301964c241a581fd05e603c4198925103f250cc6948d2b05b2012c12884bb089e13049b58a7714de29ac03e81311ba606d4c41865311522a0c53e8a870efa1442695c0f1072e0d34061930918ee34a41a580cb06624944a1981fd019a51b46958231062e18b4c2f8dd317aa2e44653806f1ee534aea1981f9064208ec65182592eb2113c53b98551ba534a61cb834b06624944217834d01864c24078824c8de3055409d90e4849b51b469441fd81e203341cb83310dca09340fe8825101e4a942cc8597069a4c24217843924a223e430080c32f7651b43788d299f1a04c47028ced897a4402378c6f1175229dc3798ddf181d1bc638586f114d6377c5d94ca1afbe5a848cd4c7d98262fc41e58bc298f331e438486ef176531e65da86f3186d31de2038f76988318a45ca8f148deb310437a870d176531065d486f7181d120641384090b6108760ee93bc83fb31dc63c821d090209341cb8321044208c4117967d195207f412e8c7d04a2321c6208c9d83c6045a643c1dd022d3106240821d18f2093463b832104620e5c6548221045e59f40fe825d18fa0944620834c98fb1c2455c4c4198ee093410e8321044208bc24082312cfa32a40fe994f18f2321c0668397068e) (ReplayFast.packedGroup 6 0x12e4259879701e21d1411180c3194e317c074858318ba08745ca84b70c4e12d41cb8c872eb216640fe83310642274c92885b1085a33d411086712e321c9463b4cf5872e094408b46718ce21ae425086e299b7123c39284a4994f01cc64384b31409321e03984b901e261fc6434c9d880e06d2643c39706961f5c64387d92dd60444b8c80e90b32160c11180c318ba01cc25c84b709661d140788c9d06de097402592e10f2a317c47f8627117d32761cb834b0fae321cb8c80e90b32160c62e8073096e12cc3a2821d03fa0cc424092510c4a34acb9b8b9500f64e5c8f54c87880a09642d840c3872e030c6aa4c779a5647aa62fc1dd18ed30de1e58bc69297230c616487f85a207fcb73829a80e70e5c039834b0fae0cc44a59251085e1f6443f80cd2f1250a4b8c96fb01d216542c188ff186e317c45f84a500a21404c144c5f90fe0e5c039834b0fae1f6c4a5842f0662494461b97192df603a42ca88ff115a160c62f80cd2f1250a46438de70949321e00c84a509fe123a62fc2571bce1b6a61bc94b00e60e5c1a587d706624944217978910fe03c48fc98231946095c6ef84c30535252e43f80732e325bec3a2821d01d25cdc2ca858302224b842048d2b172a18a47ac47d1972a18a47fc89a9235501ce039887f0fa2080c3a2821d03fa0bcc07880cd186e252c0fd825080e703c40398c37863242a2039c87f019601cca0f49d3abc63942039c87f022203a42c185950186032c3a2821d01e20e5cace89c104b25d8c24089d300e631da4e9d843172a36aa4e0c0f12151252e5358a7912961fe465190df04922a024a5ca6f14d6312453c47d190fe1d1410e80e903fa03c406685950b0604442cc8c291846306c5fc894b090230ec30589c10fa2200c618822b176a42c497085b1118220a4b818c37147a1de412489f50d8d270607890b1043a03c43a280e90b322fe44a584811876214c2ca8c290b06308c305832b019a306c28d882315060444061839725c216c446088292e0630dc51d8a3d13a6270c331973318622e6cace9759045631dc039832092970874078874501d216645fc8a83019a306c2c18c230b2a30a408880c301560dbc0fc92e104a223040258c7717360394b99860d138e2904b818c3b11de30e43ff85d7138121fe3a2821d01d207f417980f1019a0e5c19896eb069a4b2c65382030fae1fcc40788190b2a045c21681dd0872160caf697bb0486653c62f894b190e30e45cd8c23179a30c46148bf90eb2213cb9983cb0bae5c9443f4c87a1be2e945db8ba1175e0f2c46c8f1c9297305c60d8bab183a23644a54c5f84060bcc18b82c118be306c5eb8c5b1755317e62f8bdf18722e6c6188c2900de1d4c2eb905c98bf317c62d8be111ae252a62fcbb1176e2ebc3a988d70bae47a23a2c22303c6031c0ba81732dd61ace27292408447088c07883971b7a336c25b9555190e04ba111c21d01d207f407880cd072e0cc411180c3018e5cd4aab81312e6e07742038c77097a130425b84c50b8a171c2c185950b32317c359874524a247e40258ddf2eb2608a3a2c7d7104e0d2c47f844d11311ace19884a528522064bc4959d0d661ac444c874498bf0cc483c804d18be123a111c3970446045a28ec511299e3422288d023299e3ea2111c397069a206440787d90fae4b2cb75821d01d2124407880cd066207a421681dd03c610e4bb497bb26f204bc45d8c9d0b06550c14e8b951a56478c7fc90ab2f5e46aa10ec0e903fa03c41cb8331026a14441118cf51a2a1474b75834d043a329c83d87d7103210b4bdd8c9c8a3b33d409a80f101865cd4aab813103ba12dc28e4d158a2204d434c4cf58a2204d434c822303fa3e6c0f4811119db04d450a896c994f165450a4c9dae6a04aca7196ea8d3351b42d9c06101965baa111cc9d026a03a407883970b662064bc4871b0d4a0d34355822306e61f844138c5d0d32226447f973725c25cd4a368ca719da04748664ced9c3605747144ca786ee0dcc6e88dbf0292372234cc397193a16ccbc48819069a088c62e87e106ee030c35586a5026a03a424880f1019a555c922860127f657e4449969108720934aa784a100a6375c88280471c3605446fe424d896a13042ff4223872e32742d98819069a5e2434c82230a2204d40668331049a4e4419084050b62096412884b526d617fc3028885300909361cb8c9d0b6620641a697890186144409a80f1072e0cc419084050b6204441264c9d8a2204d407480f1019a0e5c198827911025bac1a5859501961f5c30080611ed647e22d9c0e90b66166439245b3a0be144609a85b303d23274288811114293276a368c9382225baa288c0f103fa03a424883170b6610b40ee84390a22314e088896d92da314c83481592115314e4b698b28a2304d40669769025e5cd49bc84bd096e13149e396eb00f6336c3cb82310582314c2888c93193a056c7888f1d0f563f4a64ecfe31fea1edc7f94c939efa3e0c6fd8f8a8a2326a471b85108b6704d40788397192612dc2d981310186045a2d9c5b3056a3e322d9cc93096a12cc18b831b026a03a40fe80cd072e13947cd8c5d0c022854b8b80cb04620884128859909421c946ef85b300a6101c03d4c93826a324c64e8cdb194e3e3266dd46d19ab494cb754ca7992604d407480cd1b1d327609a80cd22ea14761cb8117026a))) (q (ReplayFast.packedGroup 6 0x2f4c5f083cb17752e463fc87ff18712e2651b882e93a7078cb8a40699b7a01a242cc2f518b501a603484e5248a34723b7c38f19791bd6384972c80d301a40fe83972e2e2054bbe9523113221649b246f18efa060e28b991880d308840fe848100e601a422081e303d203340c18c1717ae307460f88c703130c0478641838882078c0f4839702225bac1a68203006a203c40c8061044a06245f0818317b50626378818318722edc619870303111bc62d98baf1852062617c8c488307175c7a880cb91b2231c61d40699a52032c1cb822f066203a41b993251a1201cc034827f044a0182034c33101d20dcc992839700d234a406580cd045e34243788221080e0fb40fe848100e603c437a8b890306342410e806283070e5c0668d090de259240c1883f13a5060e4608c0d172a160c60a8183183e30b45d68c228307207c5c88c2917ea305c5cb8c2717b6302c5d7876f071e0cac22c8247143a25bc0c1818921652e463078b9317222e6422c8c238bae33d260acc2b173a183c61e4c0d9e2a3d246068c3917f630f46198c670edd303643a8f54975b307c60a845918692e262ca88fd0e5659244e9cf270e0b026c4d346f5872e5674030434797ea30dc61540699a52032c1cb80cd045e0cc40748373264a34243788221080e120403980f10dca49641a3880f2df616642cb85852a4618a46208b950dea1c14ace92ab00d231f4259848719411c165d8870b18191bd633a9816868f02ac06683470cea1c1462b85950b0616cc5ca86f518362e6c61c8c231006351a37ac7f70e062eac5c48bb71a8e2eb21a3c6e5072e033437889d3068e548c6a486f525561c1462b46f58dea35ca6a4c59511fd351e2eb92f093a71b9406683972f121c1460c8c331762315c778859513a51c365cd806f17bd1c16386870529e11c36618870d176134a61cb833101d20dcc99281169a3b4dbcb754d09818e05d2117c0e9080e03c411784c51b7a04ba4d3c9a71a12021404491189a1341540489022994f3c4477d8091194d08be6de822e934f43ec81c808722dd126e4d3849a99eb442c31d919899ab30a45fa8c2d195320bc633ca372e05315e6b88c0c93a7175c2d9cc29184e1c0c5d7422f83fa03c407484072e6a4cb4b75422181d2101c0fe848100e603c41cb8135044207a422088fd045e5cd4095812f069a15fc0088017097a12dc26285bd0fb620642ca879709121b8c391806320f6120e6ab8d52845f088403981e9088223ec09a81fd01e203341cb89d30906130c25c822f00d2003c0098cf4845f0334110807303d2110447d8135090608bc25c839701e207f44e98c5719a9120e1cb80cd01e201cc0fe822103d2110447d89d3090616ccace8c5d0cb232a262ec4e70ec9120e1cb80cd01e201cc0fe822103d2110447d89d3090616ce09a85b3006a0182241c397019a03c4039848103fa08840f4844111f6274c47e865918ae5bac62e87970905317609a84b324a5315e1cb959d00e608840f4844111fa08942ca8c6689070e5c06681350de2120cace829d06720a6c0fa8c5d18ae04ec0a490f90f46449a62bcd0918ae05548564d0989a61a2c914849104fe319a62ecefb18ba1e8c8674c5d98ba1e8c8834c5d827a1e8c68449d3826a3e3411789d3052e4cb416349d3a97e5674271876a844304d4074840703fa03c4066839713a63174b9a82211f1a1804afc932d2e2d32a66548f1902aa052485d4d159a2a17642ed8d629a2b35742ee8d669a1343a4893813b232132a678c91250276439a62bd0f1217e04ec89e46f1ad02567498844838de2120c885813b21a51bc68c090c7027a43fa241c155029242ca110c0f101d2101c09a8c5d2e6a032c03989d3088207f40668397248a494c03084b3096a567403d8c572e2e64f4110825111f2088c0298c670906128465486f098cf59f43958e5498af315c6338ca702924f448088089215d319e0df81cd18c217746334c579a2a06fc0e68c5718ce0f346848efa9a2b43e488a80892041329e77d8f110112407262ec9d32779285662e8f711fc5274e074840703fa01cc0788111026a2854b7589d3006a018c25984b700f604bc63bcc77190e34248028ca701124262684d03f01123c42653d0050282022486b4c879df642140a090c498ef317c63b80891df6056c0a4906698ef401480581432029317e788815b029241b24e9c135142a33b4095812f002e12f4a6d89d298bb31740408efb02ae421262ed00f02ae40fa4e9c9d31e0639c40408e8e93a7274c0ae81591d45274e72f815b1cd1270677d908502ae3f023e8cec31ce2051478947459e061a6674780891e7916c60a48eb908c73b040448e7e84473becc998f10843b12cc25b862a81d30e5c03980e883fb01cc1cb840501d310ec72985b080e703c41cb81fd01d20874111874500e612cc25a84b718ba030c2c18599190e5d646538c5f0c4e2704202831919461c9423184810b622e5472844638e8a270418b8699080a01cc25b80e90b06317425980f10446030c6538c5f0c4e321c2cc84b5043a12440fe839706ee0954b20825119ea118c9658439251a34ac3e849c180e612dc074858318ba12cc07887450446030c6538c5f0c4e12d41cb8c870b3212e44e9836f13825bac1a5971904a204443ec92e111fe48bc45f49d381e201cc25c89d306360a5a4e9c48100e6) (q (ReplayFast.packedGroup 6 0x7a412180f1019a060c6b08d651a46319464f811b071e06241e48ce12b3a358c381972f144a255c28b831104ce080cb759735218506261888efa83070e5c039806906de10ec0f181e9019a1804061843d1182077407881831936357c6308d1f0fea0fe408d83cd109e4c0477d897912f60c145108a3519ba5cbc0c4959d1a29060e061839700e601a41b7843d118210ec0f181dd01e203342ed818318c634841fc811b079a213c98090c912f65cd451a834d0fe606220c1c0c30bb60e5c039806906de10f4460843b03ba03c406687f50306176c0fe4189879a21ea0c1cc3f19060fe408d83cd109e5a6443d40c3872e01cc034836f087a230421d81e303d203c406680c3030606244348221182e306c5d587f52e5a289450583110a2e3bec3e688770ea6567460c4221872e01cc034836f0876078c0f480cd031221a43008183018610f446081bd172208bc2eb82210bae20bc128ca2713be145c326422f848630a45d786f5062228944ab98bf0406324a110cbb503fb145c188916a8313060c061839700e601a41b7843b03c606240748243019a2a145f08c1d18722edc12c82551722094418896eb0406437a0c4c39706de10ec0f181dd03d20b247ed80e9173a2edc615806f05f2145c8194183872e01cc034836f019610ea061c39700e601a41b7843b0186032e4078e4e8187030c1cb807300d20dbc21d81e303ba07a406682f719463f6c06580e982224b2a065c5b30c0219dc28c86fb1761030e1cb807300d20dbc21d88191c9d01a603980f1019a0e5c198848103fa03a41b98407044208bc061806913a6032c3728183101e4a942c288fd11f216646208601050e0624ace82f50e1631320c4c6e5050e06246104183819601cc1a3818285eb2ea463e8bd517860bd477d46e994ee008a28cc70318662f745cc8c190bae01bc28c4677983630e45ef870d176a175c28cc2f920690bde17b86ed18610bde17b8bb10dd22eca17bc6f70e0630ba0c1c0cb045e01a44e980c3044203a41b981fd019a0e5c17b881903065e2217bc221045e01a44e980cb2cfa31e437280e9080e07f4039839705ee0d343ed86df2626591a17bc2f7090201cc2ca88ff10b10bde065807305ee0d1e372925885ef03340fe80e906e6088411780c300d2274c06588150dca1204078833118f206269bb86dd1c961b7a0c1c6e509020cc41158c79253a19a472586dc819708bc03489d3044203a41f681fd090201cc06680cb25960bdc28c8189068e23040c18c170ff230a20c1c7cf0cee1fe461d818317bd19de5eb8c1f03071df418081828a3323e442c418980e6032c17b92cb045e01a44e9822101d2101c1b981fd090203c41988189068e4c9446080cd015620bc50e8a1f25f64b3433b8609172a591c98985730a321bc43ac8bdb17ea30b4429894b8efa58ea3acc637038e14e45c946f19cc65fbc8c290f68cef20bc51389df19aa19dcb23864b00f646147d34677838e2e3c5d68b9e868f01cc065885925950bde0f488fb08810626110822f00d2274c06592cb00e630a40c488c110b1062611080e9080e08bc03489d3090230ec0788bf910a607f45ef80cb07da1bc45fc83972e2e5af45cd8c3b0c1e2f7cc9e8b88819708bc03489d3044203a4203848101e203341cb82f72b3a0d1c3ac80cb17ee2e6461a8c191862309c3078b911759032e3ac8347045e01a44e9822101d2101c24080f1019a19dc0c48e07145e032c4a58c288cef1fdc4018c1a831301cc24083470eb2062447f8440831303340788073090203a41f68407044208bc03489d305ee0d1c0fe83972b3a19dc218818897130be45dc8bad176928be61e8c1518562eb461c487989be50a23acc347072e08bc03489d3044203a4203848100e6203c1a68ba110b119de5eb8b8d17a62f8c5f08bdd17b6200c30788c72e1e2eb451e8bdf13865ccc2c28bd8868f0e5c17b959d045e01a44e9822101d2101c1f681fd090201cc07880cd03d2110446088fd068e19dc5eb8b8d17c62f7c5ee88030eb22e8cb968a1d25f65c3c309857f17b119de1cb80cd07da56741a38677186a3064618930b17222e2233bc39707da56741a388790cee2ff243cc7fd07da0cac33b8c3b173e20743ac8bb9048e0e3cb968a1d12de03942bf8c248eb30894c4446778ea61df49858a3f14160c043e3434797f630f45f08c331872214c3be88a10cee28f217bc22f00d2274c11080e9080e07f4240807301e20bdc33a8879172e28bc1a381e908821d9c4608759179e1d545d2475997161d645d2d6bd0fc52e2e5e8877d26161d4cc8b87c6868f033443b88030c020d1c5dd85d717922e2c5e88bbf0c1e2eb45d28bcc97931d6410d917697772fec61e8c15175a2e9461c4bad919a32a2517c2f701e20884117806913a601cc24081fd10f20c045cb4879974a2eb45e78bd1177e2f3446195a5145e21e25d6c21b2d7a3ec242cc11108810bde117806913a608840fe807301e2216417b4ba5ad7a5bea17bcefb072e2e945ee82f717912e96b5e978890b308bc03489d3044203c41cb8e0310320d3408883972f1208ac110822f00d2274c0748407090201cc220885911fa2e8641f85850c522e547a9485980e6110410180cd01e20884117806913a621dc0fe8b91172e2e8461c8bb710b22f3a5d0c8c11f322e9417d8ba0974b0f2c17a8ba4972f) (ReplayFast.packedGroup 6 0x31c6638808d1d6d31c66388ec302ba3aea5cdc1110a9e2e6a638cd831b0231b474d8083011e39fc9fe8eb898db02ac8c74c67aa1e5a2caed413f82b204fc7614c65905620a42434c63a18e318608e8f188ce74fd4b5f455389ba16e42dd93f508d2154c339474f8cb616dc3a74673897a13149c886cf0ce600642454c5786ca0d840dc4c4d81d610549084c4b86c20d940ed8123036931162dc84bd13012f3e15c81fb179e605a620c5c52d9930fe26180211873100c202829a986f0af425a801500c930d61c28ce29863220c444936a985f0af43b64c258b262c7a611c1ff05c65cf2610d889279d307e15e873d0a120bacb9e82970032008403e946517c1307640a834c9837025c2d785332976264c4cc9217125648ccb2d4c19ac7a4d0a60bc4d10ed61da4434867531d50bee12382fb317d30563fb949e818f031cb754c0d880e06e2604d7f10326005c03a4bfd8a6611242f089c9139624344cb872d293214ba5fdd3212c112fe6295974697ef0adcc5b931697eb0a8c77d46218a4a18842e44bf1ac1a1daa5f1c3b305a60a6c262813297c31cf427384c697bf23cc45c4bdd8736093c13f4bdb85ea399a316c6ab094618b25ecc5c111523ee43154bd7a83224f42974bd58ad6512a5e9c5252d992f3ea5c823e8ccb1ff43324bcda14a06d25e4c0510db2122a5e1c2290e452f0633a94be8d0f14243434bbf8f261e5c33786de977700ac0a385af2c952ee603c804906425f4cbdd4ba786220c4c5d34bb5807256e22fbd2bf2d2d17ae2fb85ea975f23ec5d6c5f328e92eae20680eb0c3e077ca5593dd03712e961cf8846974710249e3412f887e5bfc201812e8cf319e47884ba18822518a5cec4112fb92e6640083d3067d290628d80b10a75271e0e885132c85184e07081048803184c2008c092e1e271c5204b97901e5bf207cc7f7106903ce07c80f292d327644b44b9581c2040a5c9c0e10a3602c42b292a102052e2ec9b92cf0ed526ce19b83351b2d1fb63b282c10d750cde19b8db087731cbc27e89b2866f2e2c7888b8b0e920cd46c883b90fda382419b92d31bd60ad49cc43378e920ee43f68d9126420cda3f6c3351b221fb43ef8035057e455435a97ce866f2e2c70482ad0d160cd43f687df0e921af46ff83b91b220da41b68de1066e06c46f9817f056a31421dccb8b077263f25c5cd910c2e04743d08b8b035e37625c5c617066a3644a9392d3035e0ad47068e21273237b219bc6170e921fa43ef83690fde0db419983371896381471d88991e22059443a8deb0ab22e2a1dcc3351b22389408e8dcc866b2e541b5836906be0db46d68d91172e0cd419983b9053a5d021dccd9117264c645cc8b971b42185c99484cd066a0ccc1dc8d81173a245c16a829b28225e3c3968d9b306a36a25ced329099a185c198833700be051c5ce945f1b4d0ee60c9943507712e5e5cb8d90973b360409f8d7e9737128c9ea4b99805236325cbcb931af636821dcc333066e0ee25cacd911b424ca40d7879d1b692e4ea208d76972334f46ba8d40971f078403b4b8d806a64e25c5c5331ac52e269948e3494ef141c328819f268d28d64ad8a292e5928be0478dc6942b262c510883693a737340458dfe93834ca46d049919b2225ee6d0808f1aed14864c8800f093e4bac25c874108d611b429093f490f71ab4aa048778c424f1a42cc7951171060e7818e6702b23a82074c18301d11c2e42c8bb50e16304242cc7090e0e2ea23b7c76f1ef24d74803476f8ede3d9c0438f808edf4d74046900c8eb3219c9b5470db0b61112376c44f096a1dac35e4677881222ea326c25917e117be017852f0a6662522d9c73717811466430922480e7141c03944819f263f5c0a18f7e87f3026cb2343af811e39ea0c1c1831bf2023c70043479ba65f7c816430581223f5217bc1dd00ed0bd68c297ef1e0109ae1048ef284b34ac42f742559db601fc747425189fe1292110ce27011e372a0fec09b20ad060e045808d1c2504ae03b964681e3062cc2340e99b8637140488dce819b3e0c84c808f2109032e046808f0106406a061c4df08e101ce025807680d30e5c078807300d20dbc21d80c3049e0444b7582252d79030e1cb807300d20dbc21d80e9072e01cc034836f0876032c1cb807300d20dbc21d81e303d2033430080c3087a23040de80f1030604ac0fe8d251a5a322c2ec822083fb030c1cb807300d20dbc21d81e303ba03c42ee81fd04a232220fec7ff018617741cb807300d20dbc21e88c10876078c0ee81e9037a03c412a8c8503fa145c180830b0c9a31ec63889df194656745139927105d09562ee839700e601a41b7843b03c607740788251862207f60fe81190222321a095c183072e01cc034836f0876078c0f480cd0c02030c09585dd079a3c4a117c3f9075d04ae1cb807300d20dbc21e88c1087607a4121812b1ad63294088838f072e5bac1a682031032359c381826b2e5d04ae06181830bb20e5c039806906de10f4460843b03ba06f40958c6d188a0886128876e8257030c0c1811b00e60e5c034836f087604440788073072e01a41b7843b03ba078c0f480cd0c021764b75812b19da497c92690d3013631da095c5d9025604bc0088017097a12dc03b8063142907f68629735025604bc4e08011096e018a0c1c0c3072e01cc034836f087a230421d81e303ba)))) (q (q (ReplayFast.packedGroup 6 0x3c425f4c825045a00d400a86a50ebe1d8440885292d9a220cb1e8ba517d130ee29984d1068e284c7378f3f02b25cfa294c00f002215ac29484bd09112fa6281878a974723e45d249958d623c82242ccd31a0e0f3c69742ef9052005434e86a50eba1d7ca1684c72c7a16fcb664117991e1c246a240a78ebe1a940538995045a2e8c5f48b7910520bbc4438039006a005434e875d0ec220441789391098e4b54a6585a50b3603bc24286df06c6045c0f1878a98234ca471e4be98d4a2e8c4ca82ef110e22341288235006a004c3ae875f0ec23c5c7af8427182235fc63a8c3b17d131d646588d11a1a0f6c6144427884e33ac4658ce897470bbc11680350d4a1d844088ba2982339d4749960d00fe57fc76f4ba3911a2e943c549c18a525b324cac2ef006a196c32642ef814e00543ae875f05de131c2f582f10bda1a7440886e127222636412859a85df029c443822d0d3a1a9428485032db20bc417792d5104a2de46d742f18e922702177c5090d4a140cb6c86b1014e0d1c28384bd110e2234116803500221d743b0881105de2de441292d7174a5b341b185290afa346c178898d1fda1e9c801498d931a1ef47f2498d8f4a18e47f542f1845a004c008832705ea5fc4b0642ef8d4a3d7c7a087ab1eb9029e00a869d0d621a943ae875f0ec22044b2b80a7116a131c9c890790949029e3b0875f0eba1a943589657110e22341168011131a12f49388519014e17cc32d857b0a525b341b3837306ee10fc19382f0814f1d7c3ae86a50d62263425e85190d3a49c4b2280a7002219d44088761006a00e411a965705de1244443888d04a208b4009802504062e8cb6692d52a5e14a42ad856b1822265463a904f20961e948264c759e3e651c03f89931dae3ccc75392172bfe53f475f499598ea32d44d08995328e3cb43d28f2a996b54346678e9698eb5834aff94cf207226a48224c119cf239d43d28e7a97470d9c1b9837705e20a64193843f28fe35e46ca8ba31be239640ab8c7897472e8c60888d11877238c68883db187530465f488cb00ba30a25f4cd0f07b630b25d1c42719ce31d46748cb504921bcc3fd90de931b20443b0875f0eba1a9435880152cae003c34e84c70dc24e44bd284a4884f23444718cee814f1d7c3ae86a50d62005421385bd098e22d40539270916b140c25240a7916a1d7c3ae86a50d62109c2de851905e600443b080352cae0bbc443888d04a20bc41bb83632d9a10f4053857b1a6e39ec0408e98916b1a9435884270ec2595c44383732d9a07dc25244278ec21d74009960c85df221c34e8811104a1634b6693910b0214a2128c7612cae109c42b8827046a00e41168035002a003c34e86b10d4a1d743af876110225b3412888b50a3217144c693c717460bba4c6c88d11de05e44b684ad0f1326341938ba71df51466a0184a484a3209c28c8251098d109e3c48427116b52b493844278e9227043af878910ae209c11a822d0d3a1ac4352875d0ec22044b668dab084d1e2642b869d0eba1d7c40887490f1222d445689c11b4d1e261168035001e1d843c492790812104cbbf8db08f1323bc3af8827045a00d43b0878906666514283878b864e591a3c4c6b10d4a1d8440894fa884f215c4138039006a00441018789084e4b3cb0288bf2956230444688ef30de363c0bc896d16f236fa3c4c039006a00541018db51182223447788eb0f121e343c59951098e17140bc896d182226345f4870b25651e261018b791b7a1e242e28179095a25b46dfcc11131a4acc5f44dbd863e1e5428496469b6b215c0078da70cee0bbe20a841305de36c618f96469b5b0dbc36f92d09b570d1c6d4c00f0a021224292951e9b4f585c00a882711721464b094bd398e60c2464646e19056216c5e9466f8dbe1b8433788b50a0a1e5a6cdc389253210a26cbd6fb01ad346e3728d1b253a32426c8c6bb05821ad26c7c36f115e1b72604c2d51811363673280471de9360e88f81611fd931f61d08c7c9b03215c40488eb11250ffe1ff8301323535fe2fd94749af70e14c9d4ced816233b26bbc38b32764b146944d73a0e6052c7bc815b1f49328e42e8898829735cc0a58ca31f9d35ce8398f9e9ae3600c1374d6b8e225b625cac407080a01ea4dcc38d0fee1c0c41a453b8a362e544dc853a9acf07440824d65880a0c642214d638eaa3c626b0c383015a20041ef92a29abf145c7804bdd937a24ec07f493786322f72132c0ff126e09924b4c33f12d247f26aec8df061e108a6add4ed0c31355e070961e9aab072c1a84d538ec24f6a6a7c1cf01fd352e2fd921885fb0bf41f884289a930e6c18d843c9a8f078c9b04d2d87360c6c21d4d2987e2108a692c3930875348e2028317087534861a9835708524b14b974d1f871610a4962993a9a3b1decb98990b0f953456a9a848e9a134b0441a4cf5aa8e01f2676c3832e39338e05980af14a533865358a71041a29fa66ed62d257e0402084c393087901a6084806899ab20a412d837a99531e4412d8796994b137c3588768992332443798d4e9947053c0aa8f7c9943631436f84550045327e39b87909937190cc3a453d911a138c16091c50ed65f1435795090a7a5742649c29d0529322eadb829a991320ac9c34c87a72a535404d4c85a67a12b4b9c4c83988a48aa638cc711d8131f61278b9c98f7504c93294072569) (q (ReplayFast.packedGroup 6 0x9560cb937884a318fcc3a42358bfa033c30141178d4a39d2053c7610d62029c08b8491046a595c178888304a200e41168035002221a4177832704aa18c432f814b02f62e9c7dd8f7b1f823e74bf5982c84ab241c12a89490b1a16044e042ef85e2045c0538039045a00d400a86b10d4a1d743af876104aa131c45a82ef181e05ea177c6a50d3a045c3ae80150ebe0bc412a84c70d62146417788b511f21d84053870b007208b401a8c79181e052a177c47f0db509563b086a50d62045cb2b800f0ebe12f437084a5091e20a4ca242358e160bc44418117014e08d401c822d006a005400786b10d4a1d743af876104aa2ea445a84c7187601e403b90a528ca1fbc0a5817b0f1210ec1b2836706be0bbc22e81b48fdf5194aee81930332172409f81790fde1e2447c843719aa31e261dc75f0d4a1ac408b8ba9116a1c2c17880a7007208b401a800f0d3a1d8403c94e92baa0c9cb22814b02f623e463c4ba984aa0bc411686b10ec23a24040807f1dfa575476a425584aa13641788117092208b401a8015004a1ac4352875d0ebe1d8433a9947133248cc5d481590a66540445a864d181f5754b234ba98cea009408b8491328e267448f825509b20bc401c822d002a003c35886a50eba1d7c3b088111752017c6078ea31cfa0a9403f8ea12baa3a725d4c255007205747514255814e00e475580a70d623c8c17881170922029c11680250ec219d426a9947133a247c5d4805f1e260a9461d82552baa3c0a61dc11710221d843ae86a50d620054007875f181f22d403b84c728ca53ea5d4c0a72c5d1c2e05386a51e9600e43528eaf0e161ac435288690cea0bbc79381590a6626242d48f528e17029c01c80350d621a9443486751fe23e1c7ec8fd10a66056c4c485a905de3fda178c2f1022e12440538039004a1ac435288691e963c9c7578f5f0a661c2c1778f52932b010cbba470b89a216a431a96ba85e31ac41788f2d0d6212363de8f2088bb216c62042f185de045c24880a7007200d4012886905e211743de97eb1fca3f8c7c085a90c6a14ccb5d445dafd63fe47f68f8b18763fd2178c117092219d401280a7006a5fac22e899924660bbc01c886905e25ee479e848d02b214cc2f385a91e7d1236851863521350bc608b84910cea009405380352fd611744cc923305de1d843588039002a003c352875d0ebe21a42468083011e1e9c178861d9e9e3a3c9988f02891b12942488f3d306e305c2f485a70b5214cc26384ff213504fe09f92e52121121626896ba860f1344c1642ef822e003c35886a50ec2595c17784a509fe606a08bc035045a00e40538117060e1214246878b002a004434e86b10d4a1d7c40888950fd258f442e82ef09fe1874c37834712da05e460786f31751123632b88f702f61c2c0a5cd73029605440aa814d1f0512164ca848d014e00d435888690cea3cfc7378f21090a3cf24cac48d13292f4e654929d0f2112361838117007208b4012800f0d3a1ac4352875f0ec2204433a848d18e618c443482f10106023c7448bd31df90bc62658499328e266491987a705e23ab40ac98da85e313b41788083011e3acc75093311cf931ce24684cb060e045c3188039006a009435888691ce6397c73585a90a661264b5d4bd386420b84193964511f62e945bc448d814e00d47388307014e08b404687bd0f4e3b6c7a88083011e3d3c74798c91e050c1e08b8631014e00e401a86b10d4a1d7c3b088690cea2f4c183848d1e963c9c7578f5309da0bc2183cbd3006a003c352830697a7045c01c80350d621a94434867517a63f9c31884d9213a46740ac85332cd214ba5e9c0a70d4a4722246cff11f0e3f647fb85a909a214ccb5c852e85e316a426c805502b22ff208bc6a5022e0bc47a0448582b214cc2d4898885e3045c0538039006a003c35886a50ebe1d8417883079cea02340418edf2bba3a4a178d6b104663d2c73a8f271d5e3d4c02a805d0b5218cc2768bfc822f00e41168035004a1ac43ae875f0ec221a43a4811726520c1c1788485091a5a841198bd31cd60234041808f0f7a3b547448efd31923cb25e9c4cb17a6397c7398c3b8a6616a431996ba97a70174041808f17a616a43198c1697a73c1474882e106411e2e414882516f112363ae875f28065a4c5e9448584a21d74177848485e3045c35882f109321e9c79542f1822e094411a822d006a003c34e86a504061d8440882f12db2145c64842f185e25914a6083212c8d0c1e08b80a70f1630ea178cb79091a32445d18577060e0bc44038c7f0de6342a61dc7a71e9d1e2e3a481172652029c128822d006a1a74352875d0ec220443c5882917a61b7c65485091ce22fa60418e8e8f172de43c88ba30a121e2a5e9c75d0ebe36a4a01885b2d99045e08b80a71e79045e08b899580723aa2242c5050f21045e0538039045a00d400a800f0d621a943ae875f0ec2204408b85590a46131c4ca84850a0a3cfa242d39d090a284c79f448590225b642428b78932b1ac408b86750b5214ac4348f1102b63c844c4c4d12ca614ba242cba30f150c1e4c486f319b2342c6ac8d35060e0e04242498998e631fc6468bd319320dfc242c8e9079e0fd44c4833e85e3350c3798c8e822f08d41168035001e1ac4352876110d219d44ca85330a5e26649198c3b05e2323c08b86f31a862fa495388f9090a) (ReplayFast.packedGroup 6 0x1eac8b24b119c1e107470c49e7877638745868b1708ea2c42346c44f002a007c55588e9156e165c52680d701621a3420e90808d1b113c84342ff877602c484341079c3637f417f8dfb1bae1d2443d84c3096a11542288e211be2481c20987690e4a1c8cb0b993d11ca18245b28b6b160a23a4331880516b61a34062861b13ce2a7c5a8927b0b0e041c5a34df19be233a443d4e219be221ec6748dfd1bf61d242278453104e215c6e992de9c3737f46f88dfb10f6130c25a8453155e386c7038ce9104e215c3b4965725bd03e61c880f89c3737c45578dfb10f6113c25d84511c3633a459787210e2e234458f8c9f16522c943bc857d232e11d45914e1b9be237f4557993d15ee1d84593880505fe375c3a48455089e1144413920710ae2ca4331868d1362287cb168b2b1012374c9b54dfd9be237ec43d8dfd1c36339a464cb7311922dc270ec44f08a2456c20e917e9bfb37c443d8dfd155d0bfe6f882ff155e21ec26180211c920a6c70e888111ca2af270ec87b1bfb237c55f4881904a130c25a8455097621748c498a485ff37ec2618455004212ec724829b05fe209438e8e1b29a62174c5242ff8986008414d92711be237ec6eb887b08aa114c17f8b2b19d212b494d92852cda182470488811026238c57b8b21164a0e14062861b1526163c59142ff9bf637c470e887b19d2130c010829b24e2123443d84ad2cda382444084c1089e239447482ff160a2d6c8ab9131018a37f419e9437210138762618021053621ec25d8ae111a62bcc256966d0f2a239438b8aee9c37130c25a871d0ec9384e1898ae09c1b37f48ab842121fd37f620e841f21e537c624684c3004237f41cd8df09c13130c25a84bb0f2a1c4c3b2422184423842703c4c3096a1c743b44e05896a005403296469bfb37f426180211872123421e4dfd9bfa123443d8361073e2af422088cb11c62b0455b8e038caa585a6fec48d10f62afc46b88c5157a4b2456048d991b22c92470c8db11c22d6a6fdcdd7089e3c9a6fcc85d255d37ce26180211be35f646f3843c9bdb0d1c58f4debb19649c26f3c403053537961b192469bc711542288b2925c62aba6efcdcb167137665b586fb16c5375e246844f1bae21ea6d6c4c308aa12ec2288dac9baf1efc3de915c9ba74ca47124dd1904e215c9b54dcb889e11442524dc79df63c440478fca97330dfc5cc4dc5816241f25f2cbe51f963eec14f8fb2850f0a0c14383672d9936d640586ba9a6b1294558448d85e626cc25a887b1a6a123415b98af1b6a12ecca24db5889e38b43d28e329b63008400a92a51b5f4b6c11b483d96d6232c5b747ed95de235c578448d9a6a21ec261844f09761144b48883d091a38ac6e28db517a636bc3f68d8319ce1f6433b84091b61371669a84bb08aa11441b186df2475211e26184b50ed60c5c67347ed898612d422a844f26d6215c3f6876a907b12ec2619691096a11542278451254a36f44238363074620f436f936b1b7e1e4442b87ec9b7f12d422a844f08a65e3435d9506908f130c25a92d7108e202c3b24dbd86be1f7c4234db5896a54c2246c87b089e12326d8c655087d36be26184b508aa12ec8c48857258536ae23a91929a6b21ec261844f097634d471396910f5638ca6d4c4c1096a16442cb85fc9b4f130c260839f314e10fa6cac64d19ce363e00d84bb062e01e26c1cd4516b6235c5ae4d35898612d469a8d73856e1daa6acc4c1003e075cc3c4d4591ba238c5b84d439666237459d4d3585e626cc26184b50042114c15b82992a62217496f4d2f95fe23545844d1b95b6232c56a4d0d8c862c92685c4c300420adc14c4ce999d2234c4728b729a0f232c5794cf991a6237c5ba4ce9965e232c5954ce799ce2cb446b8b2a99cf239446f8b7099b323945ad4cd5992e01da669ccd311ae237c54181e71655334e5428b7103ce23945964cb5873635920e1d7ed2a66070ca334c99898212ecc7a862a99232a0423a8a7a986f1b9422a844f19222aec37f870916c630dc5b54c9188aa113c37786f30dce2af461b8ab8991f1bbc3798abc986f202c6c84ba984a61b8a43dcba910f630dc7a34c3b902a08f261bccf91cf52ea625a801500ca0ad45d48c3710f6447c61d8f0d0136021482d4c8d802a55f4220475d961629d43ae83c5327a2bda642c81b069d31fe57b83c7161531e655c870916c930ee5d4844f23452ea65d48c3a98eb0ef41dd8ac49883310456383dd163531061e183c715b12ea661b82f310f6113c0489111013602247404ba78012084243dc44f1e5a2e9c78684b5002a55d473d887b175231047af845108aa1b6c22784a5166e3cec3618f6498833d1c5d38f0d00364cc4501487b975212d4620925710f531ce1c78d70988331043728ba71e1a2ea44d48e7a98832e9c786801b0976281261dcf0d181f12d400a9574974f06f425a844f002a11445d38c0f1fda468c99b925700c647348518d8321c23c7429887ee981f113c79684b5181e0ebc92b8eb4981f2e9c73d80ab175212d443dc015266e018c0b0887b1e392ea622784510a623cb25d3c08f1e8d27063048572916b1fe4417487b9d6a3b347a887ef828213440178c1a8f131354c27475d94ea2c2c1e68b2c8e17141c2e0994a8dc3137c43d4519a16e33d223fc7b70f5645f222ec1572dc50bc626e8547093a11a2177c2d71909))) (q (q (ReplayFast.packedGroup 6 0x2d924f7c42b16ae23546c08b688d2721bc787426f80d2041c43d8455089e09bc34986bd08562044673469380d21a4c59349bb919a2cba349c26f06060bfc034810710f6113c2288db1165a339c3a99195228e1a4c557820d2df62bda349c06910f6041c2278d9718f109be6e2806904de2c9c59687fd04060c0c2e582ff10f6339c46e8753164a15f42fa8b231642146c70d86e50d2627bc4dd85369b8b0c0c17f8069020e21ec6d8c5f9164a23444718b2f1b022caa137c30305fe01a4083887b04de17e44088893164a215c6d5c8d1165d09be034810710f61154227845119ce202c13786b486070c0c0348e531e2e2cb26cbc7170e422ca458f88dd1be10c0e227887b020e3e2478b830312d5082622a844f040e08245838b671483206435e496b90f601a4673480d81d6187c0dc430385fe3c5c18183092df60c2443d844f002a007c2288b0714821bac97c87170e422db459d88e916ba165c2c4857d14ca365c5a48b53016211d484646eb820e10ac5b3844f002a007c4068b490dd629944b58d9701624254340883b21251bae22a844f08a220ec2cc858525c62cec5a98b6d0dd636aa520cb07020e10ac5b38805089e2afc1069143148221ec260844f0976165c5ae85850c6a190c8a290ed03ae189a520c44f08a629944b58577101a15645a980ab01c24a7a4b5ca65089e005400f8b491b2e3712215c455089e3cea184c87b08aa113c22983090462202c5838cf9250a10ac58d430984062d9c1848b07100a36c45ae85891692165c5328bef12d626ec2be8a4116a536c6474887a861321ec1128b972dc22afc05580cf070e2d2440183090a7723a45ae430994ca15f429d8b5286073c5c083844f0042005456c8f2706062d9c11f823b254a09e4184875522c50c0e1018ad910f6115422984511b624b6c953880b0dca2afc5b68cf9070e0c0c1248821250a23a41338b1b16ba254419583ef0b2e15f44b78a6501c22d4a793c10708aa113cb7d8f271e77202c35e4f279e2e2d9c56c844f160e0f3c107913a9e2f041c44b4ef188aa113c35a86bd0e3a5e3272cc597003e00542c48e2181a62e5a17fc2ff1c41394e083887b089e3e2266ec1c500de3a0217fc06914ea21ec17f88e515050bfe0348a7519ba041c43d82ff14fa23546c08a8685ff01a453a8cdd101220942278015003e17cc2cb80d314f2292432d98a926d62e5c42e8a7105fe29ca66ec87b098212d43018a850c0a236c2c48a8280d3394c034865b19ba394c03481e71c43041c43d844f112e3e245424cdd9ca601a40f081e7003e13040968cdd081212d400a806303d221ec2278e59087a0e4c0688e21027e1944b0b4e599ca601a40f3801f098207840968cdd095a130c010829b1ca601a40f3801f098207840968cdd095a130c0108317053133767298069020e21ec0f384b5002a018c5c784c3089e12ec724879705ae3db2034c0691cb2041c43d844f1e2e3922034ce5300d2078c0ec81bd1c361b94083887b1b06225c0b685fb25963bc45ad8aff14be2a6466e8b409de3113c4718b0514c63c9c5a34cdd81be0e140588cdc9cb3041c43d844f1c92394c96482f31366041c6c0839f081212d403481e303b2386c43d84c1089e005400f8e592df63bc42bb85fd01ae3e245838b5d14ca2d24793c5170162423a778c8270982008400d84bb003e189c07d928d06f647e49274e59a72a4b22034ce53020e21ec2278015003e3bc47248e4f1cb20e4c0349505272a10f272cc87b020e113c7248ef11ca6005400f80d101b239641ce88131126215c7278f2708793bc62608ef1020e12d444b85ff1026224c42b8e53002a4cdc083887b089e392479389e92c8d3c9e25d81a29e2f12ec727839f034610f2778ce531c36041c43d84c1096a113c01080150036360c412839f00c63bc47249799014a393c1bd843d04ea0b6c9274e21889e3884778c4c1096a113c301813f150a237453e4ead8b12034a72cc87b002a007c06880d903d216446c14e559b1e0ad43264c3b804200544088c3a9ca721ec08384411ca6363c326844f1c920084a264e5390f6041c2278e490882394601093de9c9f130c25d8e4d880a5512725cb1911ae2c6a724ce490f6e1e7c8d04e49a33e1eac8d94e3d8ea62b4271bc4b5002a018a71ac8d715a938b603c864c9c57187c94d4e298986008414c4e21971e3db270ec015003e03442c580d89c3721ec083844f18f331e43d887b7233931e68d687bd233d120655f8b3b16ce64545834127824e31e209fc13f09012e3e00d84bb171d12361cf84c309824b24c50843c820f041c188848c9c332da44658b649baf2c144658b0886a7339c43d426f9bae37ec78f426984de0d4c1344dfdb16a081c1048b009bf72cb443d845119ce4a9c46e8b291be32c9423a857d164512362468dd29baf2c7c38d8ce69ba7113c77e49e7adf62c1a470c8e116e2239c5ae468d80420054352823c88570eec7874107891a1d2443d844f1bf637f470d8107104a2024215868d0b1215dc2c68dd326d6220442b8d2f13ce2c464748ab693cf113c25d8717193e279c6f8468d885638743468ab30e421c5c5988b4511d211d45a0857d167d10ae404882506624dac42b842b11a62b02215c42b1c0d1a364128809089e12ec346871716224dac42b8c9f1bae37c68c387ad22ad375e227841d22ba) (ReplayFast.packedGroup 6 0x231e0cd878e83ab130c728831703aa231643d830910420be4034844f004212ec00f8451095a4a6cac182d72b5a48eca6f83fd1a861c54252482191ba2d821fec3fd10e221bc7a643fd9e323c4443684931e610df64b68a6c85f321ec46b88208597089413f4109826a007c260812d0986008414a8403021210f46a484ad06fa2b045848aa514ce2bcc12382f90652037c03783fd059522465c7964690cf172c2ac482186120c0c5958b73081220841c9843d06062cac43d886706062cac1848b7310f6113c5418e371b0607845c788cd153e12b458c811b079a40547c8806f18c6211c3f6486783ce360a410cb0506062cac43d88211b050c2643d8309069520860de81e103d2079c54f8a631506037c6b04759898613041b984030eb11a4e179843c8a77255cc83434b919623145b84309913a21ec18486930b1220841a58867160e01a4228857d0b26165c5a98b3b14ca11641c18b67254e14ec5b6434b8b120cc41a54867918a21ea410c8c516911a4e46288d116b914ee23a8b928697209426184c1002a007c2cb880f26d6219c20194811c410c26181887b118a2cb2181c87b0606227467c4303882e21ec673830916ea21ec22a845308a20d2c96d880b254e2afc9428b6d06060e1c187824916362084379857d0b2e0cac1f78b5314ca0384a9c434b861201a443d8b670606164c59d84590b122d22184c8df10f509be59e8b6908b22d2a03ec01b097601f45718cdd1529077e2618021192504fe22c8b568273206c2ac410795fe02cc5a040ad99c62bec0568a5a80d321ec09f834b19f209bc09a813906960c2429d81df00d2041c43d844f165a2bdc794886d212202b40598a570b222c822ecc5371b550d2e09c8809061209bc09a8107098212d42278015003e224c42e813100c60d2c6368fcb02823e4a1a5d08720d605147bf430983be04e41378135002a007c18441df820e077c1a5889687b3005400f85971d590d2e09c880f04de04d426084b5002a007c5cb972701a6165c2ff41df90f604fc67c813f00d221ec5978b2d118e077c5924309ae46036209fc069061204fc596813904de04d4083887b089e14ec7c443098272041c43d844f1012239c6e8413f827209bc09a8107098212d4227834b0b2218141ec826f026a0054184801f02720d2c2c880d9096a1304302844f160e2d2405990910bb22d74466813e86970d2c1378135027214ec083844f07b30f64794453b898212d430185890c090f6613783d9089e40621a5c26f026a0c2400a801f01a2113c5328b07015a1a4a184c87b03be0c0e46f853a83bf04e413781351cb104e6034887b19ce0c0c13781df06122c641df887b0272244a184c309060701a443d8ce700d22cac181810710f625ac6e8881511210c0e43d806919d10bfe99881b2827309bc09a8107089e005400f8897027217cc58280d905fe2d1a0efc26f026a01a4083887b089e005400f88d909560d2c464885d03be32b406c8309168e0c0c582469387a2421a1a5c87b00d22364255826f026a041c00a801f16562cbc4618b2d10ba077c6568af701b20d2a255c69309552366034887b08aa114c94288db1376238459588d9165926ee1378135020e130425a88130bfe225a46dc26f026a233425648cf80f2591a466c4c1003e04c4715812c9193232446d88cf16e922461378135002a007c46680d90a9609bc09a8015003e03644098069020e21ec4488e1d10ae1a4c4dd8b24919b01a4083830915ee0d2e44b887b020e01a4137896b026a12d4227801506962cbc4668b250be62c8405990870cb641d40a880631efd25ae22788e79c5e1ee44d9434b90ae209c09a84c1096a113c00f936b10262c842ff80b3018a421c09683c5095a2c2a184c8e510f504fe2278135096a005409f430387a20bfe0599086827321ec13780691656244c2f98b47020e113c0ef8b19077e04e417f8a63015e421a17fc8152ab904e609a8015003e04e406941df902a4c3a09cc397102a244c09a84c1096a113c00f813116320efc1a590c702362a7c0ef8e0d21fe581c09c8fca827f018c09f426f84de21ec472830904de0c0c17f887b11ce17e4489c8e916b5239e184896a91ab11542279764861309bc18182ff020e21ec18485f91b0214de47488d316c10c2629b826f05fe21ec184887b04de33e429b830305fe130c22a844f08a6203c5cb928502da61fc706430991aa237c18448d5804200546d7823e8a6f14dcb7d853704de0c0c17f8069020e21ec673887b0bf2205495e86928a6f01a443d853719ce14dc137830305fe21ec2fc871791d23362375c40f05351a4e3498b61119e2d6a349c8e711aa2dca29bc5370d26041c6c082ff060617e4137887b0986113c25d8b11252e1c5c3c88e488d2714dc40482ff060617e44f7826f020e21ec34987e911251a4e4048825089e4dac6c0885d1a5e083489d83bb1626235458e453793de19d4137806910f61a4c5838c790a6e12042278451157e083433a845519f21c9c1879207064a44c229bc80504de0dfc18185cb05fe21ec22a84531b2e17d45a48cf90afa2d4c28d8537137a244c3758da9250a299458d83bb25d9365e29d887a98f30c0c26084b50b1a164c2fe469390f6041c22786931e5127be137830305fe01a4083887b13de339c21588df16cd27be22a844f0bf227bc8b48b5711ce)) (q (ReplayFast.packedGroup 6 0x2084bea8ffc845f08245b884c3096a1154227880b045e3644135c76b0d6908be25a822f248208245b8882505e6130c227801b0976114438d844d0e1e2cec5b689b30a2a3cbc7908f4308ea1fb45a9884500ee03dc9fb422f84122dc44058455089e005400f84510d761c6c38796fb16762db458385151e5e3c447778475067a2d4c75485850aee035a104cabf05e60e3c135822f118208245788247064a0c8438484352b3a2c1c96398c0841308bc55f838f105a0bcc22a84510e12082418b8901240e2db412492c7157e1c24460838f106d082655f8709045e2304135838f05e6130c25a845515b21dac10482ff0dda1fcc6b842ff845e0c9c55f84b509861dac56c82092baa00540328709118209ac1c7882d05e65e3440c82ff11fe0d745a487f91ae10d762c5813914ca2a140e4805d1cc50bfe38488c1071e1154229845111ea481c9428b5d16da2c6c28b82491e2262fc1e4895b150a28a4b7b8cbd169108be1358abf071e20b4179845508a6006c228887b00d20c0c1848337165a2dd4413840906ba0c5c9038d83108e2b645b6870904920824c5f895112b625d451483fd2f1a2064a4087f1250a2a14466884916360f241178aa303c2187c17f8c9687fb130c22a86ed0fe620d2104c20304110d76578830916ea0ff4ac18b1b07ee0cac1818b2d081222f455f824710f60e3c40e882d1b06325c30d870915462d4c072853b06b909ae55f82f316ce09ac5788247182909ae55f8b670e0620b4179845508a209ac460972f144a282c631824304922db437192070ee224043e383170eaa2b62631cb67157e20b4381826b11825cbc5128957071e0bcc136426b96ce2afc22a8021002a11441818309165a2dd418b92070e4a2b6411d826a91bb056c46e475988121d622ecc6310bb131364058ef088ff1f0c23f4bdf8742313217dc70905f50f5e1eb8cfc97bb234c6ba40f98e0203e25e4c02b328d2e8e2048bde968b0764bc0467184ae19c2588c4d31f8527de47d986293df20245d149c58a022f224dec4092ff126ee19b8e0e815f21a40574973802653124b5c9492ddd24ce02c949a8a5b4e6c2964913804e5932473c5a92d85238624a98ec8e9b12dc3a6445b805e116a46fc4d12c95237626b965891b74e6c9e648d989b248da13ec1bd04f9232627c935890ff135c9e14821a38646ea3e4c44b12e50a4614f829087fb02bc55f8303165a1dc426184b5089e12ec22883fd0e921dac3b2831715e21e549538b71071e1c243e4851516761c4425247c985e61f245048955320d0ff61fe8f4305ae01a419083fd056a006c99887ed8c9a047473743fd815e0b5c578801b26620ff41818b2d00d221ec3db85152faa1fb471b81e72d923b823f6cf751b3a01bc7d586cb83c22a8a1fec2d705e621ec0578b5d1a8a130c25d87950bea12d422892a70eca0ff457845f588aa1144c9243fd815e145c22892a716ce0c0c596839f00d20cdc1848b750812209c55f82470dfe0ff438a86d316760dec22c80dd1692164453281d125250ff60348021002a4a948eb823d30b902be43d83fd015e360a2eec0b11689076e1068b68815f1b2c2fa84c3096a35cc25a80152aea208424880690036232425d80792faa0ff443d87ed061217740ed84c308aa114405786e50f621e947ba8fff00de1e5454f86df0c3e0dd4c8040af90421244034801b119212ec03c97d507fa21ec05784c310fe21bc3cf87530f6e2d947f587950e223f42464c3fd10f60c242ee88210922076c0578069096a115400a801b097611449038b6b0bea0c6418b8847191e38d4032875710fe4cc466a48c5803612ec1ce8dee90ff26a470f48218bea0ff436581db015e12d400a801b0976208455e839b1aca0c6c1a948218d96076c1fe887b0612177459c8261104202bc1908d950a2a32348a78f42904311542278451240e1ca41a346cb91ae21ea2fac1db015e11022eec8d716e50ff61fe858903b60e7c41280af061201a46d3843f06d210249b5880b0acb164c13745399bfa2ae4555820f154d0ff60ed839f015e0c2443d8821081210fa1a9c0651c590796123824915d9076e181887b03b60d4c18181e515ee3094181857d16461624590806908b22c9c96d8dfb155e165c1c08b9314ad0be60c58eb683cb07941a94139889e114c06785f502710796181806910f6114495286e511ba2c942c4857d0b2e164c5908b2314ae2c7c22c851b01c22c9c96d92a71bf62abc5948565071a09244e289f712ae1b2c3d6826c83ab116459040af860621ec0ea80af03b7237459240af8606075417c857d164602bc32d801b0976076c03b81e50b1201a443d84c3096a005400f84510a7205ac06b92a52df6164cb238b1f089a0ff229cc5891642079452b851b0ffe06f443d8b9715ee0e0c6ab80b1126614e44b2887125d902be0ea830305f2162459087ff0afa2c8c0de8a750bba165c53a8b210a36295c057853997ba14e20eac2f90612130425a81d50b12079c30281e7003e00540f480d3096a018c26081e1025a25b45cb8a8714e229e452484ad016229cc1e38ea283ab0be418484c108a612ec22881d506e20da4204840708061d645b08b1d154a18ac407857316122d541e3946a83ab075417c839f08790756462887b0612208421682f9073e005400d801f03aa2f7c45e88c910fe4a52464c4c10976) (ReplayFast.packedGroup 6 0x2d8c57582b505fd1b26228845502064b8c25a844f0ea62db4578877b235e0bfc920985c8c37100426184b50eca3d6c2bfc57f1c7a2b622bfc7570eaa2d9a200c103098612d422a844f0976114420088c1060602bc1848b2d16ea0c6c18c84090ed615fc97186b50f2a1f6445c457f8986113c25d82790e2664b442c440190f6040c25a8455089e005400d84bb08021b2413c871d0e261c7c2ee857f00f21934abe80650d7a1fcc30d870d8a2a3d0a2bfc103098612d418a876b0afd1b2626184b50d921dac7ad46c98206113c00a801b097608a418d8315088a099448480792afa197c679461b96722cdc179831b062a2c7c571838b0ef620c4b4d87c68803100443d422f845e2b8a200c7490206113c2288401062a15fc252834716761d5c565457f802a12d4081831500ca0c6422782790e3a1774c96890112121934209865305c222fa200c749020612d422a844f002a006c25d80790afe09e438f86bd103217743268065063610045788ae115ba2b8c1e98c068bbb10e4a59457f8976006c03c84b5089e111492082292fa233ca200c4bb003601e43a481030986130425a8455089e005400f82290636111435e992d08562404a5989090e261c7c40c86590ca61e5432694ab2c0a018c0998175015610045968cdd154510062bf85151e2221d4200806f20a108be1e98d2884131dc4b134103896a005410480af045e186c3648435087210bc41f810311fe209c2ee870d2aea2312508c38d06b6091c5748aef03a234224a8c455089e1fcc3fe87f50d7a2d92462c2f31366006c25d864d00f201dc16c97952f0a05cc98f81768e1b02bc21c801b097638dc502864c8bbb005425a822f041202bc364843905e626cc41f861b020623fc41388c52aea19322bfc0af11822ce45868af9078e30d2200ca91078e2a3a081c2f3089e12d44d980af107e10e43728455002a114447a8653020616542bf858b30be4e6c3948821118a1b8c4aa864d04864904abe870d0fe602bc460921512a22d445a38401153d040e05788f5107e10e421a86e505e6284441080af107e1b9422a845102062dcc90a824304921b8c5b74103871a02bc32c883f0dca040c2ee4821898612d400a801b09764cc43cb864d062e01922eec45508a21774371920504862bbc13696f52615177605788c116d620843bc8a090f8e3c6c43a8f4e8207212c1c680af107e1b94460845508a21fd48978d71242a2874513820304860d5c1ad824925f6244445081030ee202ac46d86e30692161c2ee8b02942302bc21c88c105e612d422a801508a2298c533912f143a289497d8a0b2616294418b8065149e19343ab82e10f8e48143bc8a6093cf29449028a6093630c5c574495581d630324a8d2bb16e523563bd8b6e917b080c3a486bc908f20945a3483587a60f0457a47ed81c24a4a364c6c9045e0824057845108aa0c9448092070e522424193861b0dca114422a920705e616542c3828d0fda2cac5948b21049264aa3f6c3871042262c3f6835707de485458c482194422554897826d04922daa3f6c387015e23042148d5d039e0f0452a4703a6621932364c209015e20fc117461b841202bc11786c90c361c0c37f89088e070824057822f0d92186c192883f155e1b9405788c108aa114455e89010fea0e2c90388310e52289c2bd89110b2a2ad452680e1039e041237fc83f015d186e05786e5118212d400a86ff11fa23d455e8ac10fea1c0c032861b062e29345548391261628dc4184703815e1bfc47a8ac10872115400d84bb08a2193403c82e11b1e48145538abb0eae1de47b046ff956e145c37f8aa70eae3d0a37fc0af08723952364c4b5098635ca30dc0af118212d400a924100c60194063831715562aa4ac98a37261514ee3a991dc87fb2aac1e98aae845f08bc11ac44f08a20d1c69a422f841202bc46082f3098612d422a844f08a208d410183fd0e9208bc3b286bb04ca1fcc1a384a516720e3cb968a2512ae282c3e387710db62cdc28ec24904d90ff611a8203041208bc2278203088a11441a384a5166a1d4c7ad4235898612d4010801507fa08d411d82370ed6235211ac3fd04120bcc22a844f003612ec228823500f20b846c78347094a481458f8b37186e0e1c124826712a625944d88b9915f208c459a87fd0ea647f211ac2c1096a490410480af089e114429d84c1096a11542278021002a196428e860324ba08f411a96f7172e242229dc53b192a3c8c2278451068e5f54738453b889e114479491b92faa39da28ec4c1096a55221fecef3045f1bfc26184b5089e08bc1fe8445186e1daa1fec6f316c5099622a844f1b6908be10480af0986115422784bb08a21b7c36d825b0f2e0c9419088f3024e0adc222420984ca08bc5b3820916e22afc1fe820d13cd0ff6132820916e20ff42c98b5d0a2e3bba1fec265089e114459d92871dd90d76372826884cb08bc1048b71157e008400a8203047a08ecc008399101e0d341ae80ab05e620fc1818b2d062e1d6421f8af1037a0444123826514c90d761048b71004208bc00a823d0732203c11d834d096a49041018b67157e115422892a50dfe0ff4596832506ba644c5b643fd91fa10e46c78b5d0a3a145c82a435d849202ac179838704ce25444ac89f112221b245088d4f14ca0444002864c85ff113c00d84bb08a20b243bd8079235e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209c045809b22b1022e72d8fff262a022c896425f82063c2a08dc34b07f6214c50d959280fb040c26184bb00fa1e5c06582ff1182097c084811b15e22db45b38b7506021df43738d1d22f614543908b3a8237130c25a825f02121d941d184bb00fa1e5c06581030236110c1358b6f15e61e045b4426b820612ec261807d0f2e032c12f8109096a1d941d1811b088609ac3be917d0ea645cc28a958b0e422cd2135caed15d61de4365411b898612d43b282ff09761e5c00d8079020623f408d83f715d22bb457587790a2e14ea08dc4bb09861e5c5b0811b15e5097e03e82ff0976130c3cb80cb003601e408184b5120223fc12f876504d60b345b78af316d20c043c0c77b0d950b3646084bb003601e41668aed15d6197c3bc875320ca45f4042912c859b212c1668b6306021df4365c75322f90b3661b8a3d13ea1e041809731207a2d9403786ef15360ffc0f0808721f909ae17f88c10976130c3cb8af116da2d9c5ba83010ef21b9c68e903d010e01bc36590fc84bf12ec261807d0f2e032c00d8079020623fc1358af116da097c5b8426b80fa23fc46084bb09861e5c065801b00f2040c135836907da1d6420388190fea0b345b7825f16e50b3606582cd153a0c043be806f20790b364258c37147e258418082cc8feb2bcc5778aed15ba1de4b13871d8dde28dcac9426b8736197c21d425f86021dec377917b207a1c7c03791730a2a021c54a81e121f9042638e826a80fb01f401084c30dd501f641381030986115425d8451021202bc460807d11ea23cc12f87710f2a229c12986df0dca1c643898e0908fe1fd41808aef15d61d4cc82969b0f891fd605788c108aa113c22989bb0f9645c43f88a090ea61fcc510882f16c9176e031964688ff145428b8b3284bf11fca55825e88ff0424057807d1152040c1cd84bb003601e42618021002a007c14d93bf0876065c9ab964687ef12ec00d8079020612d400a830102362d643bd9173207a020c043806f1f9243f454c81d900c5046e18084c1096a145c8b990330ef601bc54e98090c062a042ed916a819711542288ba880fb042425d801b00f2040c221811b08fe01f47688103089e26ec057882708aa114c4068e85015e23040378a93037206cc0758119181e295c47881c9165629d43fa8833024628745858975109e0fdc1d8407d8886046c08480af02062dfc25d801b00f21144065807d180e40c40439166980f113c60380871e0101f606584bb003601e425a801519e640cc03f807d1f7d33ce25d801b00f2338e0438e848197113c25d801b00f212d400a845121ea43cc87b80cb09263e7403ec0630986115401084bb08a20a6c43194ab2c3a1e5403e8cdd84a6335638c86de96ff110c4138103089e26ec22a8453101b22a43f8865316fd11fe57084430236040c23f8ed1038a074c546861f15d111fe25d801b00f23b440e781c514a25dcc54644438602384a08dc109015e130c22a802108a6046c4848839250a0a6a08dc65f015d042625d801b00f2040c57881090606110c23f830315e20c0426184bb0cbe24242fa879502362db223fc5170cbe2d72221cb2d0602040c66e8aa31da2073c0e98a65101a2d72084caf1060212ec00d807902060e6c08488f516ba145c819806f154610ec08184c1096a00540ec8efb150a018c3018fbf02ba45aa084c39b15e20c0425d801b00f2040c26184b510f6110c0848b710bea4b6c3ca8b6d0eca11fc08dc77b22e5042643d8af106022274416881d1b06079c0f481e119a62334551810900de2c6c08d9012995b2c945748cdd1531325e1c28d192d2d31066208ac4992b114c22880f70ae520ce1c88832992720043fa8b0498f307740748c7c98c712d400a8d4700c530de3c0963a981f303c0e781d11649303e52b81d314bd100604d8b6b16722d4423a8400981b45743459170980f40bc249903292a30c0c229845112a12e6604d8efc92a303dc2b986532775100622784511e3d0c265b38b2716ca35b45804303860602bc59642ff815e0c245ba41038206115422882ff0dca4b8c20089510dca2d4c42c86ef1bbd2d4e22897de92a31004228845502060bfc37292e304d65f7c37288590dce372c59a48599b962cda386c6e5089e11446e58347166e1b9c59a426b898612d422a844f04ca202c114826a8c37145c5ac440188a2115408182ff0dca4b8c26184b5089e372c1a38b370dde1b9c59c8b350802202c18a826a88032cdc25d84c3089e1e545cc8ae285ff040c179840105fe09e413a861b0afe0c6c18a8b530e1a130c22784bb0ea62cb457888590f2a2e645b6470d80d2230426184b50eca12ec5b38b2715d6301c3b887950bea1c644a88b650e1a2cd2603c455089e11443718b6317331dec7954b538802186c2bf82ff020609e418d84bb00360c5403c82b50c9a0474732868b16ce52cc057461b8206130c010861b15230c6ca3948c5889e3ca230dc8c505fe130c25a84010eca2a44391861b107e0c0a548cc0f02060bfc26184b508021d943908ce710f6242432f8ee11cee02347a148c5981e040c17f827508aa006c22885f50dc6339c998887b2966193242cc3031182115422885f50dc61c645b8877116761fdc386c38b0d931454c84461b8e1a2c7a17fc4c3096a10043b28f5b0976130c228845502064b8c30d83150f2a100425a87650d92) (q (ReplayFast.packedGroup 6 0x1a34773408b80fa040c26184b5004200543b2823d0212022c163835d8afe14e489b4225861208343a98b068117042403e8021002a08f40818ee70212022c081844f044a09941a5c68b1df90c263a98abe84cb040c5b38b0110ea0cf478192451d41089608484c3096a1d940818f08821301f40108015047a130c25a87650116040c00d84bb03120e7c084938900c6602403b822504ca0b367a182cb81123a52132c7bb1d1a113c00a80851db23c8499b868b2ffe1a62112c4c3096a1d9411287bb1ddd089625d801b00ee4544044902a821301f40108015047a130c25a876500ca15fc29c9151011e3eda045c07d01165e34084408b81160422102c4c3002a006c25d801f08a232a4650879083130c441898aae821301f408184c3096a04243b282650e361bfc55f8b3b06220b32084c07d0206113c228842b021212941a3823503121202084c42b0dfe04220c4cb3515f20c441068753226d042603e8abf160e2d9c1888381100a0834102835c811701f4081808b03122afa045c07d0042005411e880b0206115422786ff0d6a0b141a5407d8206130c22784bb00fa093c04580af044a1d2416583a104060c2408482290a7610042fa88f30f225dbc04d82b91b8d14ee3a98b01078e0a3458a4401815e230422a84510ea62d9458092b30dca0df6971811a821301f4184840507360e841658225011602bc08184b5002a01942bf8109080223fc05784c1003e10ec3ab81e703d2078432e9687025a0df2200c57f080a080c05784b508aa114c228920711ea100443a843b0eae2b3c5698ad51882145c3779285095a1aa440b95ff2391100605788c108021d5c56292b315a910063ab8ad30dde2b52184c3a104060b2c112808b015e01f422a8451061215fc0848901240e1d5c05788c1158a2b4c56a853b0dde4aca184c2cb044a022c03e810306110e861658225011601f408184b5002a24dc1d0806506130a3418443a188a2115403e808b015e24dc127810304fe0e8c480920705061b941d082cb044a1d2446084c3089e006c25d82c70afe1bb438f88172c8e01dc04d895117ca10045628a4f159a14ec0588c3488cf1014631430988ce3bec3dd8f108597089403e824f02060e5416583088cc711542278a408613130c22a857f045620643764225898612d411287650ed60c241ca959c861301f425a84c3044a1dac0458309051a119c0818225002a53141a5cf111df6023c734422586963c641848225011601f408184b5002a0e54233828d00ca09ac29dcac907a62b12233c83518fd0d2e03e824f0206089413f4309844a24dc03e426b9e3232ac23387e284bf113c3319056844b12d4261822504521dac00a80650206415c04d88c4844b022c057853b0d960c2426184b50eca080c03e824f02061a44112825f07460d2c135425f815e11542288901240e046c12f46cb904a209c4804691896a008400a8065047e415c1ca834a8a77130c25a876500fa093c081844f073614ecbb78663813638c41a5453b8736130c25a876500fa093c081801509765a441a596ed20ad0d2e720844f003612ec03b809b262a458c887919e8613130c25a876500fa040c00d84bb06121014631834b00ee415a1a5c40518c6390463c4309811602bc184883f061201f4127810326190c2626184b50eca390404580af00fa006c25d8901104e31f403b84c3096a1d94081826b020612d400a806520ad09ae15c905684bf0c243fe80af1182097c5948b2b15ee47f49098d7a84bf1ff45c1825f16d62c141e9896884bf1ff405788c1106235b45128b0313b247f208dcdd90dce1bbc5b2408b8236114422a807d0116481c5b6825f06262cb41858ad90206130c25a844f04d62dc437784a5126e1c7c10182250eca2d9c583962d0cc61fdc51289d90d22026cb23828d171909ae22784510e42129208dc45108aa01f4045920704be0c4c596830b15b2040c59d92c9089e11441a38bc3126d022e03e825f06262cb41cd830b15b212ec261808b0ee2093c22a844f08a22dd43c886df0bea0d2c372871316762d9c28a8f2116e211645a4828d1636046c58382252a05097e045807d049e040c26184bb04be1e441a5826a84bf040c12f826b859a2cea12fc45108aa01f49038b6d0206113c4dd84bb0986022cb488771096a14ec372871f0e421d945b38b710fee097c46086cb165a23d45ae851722e23034c84857f22660e1413546cb871664ec50e89f12c720d5c68f81cf038a299463e8aa284bf104c43d8d830af6097a29dc45108aa01f49038b6d020612ec261808b2d2214ecc6583028a77113c4dd877108aa114c46088a70fe21fcc41c8b710dde20bc8b0916f144a145c5058b5d0f8e197c3a48704869711542288cd484bf093c00d801f060632d41cd81e903c224e2045c07d0206130c25a8455089e11449028b6d01161de45ba841312be097c3b2834b07ef026c93591628697040c22787af0f46026c8cf425f80fa097c0818451089e0b3459d871f09490b3628a8f00811701f422a8451240a2db4081808b02122dc437782cd22f61c7c59d851522e50b36045807d04bf0c2c1898ad9165a08a449b408b80fa093c08184c3096a005400d84bb0eca097c185831315b22cb4146839b2ede2c6c03b9809150a018c04582ff16ea23043cc83c5058e09ae1128b06811712ec00d8077089e) (ReplayFast.packedGroup 6 0x37a4750407d81da0c0c057808b00fa040c25a8015072e0bb432f8bdb00c60194063959d302d0bb618184c1096a113c2288909107e16642c8834708fe2cccaa48b3b1662175c8b542318462198a132cb21039629e2084ca5b039e2c82076c0ed01160e4c057833100fa040c22a845108760dbc3ac8e4f1032203c3718725091903b608480ed0976006c03c81031c0903b604584bb0036042403c839302065674b23807d011604241c980af020612d400a806324ae079c1a48b97069a03b410181270fe6357c112cb5b18b62ba2084c08b072608bc0578331020612d400a840508760894b23806302120192112c44f003612ec03b8199044908be26184b50eca56743b5422581360fdc70882ec83fb4e941fb41e583fa458a084c08b0726040c00d84bb301201dcb23810301160e4c202843b2b3a01f425a9257302e0d22076c4c3096a1d94057807d02062ae455b83090a2e45c2057c08b00fa040c26184b5003612ec0c4869107260c441858301154e56743b28ab9051a0c245568f19079a1a34c0480770599022e076831100fa03b4348820901160f1c1ee8aa7155a0a34180408b80fa03b41048691015e230408486e501160794ac98a1f136a25940c4810308aa113c61a92b30156080c11783110602119c5268ced1566099478c822528aa2ae2132c0af1182130c25a844f08a61d243b286a110ce21f2117c209015e2304959820306160c441808aa7058e1d24146957f109e2ab2104c311155507961888abc81db0bfc101826502121b94045807d0206113c00a80ed157e2aac55e8c9311ae0e144188a25144e282c48881e504120f7c1ee83c7067a29ac5538aad0806351c526822f06ae0704544961d298a64b21abc455089e4d2c55a83570f9a1d2435e992d102e5874559962115110d5e28a8517156215ec55b422f803612ec14688ce8413040c77d41e582121b9403e808b01da2af455f88d715560e1464988311452263c0578103089e26ec365890112120ff45578c4f06a234a44f683f30396073c5548aad151229ac5268bab0c3e312c5ce40ed8116040c0768b71160a079459583d31df5079604580ed021209943768b390e222dac08184c3097607945b987910ef23c2a0f2c08b01da2dc405788f516b6145c0818f0081db1bb413281090dca022c081845508a20e3c1ae887b0afe324cb968a1d144a28a44ba92fb12ae263c076826d06ae091c124822f03ca23d45088f01240e186a0f2c24905fe0994084808b00fa082438881e516062dbc1038ad3051a2c5c1e383ac845f115422889010e0a1c449038ae281db0424372808b04ca1bb41ae857f19265cb4514898f071e01f4076851d0dfe08ba382cb2916060f4c6ae46ff82121b941c7808b04ca1bb41ae857f19265cb4512895704da14740768a1d25f621ec03e88f50b2a08261ab824308a22cf410488da845f21ec22a8451120216543948af9163e481c117451d82121b9404582650dda0d742bf8c932e5a28944ab838f14b21c4428e8a6081db0424081808b04ca1bb41ae857f192621ec48488ff104e10240768d5f14bd03b6372972d144a255c1c78103089e26ec25d839d18c609b4121837b01da591a2bfc10904ca1bb41ae838f0dca2c1c59d98c10e2228945b689570a390d7637288c1015e2c1c59d87fb0e222db412492ba867f07a490e42ff84ca0424372808b00fa040c17f8abf160e2dc43768b3b0e222db412498bf12a6256c4b28a292b2623046738d83088207a466998c314c90bfe08486e5011601f40578c93118215fc05788c105fe0424372808b00fa040c19f8abd2566564c1ef83c707fa289450f8a6b155a282c4b284030f9a5b2c6a385150a2e29345588ab70162161c559433f8116324c17f826502121bb41ae8381015e23043728b390e222dac124826712a6256c4b28a0f067e1f1c1ee83c70ef62b5458c828d15dd0d7605788c10dca31ca17fc6ff02061d2404d807d0212022c372835d05fe088a37fc1031ba50d761ae86ed82061b9e22784512515120677f84931e010bfe17f848119260f7c2bfcaab18e62c12240cabf160e2dc43fd8c7285ff04d4460886f1b060bfc4668481160d0d761ae807d0042005411b829d04ca19d4081844f1dfa134c15c8e67085700aca85435d82063b9a132c07d0206008400a823d1dce130c25a876502063c240818efb098612d43b2807d06ba00549c4822504c90d760108015047a130c25a876506b90426045807d0206130c25a8021002a10ac3b28127047a3bcc29c810900c64e22084c1090206022c03e842b024e113c8b08021002a08f477984c3096a1d948bc868b0a720a7409a857f1f8a099477d410980fa0422215c07d021210aa348c07d06222afa180c31106022aa2346c31114d515fe26a802b00be24644cb8b53179112061e284ad1c9510ae2158103011601f4240845508a21b7c36d93dd0206591a1fec3fd157d14ee6478abb0e122daa215c44f002a10aca628444891b01f408184819b962de4783442b80fa4d221d0c455089e10aa045c3a1011510ae35d924d0d69100623f8f00874301f4081818925920bfc41f8109862208d2045c08b101620940818455089e114c4dd87f107425e1c35a820302110e86081808b1016209422a8453089e26ec3f8883f091a0c0a084c4b509861dac045880b08aa113c7b4807d0206))) (q (ReplayFast.packedGroup 6 0x4fe1018455089e374435d8dd7041a3862085c07d01160984188810711f601a419b89ef024e21ec085813e824f1154229853b024e20a417f8811252104fe03e88fb00d22d4c4f7833710f612d47798c3b1ba22dcc10282ff107a1de48bd92411ffa01f46e882051cae23ec034801b0976011c4d491ef214a2e3c6c792391b7d042e18882610e121fe47798c3b1ba20bfc9fc883c820f022c188807d136604fc0858709071e1fe410482251ae201f40458311089e26cc09f810b0412041c17f82250ff2115410197192daa0c441368b63041a2c0a083c08b02161fe403e8311089e26cc09f8209044a1bd45128a0b0e12115408385170f9a1d2417d820322d204fc03e808b02161c2418889b3041208943fc81070a2e09841c799090ee2115422887250dc6090c95d42fb86221c243fc8c72820f022c08587f900fa0c4422789b3027e082411286f5144a282c4ab8a1d25f60e3c384826108aa2d8408382fb06060c6c5ac82490ef2099c45e87c6863711542298451105235ac90287f108fe2ba442483fe8607130c25d87710f221f2c388847e85f7115422984512bc61c943f8884910ba252c5898ae907f65ca490241078116042c3fc807d062226cc09f8209044a1bd450f8965144a255c1c782610a5611542288811102a2d5c3928aff041a2fbc1a182fb14be041c5748a7d080a48140f188211a8d089646588e316c108263fc870904c223bc4de8dd110f6204440a8c3b11c62d5c57f820d1de65f5c112410b827e022c18889b304c214ac03e801b16b6145c08588ef081226f4b0b8dd11022205461d812716ca2c141068ef322665f5c9988aef204e01bc54f97372f51042e09f8b5b0a2e022c18889b304c201f422a845316e6234443d820910520bfc372810b050248b439542ff88aa114410286da821712440458311089e26cc09f8b5b16e6234443d807d04c2145c1048829186214ac25a8455002a114c00f86e50e222d9414087f11116205461d8b05041a44cc8a8914b228210e421780470eaa14cc8778fb515aa41fc0e38d8f01ae567c54f810b03610a0622a8451109221741ff8b1915de0fecc91420996e6113c4d9807d098612d422a84bb0f2214ec5b5877922e6391c8ec91a118621ca439291dd0922204402386bd24823faa09fc08b062226cc03e845508a6209447c880913de21ec6e887f10dca217409f820911a2145c5b7824905022cf42c0859916aa299c0e887ec850312ec261879101160c443738f450f3e342c7a142098976130c18889b31012374447c89ef027e1e44412845508a61fc442e884916c22d6458987790656082438d847f1e8908265ac89ef04c21c9c5ab8581100627cc28d8b4c827f01a443d852b08a24a9c38a826f11a204fc599408b8116082446084c300422a4414042878efa2352140c39b1be50826045820915820a0455b8409118201f44718abd073e20246e8869313650a0603e820915820314544925b156a0394204808b1182585c3048281046a1b942ca8593149a2af41c889be850301f41048ac10812022c460961710ae01a455884590c9e4b0c55c420981162304034807d08a2234455b88cb157a27bc2be8593156a2ac428a84591e5e2ae423a870f1575022e03e887b11de23ec47c82810dca022c5608ab7157a145c45a8a2713be08240de864b045f08bc3078a88841301f443d88fb0502022c55b86e50a2e23bc56084c3097608243c88abb0ef23d12104c87b11f62adc47c8abd116a2894505851711de2b0422a845104120bcc3e587710efa4814554420990f623ec55b851711de2b0422a84510412481455483010efa45ca104c87b11f62adc47c8abd116a2894505851711de14ac26180150976007c3b88e4f0f2e1f2c1858aa71a4634941ce8209149a035c0e880b120ed022e03e887b11f623e41cd828705fe094c06587191c9e10ec00d84bb011601dcaee81dd192a168a045c39b096a0054045827e85ff21ec143807d11de14ac26184b50042005425d879105fe10c4181895f2c8e018c0b08c8a860712ec00d80772bba077464a961a85ff21ec14382ff0736006c25d90a508750bfe43d8287096a0054326806505723082176cb5716b62bfc3fb8c96850f12d400a801b097610e418d82ec850301f443d88fb11f223bc25a8015003612ec1408439085e0a1c69682ed86320d4a143c45108aa081436d8ac1156e14ec55d87790a2e4762140c07d10f623e447782ed086e08d42288455040a1b6c43d828702360a0417f916f2ebe475a17fd3eb2b1645e2140c07d0e920a046088c3085030ddc70a8e3f0502023c9268dd4850f01f422a844f08a6204435a86bb1106625c6188377050d0bb6228845500fa23bc10286db11f2113c22982ed0a76046c1cd88110d6a0e8435d888301d25b341b4843a85db006c25d89a7214a10ec1cd823484db0e3c12486f7146a09b2117c6090c16325455a4103889e11442528dec81db026c16640af86963c22045d6ed2c8d01f60768303015e040c03e8909107e372c200407d81da0c0c057808b020601f44808399107e08bc1028f012b163c2203ec4b5015e040c07683030cbe2f6c176959f0156005477d865900fa12b417f94c51e110c266718ed085ff0c0c4608f0310ea2cb45328b1b039e0fbc6cd42ed81da0c0c32986590cbe02bc081844f0dda3bf47688f031e0a) (q (ReplayFast.packedGroup 6 0x37c03e808b1682204c2fd8dd1112e2d846468101087e0e7c102c8cb16b507a60ec80b301be01f404584b5003612ec46088ef11f623e45b08b4116b65bdc409810b01922bfc0558a5f07065a5c3fd8a1d143e4bec4b2834103d22c4c42e962b140a567c32641e990a60f0c4a589b1159d076605980df00fa022c434844f0882230447788fb11f22d845a08b5b2dee204c08580c915fe02ac52f83832d2e1fec50e8a1f144e325c97d896512220d0407f81c1153259acc048b1306ce0e6c42983fb07862adc450820d04161dd41af8c3106223c2437395511df9043e28b90f68203130c26084b508aa12ec1b98403080e4624be540b38166043c71440b380fa037c080801b09762174b0e80b2821f037c03e808b0412043c1ce977d1a46076446088ef11f2032428b8301040a2d2a064c0c903d108165598afb15ca647c5a341d9821e01f406f810101161304b9b92e108061024be585fb1696145c0ec410f81be040408781e70881043e06f8101021e079e6c7864c821f01f406f81010412079c22a8453187e10ec692836706be30c41638c3b0fe22174442817b0156043a0f3c01b0202037c03e820511de26f438184408203037c03e84b5002a01940f380ab248a567c08096f724aa204c1039041044a043c102422581be005425a80650413130c010839b1a5a348c6f3420791de4a22102ca670a2e081a087c07d11a221ec47c88d10a2e081451e8a090412043c5138911044a2ab41179702844b145c468845508a20c4438487cb0ee21de43be822503a2279a112d0f701fe0c5c528420994c6081e0e88ed8840b288449a810f14c6074407f410fad2e5cac5554101802a12d403280df00fa022c0808205118223e45a3851703b2101c0878d2d147a2acc510972a83b3227431884c1097607620f3c63101be022c03e84c109764b2c0f48afb0202227410288c111f22d1c28b9697143a4bec08781d9952e18ac0e3860f222d043eb358b0f2e0618243058c95167d040606f807d01162d2c477887b191a238c6c08b4681bf01f404584b5002a079c0f181d90202495c99b816103d22d0452d810f25962bec1c18a9701be2d04260844f09762274315860f1e2a081446089c70a2e466c8e390d90fde426a0f4c8130215040603e81d903c6079c0de808b03d22d0452f8a992dee204c2fd810b01be2bfc055832907060404498893b1452082444a885d10ae2c4c5b083fb103e081c121896e8413230447c969716b5081e03e808b1682204c25d801b00ee007c43d889511961f843f48b5b073e15dc07d9647085a0dea0f4c1d9021e07a4102c8d110f507a625d801b00ee10e4b23413f952e145c468860f10f63f948298439010245b2087c08b00fa043c19896f7102a37445a5410f80fa07640f181bd0116043c46088ef11f22c2409f85f716e5043e03e808b021e2bec58488571afd043e43d81d903c606f403e808b0a2e238c087893b027e215c6bf8a5b152e037c1c18d66827f2d2c5528a671026042c06f83832551043e0ec81e7037a022c03e84c10976278c087862b16962dcc552857716aa183479f410f90ae1024b0b8d7f0c122d1c32488090b962252085c44f08a617ec2ac4107803612ec059c0770c99022e045852b00fa130425a8455002a114c00f8311020e23ec03483370216043c41288090b2e1fc42c9857d10ba04fc06b80b303be018c09881e9015a463c72f41e984c2008400a801b003e338453d8a710dd22924387838119222e4a0efc07d11f6079c2fc89f7191a05ea09fc8fb098612d4965971907b24bd422689f6816701f4045810711f601a408586e5021e165c2c980b3062209a44ac89110afa14ac00a801f01ae294c57c8afd071a145437386131dde49dc0e489f714e102ce188826912a625941c08807040e0d0c52c80b30a66145452485f91e79043e08586e501160c4403e810711f601a419b813f021e077c5828381040a081c53181e925c1081e5f7960304d1081622a845106de0fb42028e4f080e102457786e3153e091c143806f2f26099a0efc10f01160c4403e810711f601a419b852b08aa006c25d8451102a37440ed836f080a4294727840715de1b8c54f828700de3a5a0edd2cb11f6005400f9481247207a4069410f80fa022c083831111f601a419b810b0dca04fc43d852b071e1fe446581db03be205496597190726374462490df1a0e090c1248405107a520491c8829021d077e47d8b090812585c062925b0c1208120edc07d020e23ec43d88cb01160c44034833702161b9409f8261098612d422a845103b620443928207053a1da44fb81df240e2a1c1ed8a2c840f1b9447d8261040e10244de961724b65f5c30487f92c5a312486f8a1d15ce0d6c93d8a0c840f21ec56d962d1892287c1038d0683b723ec43d88cb0ff201a419b813f1ba258b462481db143e341c56d820792ca101418b8bef067e299a0edcdd11196115422990df145a09241e1883d163a20a442e87f0827f23ec43d8455089e080cb8c813f03b6204435e8dd10ec2375c1038d1a827f080c22a844f160a08341038b6515aa2044ae6410b81160c4403e810711f601a419b887b04c227bc093810b04065c6409f881103b62c141068b6483b7080cb8c88fb10f60e3c46581db0812585c062925b0c1208141068a9b0b1e2d3a102ca8f0b1e2bf20edc1db1bad) (ReplayFast.packedGroup 6 0x23ac5928b2b16422c9c57b85170df60e146bd9909143a289c3b8927b13be042c304864b037a09f4326410b88a6114445f960506e22a4c2b9973316450406045807d02f6040409f40d1811601f44a48c30815b022c03e80e910f625240568991186102b6074887b0116076406880ad00fa26440e6810b03ca215c4758dd11aa6486459587f3102a2c8457b81c9015602c46ac8a5683cb008426180e910f6022c0ec8b25039a042c14d8517015a04d422784bb120e07940c4824f0bea0e8c3c8825f07f245620f2c29d089e11440f281fd22ba2c440f341d980fa076404580e910f62524227820b18620c4c0f4810b80fa02b400d84bb0215082e2278209862626ea102c07d1022202440a8b01160a0c4c68f41e983fa591a0f3cfbf22ce40cc015805f11c220fc8b741d9811603a443d894900fa130c2278021062626ec61881e7102a07620f3c313011603a443d894900fa113c4dd8efb186203440de80ad0042005463a81e910123134651823f03ce2b1a0f4c313011621ec4a4807d089e26ec77d8c751862008400a89071ba2204411f81dd03ce2b440ef83f31a3d079e1e7826b0eaa2c020efcac72cd62a2a0eecb05079e2b520edc7f915f504ae1fa83ef1639042e42e961d0255033e067810a81670fd450e8a2925f6263c4518429061a02ca0e6c1cd00fa130c01081d999460a620e6c08b159201f40108015102220544448b2715ee08fc1358fb11956083c1538fae81d3022c074813f8e2e2c944718b2a81d32304045807d10124a240bd40d1827e0344045807d01d237440bdc5d90a6e2c92074c44f1376185c6ff8e3b08423432068c13f00fa115422980d1066603a2068c0d1089e26ec30b89d281a3022c43d8949015a04fc0bd8177023201f426184550042114c6e887f110920a6c045845508a203445978b0b07f60ec44bb8a3b114206fe3b88779240a2ca20bdc08b164a0c4c5ed40e990ba03a43f840cd8c123254066412f905a238c097413f815a022c03e87f31022202440a86f1037e04fc460888902f602ac0e481d316ae2bfc1768203041e0b1c56741c9964e2bdc64b8203041e0b1c56441bf81162cac0e98b5a827f022c43d86f111c62c9420f84211df502b604580ad03e6303c378412f81163364592410f904a209c25540df851a2b32056c4c1003e02b409680df0326591a06fc0ad003e01f426094e52f32022c22a801508a603a43f88813102a03640a58a7514fa03460e98313021d02b604580ad1f1a29d453e81d30de102b662980ac819b2c8c3058b2e816708bc56040ad80fa022c0f7951314ea29cc189808b14ea01f477d83bb0222045460e8a708117130c0108c3901be12d400a80b300c601f404588fb11221102045c0df096a0054059806300fa113c045843b088204bc1af8c3117b60bd437883f90609022e06f84b5002a02cc031808b00fa006c25d80d1168229e412681bf1696145c78880ad03ba326403b813e815b005400f80d3259602b4066815d1f0106fe05980d1049a022c53c80df00fa006c4779617087a4ebcaee8197039a31da068c01b0976072417b81bf039201f405981cd002a007c06881eb2a0a064c82093b10a96066419884bb003601e403e92190fc242da0e6c015003e4f620e4c0df096a005405985da837f037c25a80150166018cb23844f08a601f4409855900fa204c06f84b5002a02cc03184c308aa12ec4c881bf00d210f404d8367231106fe4c884c108aa113c22988852a1e1fc41fc8220825f0d9c1b9843a81bf037c21c84b5002a02cc03181e705e601f406f88fb136610e447784b5002a02cc031808b0982006c25d812f14fa2d04567881300ba07340e481bf14be076c54c41cd88aa114c7cf8dc307921fc442e8b12825f0bcc03e80df11f626cc21c84b5002a02cc03181cd14da145c78881df025e0ac40ec41df811602cc53c80df087201f447d88ef0982006c25d81d1038e292453481db8af21894502895483b33804618911a839b130425a84bb003e073409785171e220f84700943b0a8a5f32097c5171f45037e06f887b03b604bc4688204825f076c06f82f300d20cdc03e812f102621ec05984c108aa114c00f88250b1a1fc442e813111a2005425a80b300c629f423f81d883b7037c1798069066e01f409788131ba221ec25a80150166018c260845508a6007c5b08a8711c6145c5b988250fe2217409881d99cde4e8c760412f81be0bcc034833710f6022c03e8b4111a2238c5a58b47020320246e840df896a00540598063011601f400d801f0202037c5a58a79081226f4b0b88cd03b64cc406c8afb208225b45878651078a19e206fc10105e601a419b80b300fa130c25a844f08a617cc40985591ba238742c3971901be2cf2080c87b119601f40978101112d04be25a80150166018c045807d098217cc5a38a79073e164c32d8b31025e26da080c2f300d20cdc045807d098612d422a84bb020217cc423918882030bcc0348337096a00540598063011601f4260801f02022d1c53c85971102034c098896c820301a4059807d098612d422784530b12204c2ac85871c3a2ce4b8c844d16a5037e5a9844d112d02ce03e84c1002a007c06f81d905e607a40348337016617e44fb81df191a04040bb948125c2035c5d7885d2f961984103c1a90c9902ce0ec82f303d201a419b887b0166)))) (q (q (ReplayFast.packedGroup 6 0x12d400a80ad00c65df40458c0f00ca64f40678b2501de295c5908aaf165e2c2c1c680cd147a288449a8cbd01fe2cac068c0ab172d032600a80ad298a0344304808b019201f400a84b5015a01940318103165e05ec59588571aa6209c57b8b25112e352c44c88c1115a2c843ef9697143a2894513851713e249ec50589df0c96191c60781c70baa173454986231646146c5068561008a041c2cd8b2716561bec3e68a93148e113c00d84bb0922037427a87c9134211ec360973115c231f466d41078116062463e844281bb1f2c8d082f3010a026c74640d18116032403e8015096a02b40318103165e05ec595885715ee114c22880d1112e352c4608b21020e5a5c5198573144e160c06e8911181e587c52b41078116032400a84b5015a019403e806302062cbc42b8d53164e05ec59580d1112e1bec592851711321f7c6a58b211182209c57b8b23020e28745128a2724f6282c488810b2e661dc454987cb0312110c63e8c0f1aae295a068c08b01922bdc03e8015096a02b40328103165e05ec595838510ae354c5938b250e92145c09f887b0df664ec0688a2506d2282c45f87710f8905ee42b8809294d040e04580c9113a05ec43d8907011620fc081410780fa225c460808b11322024b4b8b2a819b214c1fd889d2e02228c0668a9281df022c592807d002a12d4056806500c6130c260844f003612ec42e966b051a354c03b8a9315c22c9c0e3806f1d0205842568b2f0c564d94a62860f2086418434590288193032457f810710f607341bf807d0626076458983ef07763c6478887b3189e2d6c40488eb113203bc5b041d9820e21ec0e6807d002a12d4056806301162174b359371153207140ec410780fa0054056844f1182225c080957d0411032647481d300fa005425a80ad00c621ec0e680c910ae2264083837f03b207941dd81e883cb01f400a84b5015a0194031887b039a215c44c87f31aa6352c47581d306262c645878b150a2e32f437d8d1f144e64241f889df0ee22b7c32586092959076603e8015096a02b403280630986006c25d84ad2cd60a34189959f02c201dc9b282b520e243ac19e8ca6820f01f410283f307de2a3cb358af48193076403e80c9020e2174095884903a6079c189837f0256074c22a845103d210a41dd8987163a4bec0f288a083cf294c0e483132e11076603e80c9020e2174095884903a607a40ec8a5315ba07241c492fd05f90766095837f0776076497e81e683d3145c78841e7963a252c56f41d9884a0bf456e83bb15bd052e21482fd07ea2bca083c87b039a041a064c87b039a03240a541cd802a02b4227957d04120342064c07d096a00540568063019221ec0e9808b08aa1144424885d0256241c0ec837f039a0c4c58e8429130e4bec4a588a115be07963b88779240a2c5a0ecc1d315f62c241898177147a290c4e1898f08520d54b54858515f907361dd8f110b3211fa0a5c87b020f022c9b840ef9092052a06fc3d106a102b605682f3011601f426089b3020221ec06880df26e2212442e80ef039a2c945b08b13153204ac0a581c515fe041c1df81d914f9073628b81cc83b35f2cbbe81f0839b007c260807d015a0bcc4d9810110f6022c06880df26e2217407781330976006c03b8907107e07347c697cb14d207640e28a7483b3113c228910922263e8cc7b8510839b022c0f781f1022235620e4cb0902ef1154228894b11422b743b88779240a2c0a077c0ad05e626cc080887b0116037c03e80d126e2212442e80ef0a2e01f4045890710121154227883f05fe1ad43868f4081df01f417989b3020221ec0458907129203445928b61162604ac077814b15fe2e5c0558107077e29f4bbe8d9b14bd041e788810706a1052e1dd89ed1e22041e78c89870f425c2a077c08b164a0bcc4d9807d003612ec0de8c0f03960e940758a7d27ee5df433c83bb15fd037e05682f31366040443d808b00fa006c25d88eb1ba2204440a81c901be2d6c57f8b57071635ec50e8a1f145227c44b2898f23f627b45678b13051a01e41928ae905fa5cc40de8c0f16b22f7c65640df839201f405682f31366374440a8811020221ec0688857243223ac0e980ef02ee2d1c57d8b430a2e347c78883f107de0f3c57280df161d03be03e80ad05e626cc6e88811020221ec0688857243223ac00d84bb00ee041c45688b10c9a130425d862705e626cc045845508a207c42c180ef08fe48f436d811b1e81041e0e481d3029612ec05682f31366040443d808b1292041c0f881111ab2103ca5582d724760c9412995ec829712ec00d8077039201f405682f31366374440a8811020221ec04580d110ae486447584c1002a007c06c81ef025a052c33c84ad1d6e2a0c53f8a730756347a0bbc1c903a601f405682f31366374440a88110fe6040443d80d110ae486447580150036007c20a8177117e1dc499881cd01b207640a586790ede2a0c53f8a710676145cc9441d980fa215c20a88bf05e626cc04584bb03e60b5c91d8bdf0649073664a864d03ae167a0bbc1c900fa02b417989b31ba22054408810110f6034442b921911d6188c0e681d9040e05da0ecc015003e075c0cb8f96839b182400a801f01b207340a5819712d907365418a7f14f60e2c37d8d1f06b226fa0e4c07d015a0bcc4d98dd1102a20443f9810110f6022c06888572432) (q (ReplayFast.packedGroup 6 0x32c58c885d0fe220ac1b38e171c722d44b8b847505662ce48db8dca81970fd442988a11486263c075838707122af4531993d2efa2b5454183bd1aa9032605980ad00fa23b447b88c108aa11440648b7316d60c4c1fa82ff0dca032c424885d05022c6428a80dd16722c1438c8abd070e0334075c42308520efc0e78a832efa298a065c0ad00fa23dc0648b6b1052115422980cb160a0cc440a87f0819702b403e88f701922dac41480b3062623b45b988c108aa114c19c80dd16320ccc61887f110222d94065828d03ba358c56a40cb819202b403e88f710222d94059831316d623b45b9808b098612ec3cb8aef01961df461d8325157a083489c40dd87ea115422889ed10a603364c392fb2e262284c908aee819302cc056807d11da230406480dd019a03ac07f8103020e2c2455583f502122c04b978d1f143a072c0e292fb14e22a3c0e4966b10a62bd2084c0b3015a01f44768b0907ea291441488c108aa113c229845110221c4457c89b30a2a30c43f88f111e5e3c847a1865f0cb2194c42484d31db23cf479f97db3231041e414810301fe02cc1c5807d1182115422784530ff6564c514898f13da041c40889b318621fc435e885d040635c455641079182564c50f8965020603ac07f80b3015a01f447b808b096a113c0108015047a1cac248810700ca0c9c29c92b32d9644c47d783cf07a25ebc53685f92269041e07f80b31182564c514898f13da28944ab87fb0716041c1468aad162a08346b841078042005441480b3015a01f447688c10116130c25a8455089e12ec2288797064a052c37189bb038a090c61893890536018cb358a8915360834133410381d603fc05980ad00fa23b446084c30976032c38c87130ee21e5c083838b02061fecac99909143e14544b28b3523f62b2a083c0b30716230414683151df60404081cb0115f21fdc364410187161fec1dd99090a2a2c3207fc313016503ae0598313015a01f447680b31052205422a845306621fc442e812b071623040688a1d14524bec4c784291052205422a845306621fc442e812b109211440e581cf038a03acbbe8a6712962284c908a5081d721245438a4914d2252c1cb80eb244629ba077c1390b162922074c08b00fa0994bbe810881a302cc067c38b019d033606480b3071602b403e88ed11822dbc18983f5019a2c0c0688a150851037606480b3071602b403e88ed11820bfc5b7831307ea033458180cf1452263c21480d18396073c540977d14c1033e4608836819b0e2cac98c4f14520f441dd898f15022c5c214966b038a2a72064c0ad00fa23b4372870705fe2162059c0ad00fa23dc0458b2b01661b9437787091bc502ce04588c100fa02b44768b2f016623dc59580cd08aa114c06787f110ba2c2c0648a3d1442221426084b5002a007cac98af7116a2c8409c806314ea04c432f8f8c819f022c056807d11da2cbc47b8b2b1182204c408881516422c9c57b8d7b143a28944f892fb13b2032458580cf16525cc4570828d1592083c90640cf9182022c056807d11ee2cac40a8af710222c9c6bd8a1f12ca204c59080b311da2cbc0668c31089e0bfc0678c3b155e619c1068bef0b2a295a067c07d015a23b417f808b11822cbc47b8b2b102a2bdc4088b271af6287497d80c916160e1437d881316421fcc05980cd1862130c25a844f002a12ec06587190ee21e5c58f828d0a2a11640328ac91f0a6422066c33106662bdc58583850ff6032451e8a210dea20c437286ef1bc5032642983fb08aa11444a588a1037e2b82059c08b015a01f44768b2f098612ec414969116521de46db40ad80fa02b4066887b110a222c064808b01662c9422a844f002a114c4a485170fe2389419b82f31322026c99b8de1010a37fa066c8c100d203240808e410f720cda064c0b3015a022c03e84c3096a115425d8749111a221c43d8069025e043c59591891b7a0ccc19b932903123c4496d87211c0e2c9c58f875d1afe0752059c0b3019210744d98100819302cc46080690192108419b81008193032405988c100d20404056807d0bf6130419b8dff2c6228bc78840c98166230403484b5002a018c064897b066d032603e80ad098212d42ff8813019a022c0598dd1095616440f98ed2816702b403e845508a621ec4458885019202cc3f840cd8396074c53e40c9862626ca059c08b129221ea056c08b00fa12d400a80ad00c601940648331102a5df4067993d1ba2303c074887b019a0734651812b0166299c5a58ac107120c342148d9b131602ac5108b97197a2dca059c0cd01920cc403e88151ba2005425a80ad00ca018c074887b039a328c09582312efa022c607993d0166297c55b8b1316ae0c3406e8d21182902ce03e8015096a02b4032806301922054074887b019a073444c884906623744651812b04625df40458c0f327a033c077838901a202cc5878b43156626e406e40ef94aa293418683870852261c97d97012e06292c304860b192a2972068c07d002a12d4056806500c6032440a80e910f603340e6889910920cc46e88ca302565df40458c0f327a0e240598cbd01de0c3406e8d9b01a22c62077c0e910f601f406484b5002a02b4032993d157a20fc11a40dd8712114c228830d0852366c4c58987015624d497d8c1d172e184cb81836513822d42066c0e900fa032419888151ba2) (ReplayFast.packedGroup 6 0xfcc35f413f827e3a020e2c875055a07120e3c13f037d071628b91c0837f3a040448ed08373098400141a9acf2117c44292d50bfd031e1a796fb018e15242d241898a6617820bdd931053104fe990813e82ef1384c69413f82ee1384c69813e82ef04fc76a8c1f0135052e2d486330bc904fe76887af1dc504e6170850900f64cc400c96ad0e860a6c02491f903460a241928863035257dc33b412f8a1248ea095c2c11771049e39e8bf0823716a431988de81df005439b84e724561424bd180ef188a1b3462e94bf3292327a087c0152d39042e41498848213132c2678fa4820f556467a41038a8e5a02080c23b1fba19c439240ff82ba0902077c0150e6e14242718c8329a5033e2d280cf0b4503ae6098ee281d314140d140e58f1a52b206fc73d0535037612987132539035e00a8bf681a313145e040cf902e4eb205fc143183502e600a80a1006604b4ac081b9281e5182000c0bf000202e2066c5bd2eb5032e1ca822b2f1103264728d76818b005412b825d004502ce00a93c731f222ea058d67d253a2de2056c02718da017a04ec0832061022e1568bf480fb20ac4c6406f86ca4e2a034d5af1dc1018e5f98feb013a3f7a010c59501ad007e0448e8a80373cdc2498f42802b006c00a86e500c601a443d808b00fa115422887bf19d20cdc6e8812710220df200dc0150dca018c03480ad00fa20242c98dbd25f237445a9823505fe1bcc59b401580c601a4056808b003e0054593801b0b122c8422c8c248037022c059801515ee0ca400f8b2700c601a443d80ad00fa130c25d8ce91656215c062881d070a03245498b2108b22c7c2bd8b2301ca26fc304962d259e22ec50e83ed082636b4968896f15c21c641238aae802b007c059806300d221ec056807d11ca0c4c19b80b110ae03146e880c910122d1c5828b65153e1164194837f038a0fcc59c857b16a2208c07280cb019a2dac0688aef002a006c107806f15a900565828021002a08fc037c28d16320eec18a8efa803701f40318069066e37444048b6508b212ec00d80ad018a01dc03789a9019d0346125877b12e1033e5b2807d10ae018c25a801508260c5445c806515aa525c3aa8fb680df01f405680c500c601a419b8dd110122a7c25d801b00ee4094875806f15de104c70140cd88aa114466e40cb80c621ec472807d015a02cc00f80b1018a01a418983371ba2202454f8b65160a12ec00d8077011611542288c3b157a08347798725240e2bbc192806f204902c6031887b11a601a4056808b19d216242b2401f8166018c034887b015a022c03e84c308aa005422984bb003e114440880cb066e374467488250b12165c95387f101ae1e4442e80cd11a62c245a58a67163a02c41dd8ea2819b005400f80d7165e2bdc5908a57165202c43bc8eb2819701f4408808b08aa113c0c4831306162b2411495cc8193018c0568bad00f902ce03e881506623744031806910f602b4045845119d216242be85930166234c1378b55167a4a9c28a8b6f08ea3cba059c0ad00c61624034808b08a22c845918b1f0a2a11647978b2708ea4a9c594406380fa02b447b80c9019a205406880ff066202cc065838b0976130c47686c10f22230422a8447002a114c03183f5019e10a40e581cf01de03a43fc8831143a289497d8a0b0ef2228445299090f8e212442988510a1a143c04687f11266376c3a488992b3237da068c6c108aa113c3728c8f023608ac35d40cf9316288405980cf0195018e06680b301960e2c056807d11da2304189806301a228a44c784290396073c543977d14cd034606580c90dde0342031c07d019a205419880b3015a23b425a8455002a114c1f983f102562a94579885d2cd60a343f88063150e2b6c02e83d51b91033606580c9016602b403e88ed1182033458486ef0626564c514898f13da2c7406e83f3154a59ac54381cb01bd0376ac98a29131e27b458e838b189e10a41e881c5150e59ac55240cd81660c4c05983f50196032446080cd01ba1c7406587fb01660fd41c5807d015a12ec26188ed01921b043c888c1096a00543bc86ef32122284ac98c4f0fa6287451483d1136627c44c786c70852092412581cf038a02340758063149229ac5348a6f1bb631f2075c0b3079e032c46080c90dde02b403e81df01d604042ca8a5481d759ac1468a8c81bb02cc065838b019202b403e88ed11822bd437780dd03921f3c4188a29131e10a40e581c514e259ac54740dd871628f45218a21131e20c421487f9039e2bec2c58a52819b02cc1fa80cb01921b04056807d11ee230442980dd019a05da06ec38b08aa113c1dd89ed189e262c372811b12ce204435d82032e3503361c58a3d148628844c789ed0852073c3778a531062162c0ed40cb819202cc056807d11da23dc4608b7306261de41fa80cb160a033458c88532e1a27b2066c0b3015a01f447b80cb160a0dfc4768b7307ea03243bc83130976130c360879111821154229801b06662174066828d00f22bbc12580dd0fe2204408d8b651a3a5cc44fc898f12c610a404382ce81bb113c228882b1c2e38cc71c8b5108ea0ad415b97d51bb5033642e8333160a0dfc1fa88c108aa114c0ee8ad50846262c4b391fb16ca204471187f0819702b403e88ed11ee2dcc064877901660c4c25d84c30d821e44460808b08aa114c2288331102a))) (q (ReplayFast.packedGroup 6 0x21476c4249812a084627382bd020a058403341af8d3245aa082c4e7050d0256035864d012a49f4a378f20812b025473740c18142057c08882b727be5ed40099504812b06bcbf581bd24fa3c4479e8eef0556025475481110132579c0af8f3f313e0da47a3409988e609ba04ac2ab0056057402f891b246624644948917133e24744a7806b0dca26a424882f3008613dc2398533067a1cc405e80010cea002404a809904220984949838d30be0924082853108fa24c419f80c0835f01ac32683a7035e5d1479041af841249f478883ef1b9e0d6423981ae87df13547548eef1b4a3cfc155951706b23b021eac4d92e7d0c7e284969129ad09be16b82b704de64fc25681a30b660c7ca5241d98052009c83f41af89c61cdca9881af05ae0f5415b86a10d2a035cb0c993f03b20b5c18fd04101ba0c7a1f6c1fb057658343b343e582923e521efc4e3069e206c447860487bb05a427180668523489c14843d989c60af4ade8013024d0be60c282f887ab12f4b4984e30e6e07a43ca968b2ad10f4e32d98872a2204442a5888d32210f46050815f2a090f3e0ae96d2879b068450c43c984a609fa1e2c3a90ac50efe00995bc87774b7c09f43ad935246721d5d47529610e96b9085c90fba1aea1d1c39d278d0e86abd81ce84c75464a33418f831e3c42054c0a91e81063e121818f21ed02a678082631ddd008e011852701510c06180811e873b0dbc94e92d0873731c40a387d0872f0ac41548efa872b051c63843918e764b521c7c8852a910e2e4598a3887134f7499784390cbe2524c64827726290e1e2d79830870b13242658fd684cb1cec13243818946438a1bfc13d0b5e21fa1bed57908d10de62849331265e00640258193033a0bba1bbc4e30e6e0b5c15b95312e7a5864c558811318a08040ec437389be223432e97c52076150c3b542c789c6152c3c382c686d3197caeb41d985ae64fc0ec918a86bf0b5c15b93df327e0c8cc62842d087248ec3c9850510c622ea1aec8a91106609a1adc097028202f21acc2f31366196c2718163299a54c21abc4a30b4901e615b807886ab10bcc2643538872197cc364079af3662c416a801900f201d4bbd81932a250936126956486a31f74b304001867a055c000434d85c2042ca6b434bb08a27a21a1c115021a14621a0c55b227d0cfe0ae9892867752344394333a91a11a2198d51b14450cae0b0946c8653225c615431b929e000a18ac57328710c4e31f86331e1a1574782430d8e860772185c34f18dd0c1628281e90e8605ea181d57d00260b0c0934301875264fa17fd3211d0d0bf616b8743121d0bee32f850927ba58d4af696b685ef190406142ed8fde5edcb6b42cf8fde3bea163d597051b07b4982817085130af439e897331b90a1e15e873d12e62fc2140c161267109be16b993f095a1e4a136d3951d2d09ae9e995be84d30294a0542678aba3a4212ec50504b909962e081ce84bf124c744425d8b821d040e742578fba1524b30424dad160752123c659048d092e8e2968b2ba103be39b80ef0a125a42123c88d20764712121c12f1e1a107c77d41b186f20dcc0d898428483223cc8641db87260d22084c50503b6042211ec009282908d628296932665076628281df021107360aa8c9a827f139c39e82bd0ed104be20d98d882131414b489225039d03ae14f833d10e20faa070c155027a3aea061ced7039a020c74080eb0212030c26e98d2818703ac09f80c3272a3b3a061c13f1db603ac99880190a120b8403d80c31dc24f7411a8edf039a1a04b56812f267a3b4c17786df253a057443a812326e630ca061c0e1027e08d476f849701d6073404184cf021213ac74087372a56137c3a493ef041a4f749988ecf253a003c06187650bda076211acd8b027e03ac070861702721932075c13f01d60384326423183be172200ac0150e1508be00a8c18845300542f54225802a5182110c0151741085e00a8b7a81e70054079420f802a2f82106c0152455082e00a98de84130054bd14207802a2ed2102c015130107f600a94f283d300549b341e7802a48820f2c0152645077e00a963c83bb0054b0a41db802a56aa0eac015262d073e00a84c68047005401141098212073476a95d3011e3b42095d12b2251042608480e1039a1bc477080e10c2e362c0e7864d05c2142409541cf81d64a3a084c109027e3b8427180e10c9a634c07541099daa0384084813f09d6124c0e781d51d9e07667708ed31db619340ae80eb2dc61cdc99893ef2cee245a0eac2b71f55073e249813f039a3b3c07081090c2e362c7698edb0c9a0aac07599350d0e1a1476f41cd81c2398a0e5c8ad01d104fe37880e19dae071ca20813f038e3b54264849301c2139492292411d3a3b4c767833d03923b84156868b0f4248a477181f52899072627282c32afa019c00981690e7a5272070cedb0926132402b8ed301c23b8443a81c91d3a14cca5d815b0fde177c4c98999038a3adc76e899f24663b3c2e18ccf0bd24904a368b8d0ab618c425981230c4d07262498ed301c23b8415a803300c204d40e28ecf272a34ca070c4930992361417982c309ce4934abe80671d9e00940098033026a3a7429994bb067a266c4c9899908b6253c4c18921133e24ac9198607199e02f412880e100121cf4a6f82992a621dac16483a90cea21a4b5383e5042e) (q (ReplayFast.packedGroup 6 0x572a2b2c0c3222510a632a94948813493404e436f86de102420284288a4b007c15d85248a87083404e4525863e007c04a84232c32139c2a140a3814653e2223c423088d148e41388610fe2149429185a08ac7124487183468ac3007c21180950a87535404e4539974a14e229dcfe11352464a077c0ef0a76150cc4e911685f30be480b901e8a8b00bc0158e5e88f3319429b40ef81de11e488f45438c7a18d488a453b8c8a44ac31c91208a734b6c19343a5874a3d1a1d7c3af1e8d14dea9a95a106f5149e27383f48847007c92684228a3b2194bc84423863e108a28dcca925291466a6a801e8a23301460188c318010e961d28f5e81671054059450f80565f02263c82b2f490e861d08e74895707ec15d823e87cb0f947884413882a10443cb43e59b720f947f143ad875a3f9a1c2c4cf07090f5e3af81df2585089e5018e7a8217042c11383d71a060f0c68943a589323cb21bbcd3d17222f7446b8d3e863f4e5400f422b85821abc115812ba56e0c9a085c41719fe089a077d7970255007e00f80951e5e042c287810b01de361c18f430ba8ee0c2a148c2bd2b6509be342829084a31a1422140ef8956007c077810b04221092077c10b05e626cc2738501058658640ef94972a3e104c0779243074903be08582f31366547427382c3292e586440885010e6e5a44a28951e803f0944085801f0e924ca40778511012a3a2c26396f104dd007e2888251012a0ddc77f84ab003d144608582510a1f1cdcbbb84e72a3e16ec286c4e72111125e0a78442863f0c7c24b43098a561274b4a42518e924ca40858095061212ac12884131d16131e0448efe84a3139c1288f311d163ccc26580570112021c2d486331dfe030c16194b52a3a495c78f813517fa3a9a261c15b0885104e27387370a0a073c12e82c32d22104a260cefb01223b4a24bc4e72a3e140439b86d1092e327c00c84ad2a7d0eee7818efb02b63a8218fc4e72a3e17142e385010e6e5a441dd430989560c7c0858211037f0c2404881be896b013425a44bb82aa056c74e44b5b10215ec247448d9dfa1264783441388261232255cc1f0215125e28086d1193e123c4308620891b1da496197c48683056c210431f8216139ca8f85010e924ca439b82f305865a443b497c51022077c44a84132a3a0194921800f063e139c0328025001e490c09a87492652140439b969108261da4a8f97c5102221a42d3877129b2058433483410c3a021c76d43418a02122c24887370856123460b89c91e4a26bc2768340891b132c2f2842b8c82607218fc5c9074a1494c0c414b8996052a085c10b063e0254797410b891a591c085831f0856373428087370da24b44b48845e891b5d54215410b88565d54b23975505e626cc28087370da24b4464f96912f061b9418f810b1e4226a424891ff25d62104b44953510ee47e4bda94030ec61c9a23fd2352dc510ae2118501056e0b5c91d86d92e3d0dde3a4932906ed0fee2dd85b907f5108ebf1964683fb151c356869b0a5207f21fdd57905e10c7e23f96470856020c18f847f0856023474087bd08463a6218fc47f2c8e11fc215831f0106140439b96910e924ca474993c52f061b4416f83fb092247fcb44953523f2612a23fd7e3063d0e860478f068667137c1d085c706650d062808c9f0682123a215c31f2fc610acb23445fab12013c22f446782b6624a215c42b063d117ea9a91f9108a5f0a215c64d0856614c73a442b88461ef473d4423887210aa18fc46708be0c7c04a808f1dfd0c7e39b8749265202542118f35063e11d604680c288474754372842288cf0254736445f812a116693a8e6c88ab2f3403b4291852214ba221c4d10885114e62b96fe88a30cf40a68be6889f21c4615421980525e2c10c852b2771111e04a809c888714bc4e68188887b14cc4c4443ba39e436c0c5983e885f0b241d4821a88570b5c15b832282370cf40ab811a871b0aac1c64429a53a1e4a1c6c2a11df5027604e904722cd027604e8f6f01123ef204ec08f0139094627684f1209102561c68251012a307c1fa409588e60e3404a91d508476314c58438d84a21934211838d084b0a1c746438d84a20e34326442388e6030c048838d0611103e155840e884314cc01788de84a357bc128435f9b4a364c0478d7881d71074075425184a20254239835e88271cdc282874d039d103e342840189aa10aa1ffc3a928fa242a1fec149142d071e0478e6a812b071c1c68095038e042e32682e105e626cc0858138812b084404a43ef8fde39f204ac1c728de025212fd6e3246a052a04ac3ef0e6e071c17989b3063e0254372825f07f739744d48e8887df1cdc0e382f313660c7c04a8e8c838f0fbc1fa809507f6071c0488c1f1d090fee1f783f5012a307c74643f585ea1bc45ed80911cdd0fce26c85af028e59c21f7c21107de591c0c9939287e33a840478e5e87df09441acc2eb13d24d4c256935a84a30844b23411b974e02f2060c0910185025604a924d013301ac9ca9646812b11cc04a8087018608441f7809501060264a378e6a813302641f7809508e6021c0618083018239940188e690992124c72f83591ce214cca5d815b133248cc1288e7b0aba046c73943599af20d6204cc09907df02542398087018608449408094849301ac3264095812a09241c6d51b2af9092612482879e02) (ReplayFast.packedGroup 6 0x9a60478e7884730054785807902030844080422d8cea14ba080d6470422040208bc5a90449040608081171cdd08ae1a496fb072634da08bc1170203040446082f313660174116823904563bbc79f86e51352230417989b300ba09c444f82690cb60b1a134c4911d523c4415584e3002a0cf40ab8269056e2e2a134c65b056e2f440638cbe845708b479f822d04e208ac3d290548457230417989b300ba04041168015047209a4138889f09c608ac26a87a504ee0eb424883d284ef3c44155843b213a058c2de833d02ae0f7c5f64271802a3d12134c8c105e626cc02e822d1ddd08e6790822d820249fc46082f31366017431c87ab099e005477b80151d2e3c6c32d82c705563acc19e81572a2e3b2c0b185bd07be2faa115d937116e4b3cb5241e1a9565c4410d419180520aacc464101820239bc0808f3f1e7a040479088c105e626cc02e8eef01ea3c42080c101022f00540f0410191820bcc4d9805d01063a0c7448e911d1e087c07ac2ab313d0176926805d2c8d03ce3528100814f15ac243405d80ba03d407980a702da0b040fd873d24e20b44169960b2c1a045c13440a780ba03d407982c103f61cf493882d32c165594b0680a70456058c9b180a52f76045e6d2810b9af2020c6be40f585821a9413c95e130c20f3a079c10b01e6137ca9840f382160174079803901e903ce160810b00ba03cc9658deb047103ce079805d002a0b040858323064e4a5c138827727622174169811701ea0ee444a80110fae1f6c1bd95ed240206441c38563094a120c1d64117822e07863d58e78822f020c3d58e968217017435789ff2761017602e96b3058a63ecb2340cb94625fac1c28fd480bb0174271873d05761daa02ed24d019601746f280152ede49c202ec01500ba278416087670cea1ac4058810b044e47848ed905b1fda468c3618043146200ac24a94828217017416087670d62042c08b85630759045e00a87a51e89042e16087670f7a622c08b40cba49a0aecb2380cb002a0c8cb88837701e7089c7a340cb8ece1abc29c964680bb49341b880150196042cbbd80f3098e003c00c8deb06ce1f84be280152fca53e49d8962b286e057c0f08ddd084e34ac02e8d7881e71d9c34e977b019600541169249085a03ca116d647019610cc21687670d3a5dec00a83212c8a34542b8941c843f3c44ae28e8682174a945d287db0d5e1d9c08582c11bca492436e8fc70459032e0658825104e087a065c0cb06e30b04b23410b8966635a065d6470ece1abc34e977b002a0c9c13b92f9019603cc1b8810b06ee4a34191410b9e3a042c2058322845b123c2c0848a843f0ddc6ee40f3843e09dc90097bb045a03cc68a43ab8ca6608200fc5690755005600f94d500290f3e15d955b047200e495b43bd854a0f3a0c4c4d103110ee639e83ec8737016c1cd412789c6049a182c1e7060903fe26b80fe82731e6c09c40bf805e02fa1d5c5070aed0e3e262851c871713542874387809e521219fc4d9067d0de626b838686df16ec1c7431fa8220de218cc4e329ed05ee262817a85b7138c1f142538a0612d2120c4e3048108962688bfc838700bc0e1420d9046486a104d3452db507e6018968e837712843a74109894214b2083c49f0aa5037601a8bce8193015c1dc40c589b22eea051c4d93269025611281ba802b02542118015003e5094058407780ee02760c983f4802b007c926801f29aa108c04a809d003e493400f82c10846149400a88890e6e03144778435014652943c895c1318a0c649f640a3802a031404a84230a4a23bc4f7801f058254ac4418737014e2f4c06e85090145031600f82c1018a0b8419140c5812a108c058c4591e5d005600f924d0a4a007c00a84df296202c4284820d03be17b41d540b1812a108c00f80152a56027200ac01f29aa005410480c881471d245c48563094a14ec3c580b116f25b341b181f90146031200ac01f29aa0254211809d019214143a4809508462e24292801513de007c2b184a50a76041cb3e8483063209c4971838b0fb62252083c7370d3a1abc3af810881930254211809d003e0b0400a80950846149439b8563094a14ec06494a5077a393418c956281930054211852506de585c06480dd81ba0c643c940c9884602542928015003e158c29d84a5058227bc16d80b0802b007c92680c90a4a007c08384df04a6005410483aa84a7041c00f952b088d041e2b080c90a0a1cdcb48801f05821d2404a842317120c7c17091d5064e094c3378277020d0c7e21180950af6108c00f831f0582129404a85630a760ef429292970192102432a864c8813120c69b878d06450ef611c92a52cf9032600f924d003e03249f9801f019252c4a9584df012a108c292947510b6150a064c519063e007c06484e3298e111a064c01f29aa032207ad3b11bf212aa064c09508460274211852508124a5c18f801f0e6e0bcc16094a50ac612942c480f505c219840778cf70f2e335c6a88d4d1a624a6c06483bd1a2d16262118409003e12942b1831f012a149494b853b09064b8c2c3c7db0fca2252204c01f249a007ca6a84472bbe007a18fc749012a108c5c48525003e1cdc34e86af0ebe042418f43a3a536102c3c9431f803e108c04a8525063e1d7c1d184088aff49341fa43a38e6e142410683a317a515ee11391bc85b70b6c1904577833e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac13585510a824a14651938283e73c4411c82571e8e026c77788750b521a2c14b8ea9006605ac088865f29ba07cc0f583d12a0a10c4bd3429782b610f212bc25703ae023c1fc8e6a84e71a04a10425783ae0fe479041d784ae075c13982cd02ee6102147c7c11eb50a2e24f95730a8e14a42a384dd0cb20dbc03e867284e7075c12b8199811e39da060d2610181008e0268503006e13842539865248653048f9828f03320a2c01181ce84af1eec0eb40e59212039448341d79e864d340eb934103ae08e425196950a56482433a94a12be63bbc79e8ea9054616a426b832f1e220cf40ad85e7139e253c4c18003061e0faa0ebc25703ad09c632f8c650fe20a5c29b425787ea591c4c883af06be530432f8243287e47d441f825b05ce60920f1c50903d1075e1fa81d717360eba0ebc4a307ea075c01e86ab0c5a11b429f84b32c8e26441d7835f107e197c17c89e50e4609cc98a94a300f62e549d080e52fe5075e25183f50472591c4c883af06be20fc32f827109ba151cb5f825708d64f5434b800f022a4e440d498ef2a92075c0f18075295a5fca138c3af06be2644b238ea904e2128c16c853f05520be61b2811506290b661af89912c8e09c49ea8115055363bc7378f2f1e7a0aa47a242c5a91a4f5214bd325052d0aa62d484d700aa552c48b942a852f22ac483427185460aa47da4269893a5304129c2f1247e620211ccf0504723d52126c4a128d1090e250810d0ae250e211cc7bb1e7d08ae4a7852b1336568a114c501040b00fc0f4419189b206420e0c7390e760cea091c2691e1503d601497c881e7624473c40ef847239e2031c063002a3cfc3d58f568197018c1c38f3e80c704044608015058a03bc065806301e63c44220824301ea16f40b49523248a0f7c09187ad226611448414123a2a6114485040f5857a18f400a95f51e8a227c27c87ad2186001c84140f380c604041fa40638196138c077863d058a040446080151e22107c03182c32bea3d1444f84f901e60014920957d00ce003c0b482d9212e001c86a40f389c600541618b8b2bea3c4407985bd02d2581c98d83df1136315cb7f8c0519a20f6c68240f39e2200549c682f9036608ac1144063856e032c08082c501de03cc1b880f50b7a00547a2812300c6140c0ea412389c6230400a8b8b000a227c788841f089218f426a802b02a207041268205034e094c6688bd1290217e40918cbf19e20f1c66242538b7a3c4415581d52926140c8a44205840a3152126cb8b079e34ec6168c6902462d1469383c31a1d0706788815109c6230400a8b8b000a227c20f863d02fa4cfc0e0817d00aa13e444f84e3040a2f4402f85f9122e1dac678872d11ae243467786110afa3392102cf110556524c2e79148838300545c58d3b1f1e07045c340f5856e0f8400a8f111e8a001427c889f083e138c31e88c11716093407a8f950b6a060430c822b13aa54ec49f8c0519a25e742fc83cb1a8103d6460800509f2227c788841f08920bcc4d9863d002a015426a820521aa03d412986e50d7262c2102c4e317160604102822b0e5a54ec3b585f9180903d66fa90d521b6140c02684a1091203d42b589d6849b00545c58d3b2a7631a40c085cf21a908ae2718b8b173e17e4bb6422985f206cc11497e518b108a617c81b318d108162da81811ab503d66fa90db21aa08142508bd4819703bc31e82c50202230400a86611e22107c065844101ea21c469c92cf1a76227c7a240f5a3961eb48b540cb81e603bc1628f11083e040446086610c7a005406584e705862e2c07a91cb113e34ec9909051030a114c63440f58586230400a84e717161124788863d09a216a40aa8871312627244d78271113e13e45af8d6f0c3224342c381850e5a1dcc3bb87691ad233ec1eb92050a063a32065c0f301de0b14788810101963cf411484f9113e18f400a85a902aa624c4e489af0c3205f40c28e8d01ea173c03140f581ea524c7774229802a472c7f580f522a601fca49905881e70b1479040ef858a040400a911d07720404162910901de138c00a911d113e23043d291191e22093416195f5171641dc114863111d2238c07990ef04560cf46828d11073e10fc39e840508060a5a079c2c3006a63ec13c985101e60e6460e42299182005488e84e305860f4c5c587a52232227c11483ac87a70014920856500ce01340b482d88453138c00a82c31c0237fc39e813f04521dac34a86a10a16221c2fc87f103ee0f621d6c2c32bea138c92090771e220f4c877424d81de005488e87a522320eb400285650a060adc12643d3845662e2126ce011bfe09321e7cb8b19d503be00a911d01de0ee63d690f681df44542d488c10cc203bc00a911d09f2227c1dc84e705862e2c5af82c309ce55f40338033026a089483b43b9802a44741d68005282215921d6c2591f4508a6273873d057a08a43b542c58f860b121c3c2c502020e1617983f485b3140ca6091f308aa0b64a9d836501ee47dc193944b0e320a121bbc005282239b21b8c1010c990b161628101002a1eac78587ab06e24c8400a8e7886e300541b8436786ce3b8a1b8c7ab11825eb41b3c0871d2d0c860468ed4858b1eac16242c7811a3a02162c101002a08e60468ee2820308e43d682c5020201e4780419d833a4c4a162c7ab047109de97b8074847309c411c80150422) (q (ReplayFast.packedGroup 6 0x13ac22584cb0b960b54515835f00f65e3c03a84bd097e005c00c804929a204cc5f1829529560a741d783cb1e363a8c3bf872f29ea50aa1e5c8750f423d5c75985a90c6623621d7c9b31b663c6477a8f551d620dec31985a9032223642198f6310d2197c9d343a3832639e41af886a873f099c4d98e6d073e077c23a439f9cda3ce423a826700f21e8479b426d83260d7a133d44113660e7c133826d0c7e18cc11383a30106072c74843a3839639ca136c0150ee2132c1d180831cfe3a542d7826c8733104c04a4267873e26cc1d1864d01060e6431f863304ce089a1ccc01501063a5432683991d2215743db8226873300540418e950ee2132c2d4826d843e057407f89d1123e09b41cc43a38742005473b864d0f6e033c11343a1802a0f0a1cfc39f074203ca1cfc39f1cf10d56188941106a903e66148b77181603e46134355a8820e8c4d983af01e60d541e5808330ae3a521e5ce7906aa0f0e73b83b98f6639d21d7c01501e50e8ea2083a2875b12ec769814f1d450eae3198f5487470e7c1d0c0830f423a543d3946f1d250e7e43587a728de39d21ccd6e31d050e5e39e8d7287173a540418e76870f137c439923f08d10b162ad82c487070adc39e8ca486eb0b4c1914371893a512a1afc2d53162006403a42c589da18ccbb541df869a0c7a086c4e103be352c9349680819f197c21c8949094620fcbf988af114e0b1434b80cf021a57b48fc86d331d10b1621c97f3114e22bc41f84a30cbe25243178723021a1b34162414b8286052a1aac501093a3194368852125a2117a12ec49d2d2a4824270944904ba631a092c2b5327e0cc409281e8865f5d5c197431186220d7c1aa837102320dd4b638f2886eb1e841af43719d7a0584a8e87a11e510d56990835486db140c02685710ada11521b5c2c309ce55f4033803302e90d7e18893211e560054794835506be3af42d78f0f10ea052415a9395327e515c77583a902d60ab4752833d282e4e3c1f4435f86224c84795831b06ab3a2419dc0871da90cbe28082df06431284632431b82c2515a16fc6d10a02562422f98e3002e0b7c1d192d10f261314afe43119cd626cc18892e6862b1284ac3856d00a20c52188c3111e561e84794808d00f23b52188d2e706220c8218ac655107e50e41aa95ec84370adc10d43119b32535c18f413f89a2139c39e82bd027e1dac33a88692cd21182187c87509a21a2cad182d9133612bcbfd42f99182002216cc4d12ca6568a154c6350b5221b446c42a38d02000a0d4c4ed0351042619e815701690336271865b02c603340fb9771299a1524443810884ff4c9448141f98d1607e207cc701093603e20a5c18b28ce59440a54271933e181ca1e8cce84d702f41e385af012e519ca0c85e7016e02f496e838312f224d4b1f425787564dfa11cc6330b52124c210422b80520a8402f41af889616a4b3789a113aa11dc3bc8614835313c483140e78c6616a41a040d1911a138c3c480d10801029e24a97752a1a0e2c073820c807f40cc0c590c2801303b478480a7007e06a400480ed09c206fc3d080bbb1a63c2a053c0ed1e0100fe0768b9901da00240df915d01361092004c1a901da3c3411c8009007e4984781403f9e0218cc2d484cd136600fcc3284a71df6497c43a81350bca272490b87a11b263a8475c8f0b28ce05f417d403f9e0218cc2d484cd1d0a497cc328efb026a058475088751d7217940c5983c801308e40768f0d035200fc0048f01048a003c3d087b31e0e5624785403f847203b478681a900123c0431984cd09da3bec01f9685094e47cc860817d02920de44e4800b0e5e06ba01fcefb0c6616a44d980a7052e08ac01f8ee6814f172c78684911b261234bf38243107e197c05386d1138a1c8c992992d27b625aa004c009017600d4122d3371e0502ee0048f01251609ac77d8297007f60ac75040099df63c0494589b304ae0024708915f02de5a14a6e98ef07ed002604d8ee71df61334156868b24621e844cd89931332253c4cf892b0f663a1477f80310cbe06f46678f0b1e06157c01f92452c623a84295833d282a07e40048245252602ea12bc25704d75a143d081af835e459212bc6330b524a2c14b8ee7045721d401881c5090a05242958ea131e23ae2114c681067a0c6c4a241f3922e5bca0d4c0ed1e1a08e41fc8f0103523bf4b2381e589ba634c3d0812283af009c98341a987ea399c0d48f011df60e5c77e8f030b5221d431988d917360fc20d4cf010f660e820b8c02f0282025c5c0893d142d03b60eb80ed1e521eec07681d71e4103b604d80ed05990426c3587f081db1eec04d82cd013610947a380ed0136591c272934d03ae042411497f68213026cb2384e502de19746d08da503521f6c3f5936f1dde1a2c78892451d520cf4a2e829d09a60424248831103f1014e1b6836b00a60792084ceef0d163c4441f865d05f2616c0b8826104fe3aa41ba833d0ae6000c115859a81db075c0848f2901da04263dd81d702123c820d7c4a706b1042604d81af013607cc21240a78da214049a784a1048620fc08480a7138a1c8c13d86a904e107ce9a681f30472026c12b956d04d63d1a14bc8dd139a52ea135c32f1e2236940fd82b9006a16a415387a31e8a4da43a182e905ca4eccaf683a904d63aa446e829702b6273c33a8983120a08fa135d34f0cbe) (ReplayFast.packedGroup 6 0x18ccb238e67017603140c1842107e1031600a8f0b0cbe044419d80c51d72057caf240c59dfe18cc00a8f0b01760154062852b0b5218cc27787a71e0e586c2ad81af0ee61dd43338476867718cc05d91f303263ae4062852b049a0e7a025c4ef0096036e3d58f0c8097591caee804b008202ec22b96ab25163bfcad8819f0a0e364c4d98657264a5adc08883f12976650c4c98eb9133e036cac24321875219d4bbc9416817300cc0b2959f00c212dc05c420baea6005402685070ada123c35c84e704ca0af4c3d41058a06082c8f940e789ce495c77d8105094e40dc073900885e3003ca6242c789fe0c84b9d4207807249c42558345040d0a6e44686c50cb21dacbe2903b0bfa19ac1c8425789c609da0dbc64f0b6e61a43c281b7070108be272816f260663cc40986510b6e14140ee933304ae08ba13bc88d072d09a6434988683fb614c06141e582c2065c2e1812d0022510a0a5c1612bb1044ea0880c2819f0d8c1b2865f1086044a063c039022207c40fd8220817707940638efd02963c0c26e80bb018e033c1d78efc83cb031c0fe8efc819f031c067814b1e0609a477e801503ca3c22134c0c71e163bf40a58f0304d23c24ba2839e84d3031c0678efd02960794781425d83f60aec9d881d502f60ecca704245908a0d5a0fec0cf006e031c0a58245037d033eb2380c7819e4c840638e8902963c8c06793e90675033e0a580c71e4626cc73580cf1e3e02340418ed51d12097418f80831d12023476a93f11e3e07f4795425d81063a240468ed51b32535c79593f103fb020c744808d1daa07f403c8f2883fb023476a80831d124bbc79281fd18123af20feceeb055e1cbc0468ed50896133c48983a71d49033e063941125d1031ea20814b018e07f426e89b304ba634c3268015071200541c580cf04d2020cc2b42698742033e085801519761d0c16b84dd0a8e128cb5f80cf0cb611ac353801327220a6c98785fc84bb052c06381fd04d2097406180ef000a0eda12ec0c7029607f4134827704ba01e47b0425d8296031c0fe82691366031c0a581fd06e6302426e85470946196c12e846a84ef07f413482c70f4239e49f88ef7055e302476582d52f1e3d5c2da84cd1e3662ec48b98350e5a0e9c759939f024205f41d48276858f1e8479c42698c9a03cc4d98269071651bc1b9428b81063a52134c7a101e507f60fe94410ee226cc7388083011a3a3c30e8edb0a124cbcb1a93dd00320d340c982ee83fb51047388083011a3a3c76d817700f23d320bbc7a11e9d031ea2080c6820f3b6c0438e8e818f052c06396e50c9a00541e784dd020e397474a84cf093a55c4ab989ab2e864f8473e80131d2239fcc3885b509e60482083c3cf0106140400a84dd093a55c4ab9854705e226ac32d974327c2397c00780250a5239cc7308e6526ea122c73480970ae2508cb3d833d028203f4bfe8a16818f26cc0a583cf018e09a40bb81070a0641e40fe4107858e041a0bbc17704d30a2c1348e971d261e7474a428ba8220a2c74b8e950f3e3a620ebc2b103ad041ea088e5c818f26cc0a583cf00d6031c3268083020d0dce3d587a71c8a3d7c15b8372820f05dc73b40c780d6052c1e7864d01060ee44d989ab1ce639e4a008e5f1af2137424f8465020e3994ab985470516501432d85290bfa39ec063867310ae18e444f98b91cd10f4672e83771cf10f3e1e794111d1d0f3e0418e708747151c26e9479188619ca1c4d331001e4f741a684dd0a8e196c66f929d27de13143a0873f0bfa5584408838911250e06327968c84e3105cb6f425d85aa003c00997bf140a12f425f8c8b0bf907f6ab9849d03fa0bc2129c49d04a507ce0cb976882ef151cab9849d05e2196c294807d8d361ab42a384df00fa5844abc414b83e63bf41c083a302ee00547848e85029606fc92f81611df63ae428a825d1dfe145c3db83791e1a272432b827084bb052c6c989b304b9052e74280151e12052c78243a383e60e04b2383f5305e07cc1c08f050c66591c2848e67079e3ae40a385af002a3c249a982eb003201eca77817d0752047c90b83a2879f591c28493cb07e90e060f98efd079e0e021d7d655075d0f3e01b8f0b298a0eba0a5c1bf24be61940b08efb1d423ae443a814a87870ae4773438183e63c2c1c083af8f423c221d1c9c901fe3bea1c0c1f31dfa591c78583f507025774007850709be364c4d98d892b5211b43d384a31e0d0e060f98efd1cce3c2c78283a31d72051c1c043a387ea399c2e5942703060e062d4863309963bec1c0839f8f4e3c1a1c0c873070214ac773847f0bc101ce28385c32f1e370403986550852102caf696b72b050d5624f944b0ad66204367850320f21a0c1aa854d29d653641b6437d82aa052475b435589be1ceca47837c86233624b9085c92c8a219406f42678f6e00220f9c31106aa099c9908267136607cc0ef80c3011a097e00a8139078507ce1cf826703e6001407741f3873e099c1d183af0b960e6c02a844b04ce0b549f8978f2f7a097c78d8ee900520f3c78c9629055e07ca1e7c07904cd097e16a978f27e2172c1cd84cb00f20f2c43a87a11dee097c7ab43cb89963b247b08f551dea18ccb71819112363d8c91997c70f4e21a42ee8f5a875f39e47348e610292016422582d52f1e39cc47380791ced0e8e1cf826707460a5602a8193329e))) (q (ReplayFast.packedGroup 6 0x126424982471cfe3b147638ebf00ae239cc298eca848f124c24c84c90f42091c7598eaf30a63a9a0f7c2b528b6033c3d081ef1d360a5c76241ef90ea13241238eb3272a071474f40db9eaa3b243199321056a3a54a2d80f11d610316003804b03ca013c4d980bb000e012c0628f4d01b63d3c0e587b71ea1036e02789b30176001c02580c50f423d32062c0c501b6124c24c887509920ad4a2d80cf0f4207bc1238ecb1d8e614c75f42478a660ad42d782d90bce272490b9419075264fc5c68ef683df3abc75997571d4d036e3d084c9056a516c3db80db017e3b2c0e58ecc81b73acc0e58eb4819f05240ad8e9a818f0fbc73f40c5818e126406780c53071031e76487ef2b763ac2025c04f000e02ec06380830096036c0f782171ce6145473b82971cbe057c0888369021507be0038193265e07bc73b821b8f4239e20f7c00703264cbcb5780bb023a0a5479b40db8106132422b95e725de036c73b8e5f10ea056c29986d724e652ec4cc92330a2e17a206dc11d2faa1b5c00d408398c239a2025c0bb000e013c0638457089226cc04180db03de126410b8e771cc249cc7398e7500b2012c47398531cf1085e08e828a83df1124bea8e771cc239cc02c804b11ce071473c93951b19036e05d8007009e26cc063808308ae13a422480db1cee398473980590096239cc698e7881b702ec003804f1366031c041811d219a036c0ef8f6081b702ec003811d0ee24fc41e540c79ce204747a6408385ba195406d84990926020c063817912da225c289844f044d036ebea8e7701b606be73c81cb02171edc73d40dbafaa21aa067cf6100365d5c7ad40c7818a04746bc8e6d062a39d2062c01b1b660c547ad40838932020c08e80db1cd9020e00d82c71eb5013e00398d50176001c4d9804f010609b400a8457018e0adc21c865f129202c619182d105a657b406793ff03e1020e02780bb1366001c06292ef09261b5c058404f817626cc003804f00f2005422b80c7056e197c099808302f1031e0658226810710e4b1280c6809f02ec4d98007018a12642488457010635e49398e751426005c0078019009e0adca6f97b505a6085a041c9b3000e0b745f489b3000e0b7410f839b017626cc00380c505ba124c24c82b70e7a195408581790266089c31f8871178e30ac04182ab31a23a0a099c4392baa0da44a4832318fa07ba085c08301620b1c74940c5802a03140858133035e39c47348e791ce618cc2d483411cbe057c08883692f6104ce13680c48217031400a84c92bce065c2e1854525de03cc085821f035e39c472f94bb02b614cc3d589991cf624ac21c865703e203f422d80b7067a024c732813305820c9c191824f081657b20d7c9a9002a086a062c015035e091c6bc8e791cc2031403c87ab1cf60adc063c1110872197c19381f10646093c9828411018e0d4c142425d80f2087a123c01500f226a410dc7a701e506be00a81af1cf2398406297b12ea2044432a8d7908720d741b481f1241e06840cd82b70e7a086ca3d95d505a20804c8187f10aa258da0d7c39b01060b7410f89a9081e3a0c16081fb0e7a51ec1ae81838f7a089a080c0cb1cf5036e24c82c71ce90346aa985e6818b39c473487ef1cbd012e3e88147029239a2003c0bb01a2040402580c5000e3ae415e83dc81a3012c06280071d725174acc80112b5a0af41338f08800f031402592451d42034476880bb0992112406d8f0509da18ecbfa8007037e026c00a87751e15036e06880bb01b6040604d81be81b70344062810f037d034677d804b018a02ec264845708924914a2e93371d42003c0a080d101363c2474284f101b61244240848d142656247828f0b0316602a06dc0bb1df6012c062945d248a3a84272816f26de3b9c068809b1d0a3c240a0809713661e849188f0b132608bc90b8a171e09034615e804a818b031478482670176031404d81bf1e123c0c22b844913660344240848d0a265d5c36b82c71e163ae4750980f13925fb2068c0bb018a026c0df8f0301a23ae4af38ea1297626649198f0301763a8429980c5013606fc78484c91df60eec43a87a10bd20c4c78540d181763c0c06882cf1d41034678180bb018a026c0df8f09009600cc0b580611df605240e283c2818b3c0c02580bb09ce0314782863301a23a8406d8e85037e03c475c80e782c2548206dc04b017601ac06d81050901036e0688ea1018a3c1405d804b1e06039c6f48ed081a30a4402540c5802a3c2c025924d1dce139c05d80c5037e495c77d83bb1d420cf4068849109020bc450940d19e0602ec299804b09921eac3f7845b1e1a3ae407e86572bd5031602580bb01a23ae4a6280c5001e1244509848081a3141c2e1820e818b3c0c02580bb298a003c01995a7301a3a82025c3f501760fe47338d930176115c4d980151e1613bc0259647021e3c14062849109021234289944b23e6140c2ad80cd02fa097475c94c3074e3a82062c04b2c8e043c05d8457018a040478640c58096591c0878f0509c6399c446865d2ee23ae4c4383f118da03147838efb0b6a02ec01584c9081e3b9c39e82bb27620c843b640c58cba02ec4d982471df6034435282ab1dcd012e00a8f0b01b600547858f030096591c6c980bb08ae26cc062849109021234c4094c1107e090c32f86d5264a0392062cf03002a3c2c0258f050b52) (q (ReplayFast.packedGroup 6 0x41403bd329000e02ec0cc808d0a0641e46c483fb011a140c00a804d000e02ec179974b093a6204a25856b010e5b7403b8310810f023424e944b310254f4ba585031b121cf400a804d20f211cc00386a30d060d5436798ad0af215d404383332f7225b40bc80f8811b001c0e380ba810f197c1218086800f031c00340518a0213943a181e903f60ae4bbb817a800f014400382f301365ad2044c65b02da49bc2a58111074e00e406981eb25e60074203809480a30054028808d01ae02240678f4e81130144066801500a2023406b84e71e72124c264800724ae022478d8eb31d2e02fc2538eca81af048c1798006819f001c048965d018503360618091000d01ce0c98072818f02240034051800e0bcc06381bf0a06014406584e70e7a0af40ea83dd0b762132063c0512cba032a028c0cb000e0144082869880a3014400382f30196139c044924d020a06fc1118e911d06495c31980311cfa14cc0ad813e80a3001c1798051037e014400380cb019a031cba982f301960244260897f249a3b3c1378e9c819b5d3c10540c781223b6a028c00705e6032c00a96ab018e124450982bd00a1031e36b80cb2d56001c17984e701121a641119257018d032e00382f3002a023409140518e7a006402882992a525cf2046c7af000d021e83c86d5107e4c94a5780e5033901a62738288809f1cf4617404b85764ec4938955b0956308c2059902808f0eac7a64007800e26cc0258047009e01a49f380c3011a1934736800504be03ba034c069018602343268e6d000a03bc170850900f64cc400c93dd0272020eb5682ee809f001c025804701064f9c0274083800e012c023804f00d3139499082b5060601940348013289a0332027d4110c99011e0258007009e011c9908106808f013c023804b000e02ec4d980cb2642033c00a806901ae19040438e871cfa21d418384990926020c74540d781860cbc3d98ede8197035c9908367035202e41d680db08560b0c27380cb1d023b7474e8057022d035e067932106ce035c06dc7a100d1035e1d684e70e7a5d8406182f70197021c06540cf80660594a2140cb9cfa00bc299813e81070cbc749404f8096001c02780ba80eb54dc10c40478096020c00380bb008e013c99082b50196041c1b5842b00d2036c24c849317f60de43d089c906ce485cc9f807501ae033a06dd32101960ad45fd87a1038a0de41b389c9272a64fc90b8ecf1d06035e1d494bc819f6264749407583fa3b7a027c64d08ae01d427498d3009d01d600a804f809e0ddc07740478096001c023932100ea033c0668068819f0ad4282993f095a068a066c7a106cd032e75b80871cfd020e0418f131db604ec761408386fa03847694075800e011c025836a808f012c00380bb008e193405d84990922001c22b806b00ea49cc73a96cf07a101d6003804f811a044a023c04f008e033c73b4047808e174a027c64d0a0e62c400c8a048097012c03a800718124fa410f80bb000e012c03a89b3009e020c065849908ae03346bc8e7724e639d416f821a819b032c60482168197020c24c8c0908ae155c00a8c090b7a075428581632a1e03340658dba8107302404197d51cee03c460497d51cee13246c682ad0f4239e416b83a71cbe0cf40fc8261285e042a041cc090b7a058ca87818308ae26a408040758096001c9f48007017601d412e8082818b05146384075809e012c00380bb08ae26cc03a811d018a12649398e7530a6086a062c11d01ae03c408e8e5d1ce6398473292311326485c14680c51986397a06bc11d0f42077c73c4075809e012c00380bb08ae26cc03a8e7709c60adc14d810080eb02ec003804b009e01d424c80d727e20a2c271873d089a622a06bc0bb000e012c02780750926035c79b94110515035e05d804f0096001c22b89b309c60adc32d829b01ae032c77c40d785561244119407580ea39dc27180d704ee39ea06bc457019501d606d80c500ea4fc4b0597d51352035c3de8a0280eb132422480f300f2504416a8ef51d923d5475897b3055662ec2da939f122e04840be979f075201d439692f681e726a4207988e81b70e9c9f881fb0566049cbea40a583e60eccad6801d0ca2065cc2181630b6e0294a6f82d12bda0dec2199704809f012c00393e90176001c06d804e81e34e5410d40db823a033e3d081ae809f012c00393e9000e26cc02782dd071503168c78e610282397a027c0070096043c2db801501e6035c3d582268097001c05d804f0096031478c8f13019e1dfc78a863301b63aec19581611dd21a2c17f805708920ad4a2b945b1e363a8cb1489930a5d036e17f80f12b763a8a067c0c5000e012c06781e51d75033e003804b018a3c4c0278f19017616bc17f84c908920ad4a2d8ea3028614cc0678ee9171a4e541d48f1b282e251c06440cf8b5e112416c95a3319e264c0e5980f1e350316025804f000e02ec06280cf02c2036c7a6945702ed036e0b0832b01b60ad4a2b945b025a18cc2d487a11d663bdc34584c2825b1e847ab40db9eaa0ad42d4863302c2516c03080671d62004400784b3096e056c11c8421031204b479b8491139205f424489af0589033e0678f491d863d342da84ed0992112499082b51d1e516c0c58eab005e05040b8809729223d2c3978f4f05fa614c0218f30819f036c43a844926420ad4a2d80cf03de) (ReplayFast.packedGroup 6 0x6aa05cc24900a251041274051802a02e4028805b052e09da05cc21500a302e40358015034a04f4047829b030a086c028935102d6579c00a80d50152111414181e7022606740c1814905fa2ec20f3c283015201acc2e80e10b622ec206ac18500a206a4088983b058e4d440b586552bce01ac3a2821b01f2030c0758149051e14ac06a96fb0b3e16942ad8491290e333a0d2c13d002a01ac14d80d30f720a3406d4185b056014209ec051017204f40b59456827b005414b80b98352005405c824e8117086c04582a7018d03a697f822081b303645e582d12f1230ca05cc0b9049203a410580ef0f620612074c05126a25d5c06b820b01c203ac07484f7008603e409e89c906fe06160e580da827b05fc490921700e252f416483a9056a5d32074c2f3066e03a4028935101c257c40d28165046a079c09e84b903ed04f610d815501b6190c436832881d30144af8861f01d102e600a81e900d6023c12e805101ae082c0d780e1030a02e407c821b027a16a4b6289c9242e0ad418040b980d602e20f4c051248a023a028c01500a107760d2878e83671fbc10d414f84da179c10b85ad0b5626b2042c087019501460d4820b00a20204028830501a50146269844900a2015c04780eb046604ec27b808501ae053c11780e10e86077407c85af028606cc9d983a90e9650620d9c13b0466021406b814f045e06cc07041dd827608cc11780e102c251140d9414f829e00240694085829e0214069414f80a203ac27b813b0466053c06b81dd035e08bc0709395036706cc06141dd89a611249f480e1063603e40a1818b2922514ca33414f827607740708533029e07a40d793950396030c06d83072b4507de45685050f2e32a4772925110865f820f4c6370b52125c34582f083bb139415a944d00260192092ccc9198d0146028805b03520fe40d4820b00a2016c035811d0c990146028820b011e04ec09280d303ba5d5c00441dd8416034c0dbc7b501dd0496c29820b0352030c345844909a61114077812501c206ce043821a824b140403584e50e860ad4092833127d207a40ee80f9036617c406b81b702fe31443a88c6a836f139403580d703ee03e40db81af09f65fd20fbc4e50466089c0fb85bd2702011c3d880da80a3014404cc05b013101469ca85010416023c0d4813b01a60144070824f0e864da49d982e905ca0ea413d8bd701f21b5c004427b846619d433f981701de09ec2508478860f2734aca4305847a0852181c21b038a21d40638283015203c45db868124d22ec20eec4e503b900263dc8008837f21bc43a81be85fb617417e42ffb0ba060c17ec68101990bde15782f1a72a030a0dcc681055a0cf40dc42ef84de03fe91a80fe85db1f74a2741cf8b7a073a118c231039d0b7e5e9839d2c2d0b662de81d485a303645e59716859f491407042cb8562086a162d4ff069e206cb4042c1939a118208fd2172da2047a15cc0370e7a0af49f280a905060c2a14dc2cd03bd0a6634595a3055a492a076d2d901d90a5e11e808e852b1cf4286411b8556046a147c2ad061d0a3600a82f8808f1964023428b8576639a076c2f301d907fe0ff9514809f139c027401f8b7e007a08dc02702350a2626882ec838714cc0e1423f847652dc11f40c989ae0322143d58d2ccd0a1648394ad121109de04080d284df1364c66411f9242485c038842f023d09b62f484a90bc50426aa683b0800300045fc8108847b082c08e81a8821308f408440938126025cad680f8824f0adc0934109805204220ebc4db03ad099e15896f2807f13941a7881510364c9a003c007007d097e00383e484bb001c21240a9800e02a20ecc00703b1093e0038286831f001c0c74247800e317a121c0072cfd08e60038d9e8467001c6d04227800e3692111c0071be9087e0038e428437001c7884219800e3fa210bc0070c95082e0038f4283fb001c8a841f9800e47420f9c00723bd07be003911a83cb001c84f41df800e45c20e3c00722b90716003916a837f001c8e641af800e3cfa0d4c0071e41067600391988333001c8cd4189800e468a0c1c007233905de003910882e3001c8474145800e389a0a0c007213504ee0038ea88273001c841412d800e3d12091c00722d9045e00390da8227001c868410b800e41b2083c00721b9041600390bc8203001c87040f9800e3b02079c007218503c6003916e81df001c7a040eb800e3cba072c00722cd03860038f3c81b7001c7a340d7800e3b62069c0071e01033e0038da2819b001c8a040cb800e4532063c0072265030e0038eee8183001c87740bf800e41fa05dc0071c1502460038e8c811f001c737408dac1a559a03bc4e50b7a01da043c2ad0a66056c187407782d2180a023c549303d00b60fd82b90609008e35c95152951001e01180070f7602ea011c007017601dc1478077000e02ec0478e771e524d0403b8023000e02ec04880c31e52023c73b84e124ae3ac416584a71d92025c0608f4d0b5e132c78c925f026a00dc6d993291dea00b419e80872d2a14ac05e892d124e24a44c19217139603aca3394190bc2179c7b1817d075218c4023886917b251e2043c077000e128c79440778046001c05d8091018608440654023800e02ec01182cb00ee5954011800701760bccb4240778046001c5be80ba8047021c0038f2900ee02ec01197e8810f)))) (q (q (ReplayFast.packedGroup 6 0x7ec159831d012a0884206829280a313f4005872f04160adc08f4043867e18d4143402381c2086c0ae8111035e1dc402d94270142057c0d4829706d2036c44f989f032221c414e80c329ca0784c2488951879003612095088007085402881a900da016c03580030706591a001c05b00d6591c03680510352137c1198227002a01ac00197430a8e196c0068cc108d61ab434d807d00224e44294952f0a163622006d74501de005409680f9012e151c26f802700ae124424e80eb0896010cb7489a1127e003415b873d29fa07d404681ae8007086c06182ab067a005409680ab01c209bc48e8917129e267ca3780ef0006124424e96e901d5000e39e946f056e137ca988675004653fc0018cb90df232c2036c05d041601b4049c79f01b501b6028805d04ee082c0d4806d01c25d0c07c84dd0a8e089c26d82f313660dbc10d82b12a2e06bc1d183b480db014402e82770416089c11c80cf03521cbc26d81bd05e626cc27e815900da030c157879d285603bc48e891b0946280450392330f3e036c32f85dd087220fc43497f30eb6227433a86890cf6573c39182750d821e0c16480930a5611a423785a50972004c37595ec81270f540a7406d80a209dc0d4940900ba0ed4105405d805a04b2028c277023a082c13b806b00da26a402880e10cb6138c02e852b2bfe31b410d82b70e7a103c061960b31a217f202ec06b04ee01b402880e1135203fcb608993133e5ba407596c1133a247c11382f31366135410d845d018614f4a38805c80a301ac13b806d135203fca5d8993133e5ba44cc923302b214cc26a845700a2009c11380eb024e237c2f3863101a20a2406d80f90dae02c2036c45701260d1c077811702b2049c03686310dfa110a093c5af0b5203e436b81ae81a321c410d406d84ee045c0ac85330126115c1a380ff09fa13540288449004e015c09380f9012e16bc15b873d01a2485c08f948b00da0ffa068c993139203442304127844e115c36b806301b602c621c82f313660adc058411781c2024c22b834704ee095ca3880a580c6036a049c49104ee0bcc4d984d508ae112401380ab00ae089c08b80e12bf61f5406d80c30436018c22e80930376245c0758043121607d40528126822f09dc113849105e626cc22b80510156172c15b873d03fe5ed408b8129085a0dd2094c65506f657b40cd856f0b4616740f88629107615643f38ba2822f018c06d865f0872043641f8285064503fe22b8051025902d60ae80b481e309f409640d58a065e6c2e781291b110016096800501d502e683c8503056e5e6c2e78c23081a06d41b280f72b6e512c68a98ff0ecd02d607f8266815b0af40ba83bf02f5026610587a30259022e26c95e880a75abc07c404ba9621ac401e82bb03f600ec11f404588f611dc022820c807700e41038049009500b600a802d0076605410c403b802a00b4028806b059a51040ef402d81720144029802d007603bc3d887b501b6072c069403b8a9e1954088968300764edc2518245241616742b780f0805b00b410d82b101aa016c056825f0172014c32a84db02f2022c48e89171232260c90b89290132076407080f910ea030c09d833d012e519c1f580b502fa09c2078c54f007604449db86552d065d4428295b5243e12dc9fa83cd1166146a029c1af0132014405c8053005a086c15880d500b602b412f84db00d603e4b2380c301c20b5c01481912dc6036c48e8917173650bc4a7921701de09841398a168133026401640ad80a2137418680510a8e02e432d80d500d6014c01d811124ca60cc9db9683097a131400e8c7b073207b2029c02d09b6035410d82b10116245c90b80f900a606ba045c0ad2559014ea7e92ac805b02e4028808f30ca014405c808b011e03c409e80530a0a035400a80e1005a086c1238875036e0b1410d8283015204e40638303067a0434640402d8116023c02884e1005903c62a398f280a7014401b806b2eae014c113990e811702e409e8051011e619405c80d500a205240c281950436022c0708117027602a40db80970246031c078822907f9045e07987b5022d06569da8050830b138401b865b0a8e05bcab98cdf27f657e4300820505bd052602884e1006e035400a806b09460be4af9846b0a56086c0df814901c25ef426b82470bce00244e481230272001c4a6414981e61ee4080413d80a2510404740d580d6052402d964702920054c0a813d0a0a02e40cb86550b8618ac459933500a20354b2f85690ab607742ae86d702925d0ca1380e101b604ec17b80eb285613dc0218917133e11f4360832d05e60cd48fc93f5134904f60a48015302a014409e849d094612440a480b92e86509c070813b05ee03bc075942b272a247448b821b0186253c4cf833d0d02181c3798002827b052400a981500a20bcc19a814901725d0ca1381850cbe10e416580e1027650ac48d9233027a14044e2819512d504f602880b92e8606140a480e1272a0b2ca13813b285624744a780c3002a0b5c09e821b285e03bc19e826105450656434865f0872252426d80e1035e04ec2d481590bce14ac4fe81a2827b197c21c894905e60cd4ba1813c830b052402880b9284e06140d7813b05ee0aa406d4185ae8603820c1c65f06d20654af6414980a202e4c70808e827b10e432f85dd2fe632ec41f88a7291a0d4444c40d58b86) (q (ReplayFast.packedGroup 6 0x51ea001c07f005a000c167402d80060384008805b09a6112403f84e5006a04ec27d802d008204b406b872f2fea03e40b496070186086c01f814d067a0ab415a8bbc80af134c66680770a5621a414c4041849e00d603f8035004a4fa4069403580ba00c63d18010804b000c070401180fe000c10580e109ce0044a90402388822f9a00dd4ff317a013a008c16f0392093a005c65f02f204ca003c4392fe5000e001808f0022001cc6a800a8023006c01281f9006a01f40f28533043e008c018800700160bcc4d9805d005a172c10d833d02b60ad4020810702c2019c03084b70972004409881ff2956060c0f98897113e21c461e40418316098c1ad4035800e002cc6a801b000e510479440238036008c926820a8047001c005801b31aa07f200dc21b0016006c011803500ba1cbc27e805700ca01f443a84d7028202fc2d4804080fb001cadd800a8047001c00595bb043600d4011805d0e5e135c003800b005a015c43a82b5288203340b882ad00360cf40ad80850b52557c4fd897d13921d6c3cf83eb0bca0bfc0c484170c62043201ac007001655acc72832b248212e415f80350e9207eca3d87d90fca037435a8279025608da011c007001601ac22494410036008c01a82bf0656490410d8113097221d4121987f31a207ec936840b012a2a82011c007001656ec00394410892033410d82ad10ea05c419e82b515ae62f4561400b800e5104011807d004a002c10d80d7004601f40aa81a90416493409d80ef035e16a431b8251018502160cc8085028101f61da805c8047001c15a821b01ae002c2e5807d00461d2426b813b011a06a40178533010e030c01a81fb04f208ec11b86750d522e5c95b808901b6194c484890711522262046c05d09fa015c0464065810e0194065408d835201940d7402382aa001c15a805d09fa015c1058023027606bc0d4820b0b5218dc273822480fb510400340658b521344224872f013d002e10d807d00ba13f402b800b02aa0df40f7872f00ca0304046959b02ed023643a84d7053217440204065801604d4a3680068017002c06b404188922494020400b8066001ca21816500fa082c07c817f000e017427e84d70e5e21d400589fb13925b141bc863100660bcc4d9806b056a510403284b3096e12e40ff808d03f62e34a0684ad044e06bc074862a811b1cbc0618041035101f6019957d000f093c03e80070066017427e8057298a077c397808d02d6093a046c033298a077c10d887509ae497ca2281c7018e11240578299008214ac4fd890d0b5e174407980a101b1001e127805d00d6023414d87a3043601ac046829b10ea017439784d709fa015c09c801b02b6048c2d4800702c2497c0e38449013f55dc46e40078b5203cc00394910016112422589c9038e039418485e6811b034c27380e7003606bc92680c3043604ec19e829f00d6118c04b83fd12820ae40348997045a06a2040c33d04350096105802380460204046821b057a139c2e594c52486019c0128033026a05d409d85c3041e030c0d480d7067a14cca52813f0cea07442f7408da49a0202044c2c1039902060018023178901fe001808e8047000c047801b80fa034cadd801b005a1954011807f2d8e041a03fc05d003600b432a802300fe10e43cf810080ff195401680230036016c03e83370216086c0438105248212cc25b88c709720afc111926d05a65eec1934041855a616200dd5bb027616bc02e84fd00b601f419b80570286086c3f78491008210cc2168439003613fc6329872803714cc26884490a6221c42f3843d139219d4486872d0e5e006c27382c30ed1010602d86550a6600bc10d87ef0286025c05585af00ba13f42688449037a182402b804103e203f405b8927125624a44979217121a26644e580c92832519c396852f2fda179c0c3867510d20f041e38871042e27744e1807f18ba006a03fc60908e615b4c348567096e340492096ea8083016c03e83370caa14cc017821b0fde12440a180970b5e017427e84d108ae11240de860900ae05f40d0984728ce04dc4a08943242e251c49484b11392032405b80bd0e66179c07e8801067a21a44388c89042e27744c2868f0dca0d1c1d2931d30e5008e0cb8161008209540119583043901f6016812d0f46084410540718f46082a036c21b02f20cf49d581ea80b706a4001808f00b65954105405b805a04b4001808f288201463d180d2808707fc00c82012b21010621c814a80470584b3282808007010c011800300da03842db864f0a964dec10a400380064ab410d80430e7a014407c85af072a08cc11384d900ba13f4011805b00d60964b23865502220adc0ff8041018662ec155891d122e260c08f817d03e2105c21c8433085a036c1bd8871013e15bc07d83e70032511a020c0430e7a016c0359647056e07fc12c80230caa0144c3e927105164ec4c68838f03520b243f28863075263ec077804102fa5dec315404180a20e5407c805d09fa1dc401194311282250c4d18923132a01c407580412b210146011805b00d60142036c0032559010e021827680a3579c3264043800604ec02e820b00fe035c11e83b51736024a01cc5a92ecd008e0d7806b000604ec12c808901c216a426c81110102034c119822700ba086c0ae802301f2062c02180db0cbe10e40f8930500a2245cc5d80c30072) (ReplayFast.packedGroup 6 0x7aa005c0030122001c0d7850701c200040d4800b01ae004401083f5015602b410740218006038404880010352001c0d780d70016004428385c3041e0fd2008c015000a59cc24894bb1326266490b892b2466070cc0880f88017000c09d8091000e06bc0058011057a0fd2008c0030122001c0d7800b0afe030c0018015025a001c0d780910016034cba88507044e08cc3d480ef00224b7c29382648023000c0488015000e06bc00580d3000206a409687a901de5d4406b8507044e08cc1fa84e72c92013c00882650426086c6bf812f08820a7c09240118006024400a8007035e002c06980e1025a1ea4077873d2ea2035c283822704665d3c27380332c92013c1328213043658346bf80db025e1104957829f003a190c0108cca80171cf400a98b1056e010c00240078006005400081a901220384003801100f2002a008c21b0892134409d80d30522023c0158055002a04b427c85a902ba0a94c4f805f01b6245c48c891b133e557c4cb923307ea0044012c00300561344113809104665b0423085e7092219d4434803b01861a14077883f29661c8c39584370791004606980110a56044406d9469049a586c24880eb0ab6626a003c00301c200040d48015000e00940478091005a00bc24881b300a500be00180e10002005400380250122023c016941101a6182409682270466512c2b887ad01b6530432f82e705c642dc9928843295d00b601380d3043603ac0ac8055035214cc00a812d09a211240678239054a627ca15978b2f5e036c48e89171232246c48f867509220d1c24a883f129e557c49492330a3e1cac1ea826102361992013c00300f20242012c00301220fd4005d4110009001e9268003000206a401780e10a6602ac048800701f2129c06b83ad0c6e04fa003c0e1000206a4061803101a60af439e84e70a6602ac08c884d0436006c03487e7067a0a7ca2c8cb28003000c00580d3004a04ec00080f9012e03840a1802d041600540968007035e16a411380cf04720244119803501d6112cb2a808f09b2009c02580c3054208ac9cf81211226246448d891f02fa060442a8733125248cc28f80d7006e036c32f806c806f13649cf818d0b52048401381430c6a119c9af83f325061ffcaa640358006000407c8007035e00b41058015025a13e426f802502760244113823301c2013428194c123e612741b8817d01ee62042ad856b06da42dc1c3825b0e7a36244ed8231022a1534c5685752e42148c31a827f01b5002e0018007035e009409d800101f20384016820b012252d40a18015025a13e42d482332f360adca08835f075200140be9417001624fc06d89d500710006001802d04160054048800101aa0d7c0c98004800300b410580e1000e0094b2a813b035e00d4b2a821b07ea000c0699655011e13640ac8227012208cc00a812d0096030c115891d129e137c48c89290542009c48b891f007e000407e819101b6020448d9233130616a40c980370cbe07c42f096b7082e14ac25e96f9078a11aa01fc0d30946004201bc00302b2136402a80d30232005409685a9044e033c11c8091046603ac22597490a3e232439687330096030c10d838d067a00dc2f3811b10d25a8c05440378bae14d41f483eb08320422016c003000e06bc0708025027600b404780270b52086c05a863501b618dc06b81d7122e056402a84d7044e0244119803f01f200d40c980eb05f600da01fc00300aa024490b94c9282e05f41d491f31fde03ac01bd54b025900d6001809123e6504404e402d89c21d2400180912642634c04c80d2804b001c0708003035e02440128031011e015426c802d006a03ac01b942702224fc407c80c3043662ec0c8891701b6485cba484391736197c18f81f1025a05f43979431122a082a01bc003012216a406b80050c6e00549ca820b01860bbc10d403580060244a0880248063000c9908090804b034c01280150012082a016c153072a509c06b402581a603b409680d301c600463d480ee800f000c04882270466141c003812d2e960094008854f2ea2014410586e110f1004600182330122001cba5802501a604b40388003027608cc04880072e960094008808f004e03840ac84d901a6141c113804b1b12030c2d385c3054208ac07c89171232246c04b8121242e24a4919802d10e614ac2f3826b011500b600180910a0e0384003812d2e9608cc012813b0022023c6c485c3044e012c26f815901d603bc14180a90d8605e41048bb2804b0b740024011800600dc27080910a0e089c11980d32caa00443a380ee80231ed410540078006024417580070022023cbc782f48023000c048850705c25d7400180e1000e023c04895c901ae054c00a820b05ee135c07c81cb272a036c06180f506fd001e00184e131a60242001c05d0062001c00181ae800f034c003805d01260042003c02500fe139492080c3000e00d401285b700fe13940239351069e00b409d403580fe0094008867502060bfa016c21b067a0044156807f004a1d2415a8cb7088a499cb3186b70cda55bca3d4007804a01fc10d864f09ca004402e872f00d657cc0168827028a001c0d8816900ae581c05d402d80fe0094af984e5248201fc0129351027606a42db821b09ca011c4d9864f00220174397874901860d3c34582ad067a015c15a8cb7325a0bb435e866d270a))) (q (q (ReplayFast.packedGroup 5 0x2e10d8005801606a40008003000a030c00880d30d66321c0784011800606f400581a905e6026c00280c3249a0e12005c233044e000c00280c30016000426e9407007a151c238869f2722078a005c0050186000426e800300164904078400b800a030c0de93b507e900160de8001002208cc001801b001600549b680050a060b6405c400b8002005c0de8013001603e2009c0010022005c04781510416000c00d80f10a120b8408c80132dca4cc49ee807b0032020a009c02904ce24744a780030a120b8415582270466601c0d4868b2476068c1a586d32c9e105400e81f5002601d200dc021002f000492280118406000c00b802300220b140d4801b0135004601180d308360a7c00b813b067a05340018001037a004407c8025057a043c65781af00de060464e8c46804b034c001809b041606a4af981b6802305a42de8be70022110404d865926aa06a2011c031002f00040de80170042023c155813b067a053400180010406008c5de802517ce107c06d865903a62faa012c001037a0c5ca60800b06b20012011c13b029a5becc5e8349069e0e4c64283610fb21804327865901b622ec20f8510804306f41fa401782e6002e0058151011d002e1198003044e0fd400b801509c6001428194c10016073c0d481c104a5005e04780290556089c0018233041603c413382e10a124f74998891d00f64f5c00b800f129e260c0d380210276152c0b38bca8043000c998804905c2089c119833d12ba036cafb93c9064a06e4077401185b6063c011400b8b7a140ca6081cf00165d540ea80f10135002e2aa9881092203bc207808e8013172c00040078e920022001c003012100060018091000206a4003809b264213a414b80d731a603c2003c0e1000206a4003800b0022000c048813b2f56023c01581af2bce03e40a385af00b208cc16e80d3002a04b42688449044e08e410d82a500be245c48c899f132e008424896c1014619d401d80c30d0a19f4077975301d613d448687350ee60112010c00309a20244bd5808f035e579c07c8147005608cc16e80d30caa06b410d82a500be245c4cf85af00b200540968449047259cc07584f5121a1cd43998021014e03ba010c00309a20244bd5808f0056034c152805f123648cc48c89970222089c119802d0186008406d93d50a560092016c6a500750086438841d054208ac48e891b130648cc1de85e707d60ea429583390b4a58dc42290b701bd00460018007035e024400a82330016089c008807301f100460018007035e024428381190022139c13282948023000c00381af001604640558091033e195411382332b625e3c85b811502f2) (ReplayFast.packedGroup 4 0x30c11982270006002406d804b00c5001600c81a9001a023c00880d30542005400580d70466089c00080050406086c00d8c6701b6107400b8339003a04ec64281db317a055c0098bfe803b003404784d50016035c000800313d603e406298bb123a260c13483ea802f04b400580d7001206bc06d889f001a023c00080172a2204ea00bc157067a005a00dc21b001a023c00c81a909aa004406982a10016035c0048029000208cc1138005026a058c0b6805f01f204ec48c833d12520d6c295824b0149006600097450009005e5f697e517cd0046005802701ad001610d8005002a04b4077800300f21ea4069400d801a00c4069400d8006000400681a924c2003e00580d6801b004400d40098006002400c8827002e60bc283801d000216dcb19885f11725dfc00784dd0b6e141cb198233002e007c2a39567001a4f8c238401d8042007497781c4803b4bbc00e81c680430bcc00081a9003b043c04d401994ee000200bc233003a067c32b98430a0e006400e819f0cae610c2838017003a008432b85a5022a15bc0cf9843216e5e3a010c01d033e195cc2185070b0a5ada00ec19f0cae610c28396b7033e195c31488b10a0e610c1a1401b85e6026a00cc5792d6d005e2c196b6800b001406b40138a56506a008c21b000a0af406b945d0001)) (q (ReplayFast.packedGroup 2 0x23c00581af09b6035c11e84dd001e5d0c21c80f931a604b439782d50016035c006808f29820c8c075829d0896244c937813a801f003404780050016035c11e84dd000608cc004800f0a120d34b72932f05c24f740598bbe801f2e1406d40098012003a002c00f0002004400280c30e7a0aec18c4011800a) (ReplayFast.packedGroup 0 0x9000a082c000800701a50006002820b0002000c0048005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43143 : (runProg 6 (evenMask 217) (s43143,get4 s43143 0) p43143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s43143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2953 57),Z7035,(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3816,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1572 27),Z5145,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2378,(R Z6320 u104 104),Z2378,Z2378⟩⟩,⟨⟨(R u8 Z356 8),Z3184,Z7228,(R u8 Z356 8)⟩,⟨Z1037,Z4172,Z1037,Z1037⟩,⟨Z1799,Z5350,Z1799,Z1799⟩,⟨Z2554,(R (R Z6733 u4 4) u68 68),Z2554,Z2554⟩⟩,⟨⟨(R Z588 u44 44),(R Z3312 u120 120),(R Z7438 u94 94),(R Z588 u44 44)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4448,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u101 Z1996 101),Z5600,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2661,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z728,Z3602,(R Z7691 u94 94),Z728⟩,⟨(R u27 Z1396 27),Z4964,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),(R (R Z5966 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2824,(R Z6909 u104 104),Z2824,Z2824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u27 Z3014 27) 57),Z7076,(R u65 Z33 65)⟩,⟨Z914,Z3860,Z914,Z914⟩,⟨Z1626,Z5165,Z1626,Z1626⟩,⟨Z2420,(R Z6526 u94 94),Z2420,Z2420⟩⟩,⟨⟨(R u65 Z437 65),Z3233,(R Z7270 u104 104),(R u65 Z437 65)⟩,⟨Z1107,Z4247,Z1107,Z1107⟩,⟨(R u108 Z1852 108),Z5397,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2578,(R (R Z6752 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨Z643,Z3382,Z7474,Z643⟩,⟨(R (R Z1250 u72 72) u120 120),Z4520,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2093 121),Z5677,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2693,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z760,Z3644,(R Z7746 u104 104),Z760⟩,⟨(R u91 Z1428 91),Z5073,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u56 Z2862 56),Z6937,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨Z88,Z3096,(R Z7129 u104 104),Z88⟩,⟨Z935,Z3885,Z935,Z935⟩,⟨(R Z1656 u94 94),Z5202,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2450,(R Z6618 u104 104),Z2450,Z2450⟩⟩,⟨⟨Z486,Z3264,Z7333,Z486⟩,⟨Z1134,Z4312,Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z5443,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2594,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z677,Z3445,(R Z7523 u104 104),Z677⟩,⟨Z1330,Z4596,Z1330,Z1330⟩,⟨(R u108 Z2147 108),Z5752,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u101 Z2740 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z782 8),Z3718,Z7789,(R u8 Z782 8)⟩,⟨Z1504,Z5091,Z1504,Z1504⟩,⟨(R u101 Z2316 101),Z6040,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u56 Z2878 56),Z6976,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R u121 Z3143 121),Z7164,(R (R Z294 u69 69) u72 72)⟩,⟨Z989,Z4104,Z989,Z989⟩,⟨Z1737,Z5278,Z1737,Z1737⟩,⟨(R Z2485 u104 104),(R (R Z6715 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),Z3280,(R Z7376 u104 104),(R u27 Z522 27)⟩,⟨Z1184,Z4380,Z1184,Z1184⟩,⟨(R u101 Z1938 101),Z5479,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2645,(R (R Z6790 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z699,Z3540,Z7648,Z699⟩,⟨(R u91 Z1379 91),Z4672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2191 u44 44),Z5800,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2797,(R (R Z6881 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z813,Z3763,(R Z7817 u104 104),Z813⟩,⟨Z1520,Z5113,Z1520,Z1520⟩,⟨Z2351,(R Z6138 u104 104),Z2351,Z2351⟩,⟨(R u121 Z2935 121),Z7005,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2973 121),Z7041,(R u1 Z15 1)⟩,⟨Z896,Z3828,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5149,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2382,(R Z6370 u104 104),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z363 8),Z3195,(R Z7242 u94 94),(R u8 Z363 8)⟩,⟨(R Z1041 u68 68),Z4192,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1813,Z5360,Z1813,Z1813⟩,⟨Z2559,(R (R Z6738 u4 4) u68 68),Z2559,Z2559⟩⟩,⟨⟨Z592,(R Z3316 u120 120),(R Z7445 u104 104),Z592⟩,⟨(R u56 Z1216 56),Z4468,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2000 101),Z5611,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2665 56),(R (R Z6826 u4 4) u68 68),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z737,Z3615,(R Z7696 u94 94),Z737⟩,⟨(R u27 Z1400 27),Z5057,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),(R (R Z5971 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2847,Z6915,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 (R u91 Z3040 91) 121),Z7090,(R u1 Z41 1)⟩,⟨Z922,Z3864,Z922,Z922⟩,⟨Z1631,Z5175,Z1631,Z1631⟩,⟨Z2431,Z6548,Z2431,Z2431⟩⟩,⟨⟨Z455,Z3240,Z7282,Z455⟩,⟨Z1111,Z4260,Z1111,Z1111⟩,⟨(R u37 Z1875 37),Z5405,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2582,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2582,Z2582⟩⟩,⟨⟨Z660,Z3415,Z7478,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4536,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,Z5695,Z2112,Z2112⟩,⟨(R Z2698 u120 120),(R (R Z6845 u4 4) u68 68),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z765,Z3661,Z7758,Z765⟩,⟨Z1447,Z5078,Z1447,Z1447⟩,⟨(R u37 Z2278 37),(R (R Z6010 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u56 Z2866 56),Z6942,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3105,Z7140,(R u65 Z125 65)⟩,⟨(R u27 Z945 27),Z4052,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5212,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2457 u44 44),(R Z6628 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z498,Z3268,(R Z7347 u94 94),Z498⟩,⟨Z1148,Z4328,Z1148,Z1148⟩,⟨(R u37 Z1906 37),Z5455,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2618,(R (R Z6776 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨Z681,Z3467,(R Z7531 u104 104),Z681⟩,⟨(R Z1354 u94 94),Z4616,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2155 108),Z5765,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2753,(R (R Z6869 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u8 Z788 8),Z3742,(R Z7804 u104 104),(R u8 Z788 8)⟩,⟨Z1508,Z5096,Z1508,Z1508⟩,⟨Z2325,(R Z6060 u94 94),Z2325,Z2325⟩,⟨(R u56 Z2882 56),Z6980,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3158,(R Z7177 u94 94),(R Z298 u69 69)⟩,⟨(R Z1012 u4 4),Z4124,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1759,Z5297,Z1759,Z1759⟩,⟨(R u121 Z2516 121),(R (R (R Z6720 u4 4) u68 68) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z541 91),(R u56 Z3284 56),Z7386,(R u91 Z541 91)⟩,⟨(R u85 Z1189 85),Z4396,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1957 u104 104),Z5491,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2649,(R (R (R Z6795 u4 4) u68 68) u94 94),Z2649,Z2649⟩⟩,⟨⟨Z706,Z3568,Z7655,Z706⟩,⟨(R u91 Z1383 91),Z4692,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),Z5846,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z2802 u120 120),Z6889,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z822,Z3776,Z7841,Z822⟩,⟨Z1525,Z5117,Z1525,Z1525⟩,⟨Z2355,Z6168,Z2355,Z2355⟩,⟨(R u121 Z2941 121),(R Z7013 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2977 121),Z7053,(R u65 Z21 65)⟩,⟨Z904,Z3833,Z904,Z904⟩,⟨(R u91 Z1596 91),Z5154,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2395,Z6456,Z2395,Z2395⟩⟩,⟨⟨(R u8 Z373 8),Z3205,Z7251,(R u8 Z373 8)⟩,⟨(R u85 Z1073 85),Z4208,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1818,Z5375,Z1818,Z1818⟩,⟨Z2565,(R (R Z6743 u4 4) u68 68),Z2565,Z2565⟩⟩,⟨⟨(R u108 Z604 108),Z3337,Z7452,(R u108 Z604 108)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4484,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u56 Z2028 56),Z5651,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨Z2676,(R (R (R (R Z6831 u4 4) u68 68) u94 94) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z751,Z3620,(R Z7721 u94 94),Z751⟩,⟨(R u27 Z1404 27),Z5063,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),(R (R Z5982 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z2853 u120 120),(R Z6921 u94 94),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3074,Z7109,(R u1 Z45 1)⟩,⟨Z927,Z3874,Z927,Z927⟩,⟨Z1642,Z5180,Z1642,Z1642⟩,⟨Z2435,Z6560,Z2435,Z2435⟩⟩,⟨⟨Z475,Z3247,(R Z7296 u94 94),Z475⟩,⟨Z1115,Z4276,Z1115,Z1115⟩,⟨(R u37 Z1888 37),Z5433,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2586,(R (R Z6761 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨(R Z669 u69 69),Z3432,Z7502,(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4556,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,Z5710,Z2134,Z2134⟩,⟨(R u37 Z2708 37),(R (R Z6850 u4 4) u68 68),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z771,Z3668,Z7765,Z771⟩,⟨(R Z1473 u21 21),Z5082,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2287 37),(R (R Z6018 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u56 Z2870 56),(R Z6948 u94 94),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u57 Z3116 57),(R Z7146 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z4068,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5216,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2465,Z6676,Z2465,Z2465⟩⟩,⟨⟨Z506,(R u56 Z3272 56),(R Z7354 u104 104),Z506⟩,⟨(R u85 Z1175 85),Z4348,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1910 37),Z5463,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2626,(R (R Z6781 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z685,Z3508,(R Z7543 u104 104),Z685⟩,⟨(R u27 Z1363 27),Z4640,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2159 108),Z5771,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2762,(R (R Z6873 u4 4) u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z795 8),Z3749,(R Z7809 u104 104),(R u8 Z795 8)⟩,⟨Z1512,Z5101,Z1512,Z1512⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨(R u57 Z2916 57),(R Z6988 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨Z326,Z3174,Z7190,Z326⟩,⟨Z1016,Z4140,Z1016,Z1016⟩,⟨Z1763,Z5315,Z1763,Z1763⟩,⟨(R u121 Z2529 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3296,Z7405,(R u91 Z550 91)⟩,⟨Z1199,Z4416,Z1199,Z1199⟩,⟨(R u37 Z1962 37),Z5508,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2653 56),(R (R Z6800 u4 4) u68 68),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z715,Z3575,(R Z7664 u104 104),Z715⟩,⟨(R u91 Z1388 91),Z4724,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z5854,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2806,Z6895,Z2806,Z2806⟩⟩,⟨⟨(R Z828 u72 72),Z3784,Z7850,(R Z828 u72 72)⟩,⟨(R u27 Z1558 27),Z5128,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2365,Z6232,Z2365,Z2365⟩,⟨(R u121 Z2945 121),Z7023,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2981 121),Z7062,(R u65 Z26 65)⟩,⟨Z908,Z3841,Z908,Z908⟩,⟨Z1608,Z5159,Z1608,Z1608⟩,⟨Z2406,(R Z6494 u94 94),Z2406,Z2406⟩⟩,⟨⟨(R u1 Z415 1),(R Z3209 u94 94),(R Z7266 u104 104),(R u1 Z415 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4228,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1830,Z5381,Z1830,Z1830⟩,⟨Z2571,(R (R Z6747 u4 4) u68 68),Z2571,Z2571⟩⟩,⟨⟨Z618,Z3375,(R Z7464 u104 104),Z618⟩,⟨Z1232,Z4504,Z1232,Z1232⟩,⟨Z2064,Z5666,Z2064,Z2064⟩,⟨Z2683,(R (R (R Z6836 u4 4) u68 68) u94 94),Z2683,Z2683⟩⟩,⟨⟨Z755,Z3637,(R Z7742 u104 104),Z755⟩,⟨(R u91 Z1424 91),Z5067,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),(R (R Z5992 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2857 u120 120),Z6927,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u108 Z3090 108),Z7114,(R u65 Z69 65)⟩,⟨Z931,Z3881,Z931,Z931⟩,⟨Z1652,Z5190,Z1652,Z1652⟩,⟨Z2443,Z6596,Z2443,Z2443⟩⟩,⟨⟨Z482,Z3259,Z7303,Z482⟩,⟨(R u85 Z1127 85),Z4292,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1892 101),Z5438,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2590,(R (R Z6767 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z673,Z3437,Z7510,Z673⟩,⟨Z1307,Z4580,Z1307,Z1307⟩,⟨(R Z2140 u44 44),Z5736,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u101 Z2732 101),(R (R Z6854 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z775,Z3708,(R Z7773 u104 104),Z775⟩,⟨(R Z1496 u94 94),Z5087,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z2307 101),(R (R Z6026 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u56 Z2874 56),(R Z6971 u94 94),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u121 Z3136 121),(R Z7150 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),Z4084,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5261,Z1726,Z1726⟩,⟨(R u108 Z2473 108),Z6700,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z510,Z3276,(R Z7372 u104 104),Z510⟩,⟨Z1180,Z4364,Z1180,Z1180⟩,⟨(R u37 Z1914 37),Z5468,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2639,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2639,Z2639⟩⟩,⟨⟨Z689,Z3514,(R Z7640 u94 94),Z689⟩,⟨(R u27 Z1372 27),Z4656,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2168,Z5782,Z2168,Z2168⟩,⟨Z2771,(R (R Z6877 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z806,Z3756,(R Z7813 u104 104),Z806⟩,⟨Z1516,Z5107,Z1516,Z1516⟩,⟨Z2342,Z6094,Z2342,Z2342⟩,⟨(R u121 Z2931 121),Z6997,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3180,Z7196,(R (R Z349 u69 69) u72 72)⟩,⟨Z1028,Z4156,Z1028,Z1028⟩,⟨Z1787,Z5324,Z1787,Z1787⟩,⟨Z2547,(R (R Z6729 u4 4) u68 68),Z2547,Z2547⟩⟩,⟨⟨(R u91 Z558 91),Z3303,Z7428,(R u91 Z558 91)⟩,⟨(R u8 Z1207 8),Z4432,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1972 37),Z5545,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2657,(R (R Z6805 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R Z722 u94 94),Z3593,Z7682,(R Z722 u94 94)⟩,⟨(R u91 Z1392 91),Z4922,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),(R (R Z5956 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u56 Z2811 56),Z6902,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z859 65),Z3792,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5135,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2371,Z6304,Z2371,Z2371⟩,⟨(R u57 Z2949 57),Z7030,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2954 57),Z7036,(R u1 Z6 1)⟩,⟨Z883,Z3817,Z883,Z883⟩,⟨(R u91 Z1580 91),Z5146,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2379,Z6328,Z2379,Z2379⟩⟩,⟨⟨(R u8 Z357 8),Z3186,(R Z7230 u104 104),(R u8 Z357 8)⟩,⟨(R Z1038 u68 68),Z4180,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1801,Z5354,Z1801,Z1801⟩,⟨Z2556,(R (R Z6734 u4 4) u68 68),Z2556,Z2556⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3313,(R Z7440 u94 94),(R (R Z589 u4 4) u44 44)⟩,⟨Z1212,Z4452,Z1212,Z1212⟩,⟨(R u101 Z1997 101),Z5606,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2662,(R (R Z6823 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨Z731,Z3603,(R Z7693 u94 94),Z731⟩,⟨(R u27 Z1397 27),Z4988,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),(R (R Z5968 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2832,Z6911,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z3015 27) 57),Z7078,(R (R u65 Z34 65) u69 69)⟩,⟨Z918,Z3861,Z918,Z918⟩,⟨Z1628,Z5169,Z1628,Z1628⟩,⟨Z2427,(R Z6528 u94 94),Z2427,Z2427⟩⟩,⟨⟨(R u65 Z441 65),Z3234,(R Z7271 u104 104),(R u65 Z441 65)⟩,⟨Z1108,Z4248,Z1108,Z1108⟩,⟨(R u108 Z1858 108),Z5400,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2579,(R (R (R Z6753 u4 4) u68 68) u94 94),Z2579,Z2579⟩⟩,⟨⟨Z647,Z3386,Z7475,Z647⟩,⟨(R (R Z1251 u72 72) u120 120),Z4524,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2096 121),Z5678,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2694 u120 120),(R (R Z6842 u4 4) u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z761,Z3645,(R Z7747 u104 104),Z761⟩,⟨(R u91 Z1429 91),Z5074,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u56 Z2863 56),(R Z6938 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u108 Z3097 108),Z7132,(R u1 Z101 1)⟩,⟨Z936,Z3886,Z936,Z936⟩,⟨Z1657,Z5205,Z1657,Z1657⟩,⟨Z2451,(R Z6620 u104 104),Z2451,Z2451⟩⟩,⟨⟨Z488,Z3265,(R Z7335 u104 104),Z488⟩,⟨Z1137,Z4319,Z1137,Z1137⟩,⟨(R u101 Z1899 101),Z5452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2600,(R (R Z6773 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨Z678,Z3446,Z7525,Z678⟩,⟨Z1331,Z4600,Z1331,Z1331⟩,⟨Z2148,Z5756,Z2148,Z2148⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z784,Z3719,Z7791,Z784⟩,⟨Z1505,Z5092,Z1505,Z1505⟩,⟨(R u101 Z2317 101),Z6044,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u56 Z2879 56),Z6977,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R u121 Z3144 121),Z7165,(R (R Z295 u69 69) u72 72)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,⟨Z1751,Z5282,Z1751,Z1751⟩,⟨(R u57 Z2490 57),(R (R Z6716 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u27 Z528 27),(R u56 Z3281 56),Z7383,(R u27 Z528 27)⟩,⟨(R u85 Z1186 85),Z4384,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1939 101),Z5481,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2646,(R (R Z6791 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z701,Z3543,Z7649,Z701⟩,⟨(R u91 Z1380 91),Z4676,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z5805,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2798,(R (R Z6882 u4 4) u68 68),Z2798,Z2798⟩⟩,⟨⟨Z815,Z3764,Z7836,Z815⟩,⟨Z1521,Z5114,Z1521,Z1521⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R u121 Z2936 121),(R Z7010 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2974 121),(R Z7042 u94 94),(R u1 Z16 1)⟩,⟨Z897,Z3829,Z897,Z897⟩,⟨(R u91 Z1590 91),Z5150,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2388,(R Z6372 u104 104),Z2388,Z2388⟩⟩,⟨⟨(R u8 Z367 8),Z3196,(R Z7245 u94 94),(R u8 Z367 8)⟩,⟨(R u85 Z1069 85),Z4196,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1814,Z5361,Z1814,Z1814⟩,⟨Z2560,(R (R Z6739 u4 4) u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u108 Z595 108),Z3317,Z7447,(R u108 Z595 108)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4472,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z2009 u104 104),Z5612,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 Z2666 56),(R (R Z6827 u4 4) u68 68),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z739,Z3616,(R Z7701 u94 94),Z739⟩,⟨(R u27 Z1401 27),Z5058,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),(R (R Z5972 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2849,Z6916,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u91 Z3041 91) 121),Z7092,(R u1 Z42 1)⟩,⟨Z924,Z3866,Z924,Z924⟩,⟨Z1632,Z5176,Z1632,Z1632⟩,⟨Z2432,Z6554,Z2432,Z2432⟩⟩,⟨⟨Z459,Z3241,Z7286,Z459⟩,⟨Z1112,Z4264,Z1112,Z1112⟩,⟨(R u37 Z1878 37),Z5409,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2583,(R (R Z6758 u4 4) u68 68),Z2583,Z2583⟩⟩,⟨⟨(R Z665 u69 69),Z3417,Z7482,(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4544,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,Z5699,Z2117,Z2117⟩,⟨(R Z2699 u120 120),(R (R Z6846 u4 4) u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z766,Z3663,Z7762,Z766⟩,⟨Z1450,Z5079,Z1450,Z1450⟩,⟨(R u37 Z2281 37),(R (R Z6012 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u56 Z2867 56),Z6943,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 Z3106 57),Z7141,(R u65 Z126 65)⟩,⟨(R u27 Z954 27),Z4056,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5213,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2460 u44 44),Z6660,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z499,(R u56 Z3269 56),(R Z7349 u94 94),Z499⟩,⟨(R Z1169 u21 21),Z4332,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1907 37),Z5457,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2619,(R (R Z6777 u4 4) u68 68),Z2619,Z2619⟩⟩,⟨⟨Z682,Z3469,(R Z7540 u104 104),Z682⟩,⟨(R Z1355 u94 94),Z4620,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2156 108),Z5766,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u56 Z2755 56),(R (R Z6870 u4 4) u68 68),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u8 Z791 8),Z3745,(R Z7806 u104 104),(R u8 Z791 8)⟩,⟨Z1509,Z5097,Z1509,Z1509⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R u56 Z2884 56),(R Z6982 u94 94),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩⟩,⟨⟨⟨Z300,Z3167,Z7178,Z300⟩,⟨(R Z1013 u4 4),Z4128,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1760,Z5301,Z1760,Z1760⟩,⟨(R u121 Z2519 121),(R (R Z6721 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3291,Z7399,(R u91 Z544 91)⟩,⟨(R u85 Z1190 85),Z4400,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1959 37),Z5493,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2650,(R (R Z6796 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨Z708,Z3569,(R Z7661 u104 104),Z708⟩,⟨(R u91 Z1384 91),Z4700,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z5850,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z2803 u120 120),(R Z6890 u94 94),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z825 u72 72),Z3778,Z7845,(R Z825 u72 72)⟩,⟨Z1526,Z5120,Z1526,Z1526⟩,⟨Z2358,(R Z6202 u104 104),Z2358,Z2358⟩,⟨(R u121 Z2942 121),(R Z7014 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2978 121),Z7056,(R u65 Z22 65)⟩,⟨Z905,Z3835,Z905,Z905⟩,⟨(R u91 Z1597 91),Z5155,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2401,(R Z6464 u104 104),Z2401,Z2401⟩⟩,⟨⟨Z406,(R Z3206 u94 94),Z7253,Z406⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4212,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1819,Z5376,Z1819,Z1819⟩,⟨Z2567,(R (R Z6744 u4 4) u68 68),Z2567,Z2567⟩⟩,⟨⟨(R u108 Z607 108),Z3339,(R Z7453 u104 104),(R u108 Z607 108)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4488,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u8 Z2029 8),Z5661,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2677,(R (R (R Z6833 u4 4) u68 68) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z752,Z3632,Z7737,Z752⟩,⟨(R u91 Z1421 91),Z5064,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),(R (R Z5984 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z2854 u120 120),Z6922,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3075 u44 44),(R Z7110 u104 104),(R u65 Z66 65)⟩,⟨Z928,Z3875,Z928,Z928⟩,⟨Z1649,Z5181,Z1649,Z1649⟩,⟨Z2437,Z6564,Z2437,Z2437⟩⟩,⟨⟨Z478,Z3251,Z7297,Z478⟩,⟨(R u85 Z1122 85),Z4280,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1889 101),Z5434,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2587,(R (R Z6762 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨(R Z670 u69 69),Z3433,(R Z7504 u104 104),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4564,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,Z5711,Z2135,Z2135⟩,⟨(R u37 Z2712 37),(R (R Z6851 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z772,Z3670,Z7766,Z772⟩,⟨(R u85 Z1487 85),Z5083,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2290 37),(R (R Z6020 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u56 Z2871 56),Z6949,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u57 Z3118 57),(R Z7147 u104 104),(R Z139 u68 68)⟩,⟨(R u91 Z971 91),Z4072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5219,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2467 108),Z6680,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z507,(R u56 Z3273 56),Z7356,Z507⟩,⟨(R u85 Z1176 85),Z4352,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1911 37),Z5464,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2627,(R (R (R Z6782 u4 4) u68 68) u94 94),Z2627,Z2627⟩⟩,⟨⟨Z686,Z3509,(R Z7544 u104 104),Z686⟩,⟨(R u27 Z1364 27),Z4644,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2160,Z5774,Z2160,Z2160⟩,⟨(R u56 Z2764 56),(R (R Z6874 u4 4) u68 68),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u8 Z797 8),Z3750,(R Z7810 u104 104),(R u8 Z797 8)⟩,⟨Z1513,Z5103,Z1513,Z1513⟩,⟨Z2339,Z6084,Z2339,Z2339⟩,⟨(R u57 Z2923 57),(R Z6990 u94 94),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨Z343,Z3176,(R Z7191 u94 94),Z343⟩,⟨Z1019,Z4144,Z1019,Z1019⟩,⟨Z1765,Z5317,Z1765,Z1765⟩,⟨Z2537,(R (R Z6726 u4 4) u68 68),Z2537,Z2537⟩⟩,⟨⟨(R u91 Z554 91),Z3297,Z7424,(R u91 Z554 91)⟩,⟨Z1201,Z4420,Z1201,Z1201⟩,⟨(R u37 Z1969 37),Z5535,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2654 56),(R (R Z6802 u4 4) u68 68),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z718 u94 94),Z3577,(R Z7665 u104 104),(R Z718 u94 94)⟩,⟨(R u91 Z1389 91),Z4728,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z5860,Z2222,Z2222⟩,⟨(R u56 Z2807 56),Z6897,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R Z829 u72 72),Z3786,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1559 27),Z5129,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2367,(R Z6262 u104 104),Z2367,Z2367⟩,⟨Z2946,Z7024,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2982 121),Z7070,(R u65 Z27 65)⟩,⟨Z909,Z3854,Z909,Z909⟩,⟨Z1620,Z5162,Z1620,Z1620⟩,⟨Z2414,(R Z6496 u94 94),Z2414,Z2414⟩⟩,⟨⟨(R u1 Z417 1),(R Z3210 u94 94),(R Z7267 u104 104),(R u1 Z417 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4232,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1842 u4 4) u44 44),Z5383,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2573,(R (R Z6748 u4 4) u68 68),Z2573,Z2573⟩⟩,⟨⟨Z621,Z3376,(R Z7465 u104 104),Z621⟩,⟨Z1238,Z4508,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z5670,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2687,(R (R (R Z6837 u4 4) u68 68) u94 94),Z2687,Z2687⟩⟩,⟨⟨Z757,Z3639,(R Z7743 u104 104),Z757⟩,⟨(R u91 Z1425 91),Z5070,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2858,Z6928,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u108 Z3092 108),Z7115,(R u65 Z70 65)⟩,⟨Z932,Z3882,Z932,Z932⟩,⟨(R Z1653 u94 94),Z5191,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2444,(R Z6606 u104 104),Z2444,Z2444⟩⟩,⟨⟨Z483,Z3260,Z7304,Z483⟩,⟨(R u85 Z1128 85),Z4296,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1894 101),Z5440,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2591,(R (R (R Z6768 u4 4) u68 68) u94 94),Z2591,Z2591⟩⟩,⟨⟨Z674,Z3439,(R Z7512 u94 94),Z674⟩,⟨Z1319,Z4584,Z1319,Z1319⟩,⟨(R Z2141 u44 44),Z5737,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u101 Z2734 101),(R (R Z6855 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z776,Z3713,(R Z7774 u104 104),Z776⟩,⟨Z1501,Z5088,Z1501,Z1501⟩,⟨(R u101 Z2310 101),(R (R Z6028 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u56 Z2875 56),Z6972,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩⟩,⟨⟨⟨Z247,(R u121 Z3137 121),(R Z7151 u104 104),Z247⟩,⟨(R u91 Z980 91),Z4088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1734,Z5274,Z1734,Z1734⟩,⟨(R u108 Z2474 108),Z6702,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z511,Z3277,(R Z7373 u104 104),Z511⟩,⟨Z1181,Z4368,Z1181,Z1181⟩,⟨(R u37 Z1915 37),Z5472,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2641,(R (R Z6787 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨Z690,Z3515,Z7643,Z690⟩,⟨(R u27 Z1374 27),Z4664,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2170,Z5788,Z2170,Z2170⟩,⟨Z2778,(R (R Z6878 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z807,Z3757,(R Z7814 u104 104),Z807⟩,⟨Z1517,Z5108,Z1517,Z1517⟩,⟨Z2345,Z6096,Z2345,Z2345⟩,⟨(R u121 Z2932 121),Z6998,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3181,Z7198,(R (R Z350 u69 69) u72 72)⟩,⟨Z1030,Z4160,Z1030,Z1030⟩,⟨Z1788,Z5328,Z1788,Z1788⟩,⟨Z2548,(R (R Z6730 u4 4) u68 68),Z2548,Z2548⟩⟩,⟨⟨Z560,Z3306,Z7430,Z560⟩,⟨(R u56 Z1208 56),Z4436,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1973 37),Z5571,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2658 56),(R (R (R Z6818 u4 4) u68 68) u94 94),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z723 u94 94),Z3596,Z7683,(R Z723 u94 94)⟩,⟨(R u91 Z1393 91),Z4953,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),(R (R Z5958 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u56 Z2813 56),Z6905,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3810,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1566 27),Z5136,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2374,(R Z6308 u94 94),Z2374,Z2374⟩,⟨(R u57 Z2950 57),Z7031,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2955 57),Z7037,(R u1 Z9 1)⟩,⟨Z892,Z3823,Z892,Z892⟩,⟨(R u91 Z1584 91),Z5147,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2380,Z6332,Z2380,Z2380⟩⟩,⟨⟨(R u8 Z361 8),Z3187,Z7232,(R u8 Z361 8)⟩,⟨(R Z1039 u68 68),Z4184,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1808,Z5356,Z1808,Z1808⟩,⟨Z2557,(R (R Z6736 u4 4) u68 68),Z2557,Z2557⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z3314 u120 120),(R Z7441 u94 94),(R (R Z590 u4 4) u44 44)⟩,⟨(R u8 Z1213 8),Z4460,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1998 101),Z5607,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2663,(R (R Z6824 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z733,Z3613,(R Z7694 u94 94),Z733⟩,⟨(R u27 Z1398 27),Z5010,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R (R Z5969 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2843,Z6912,Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z3029 91) 121),Z7083,Z35⟩,⟨Z920,Z3862,Z920,Z920⟩,⟨Z1629,Z5171,Z1629,Z1629⟩,⟨Z2429,(R Z6538 u104 104),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z443 65),Z3236,Z7279,(R u65 Z443 65)⟩,⟨Z1109,Z4252,Z1109,Z1109⟩,⟨(R (R Z1867 u68 68) u104 104),Z5401,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2580,(R (R Z6754 u4 4) u68 68),Z2580,Z2580⟩⟩,⟨⟨Z654,Z3410,Z7476,Z654⟩,⟨(R (R Z1252 u72 72) u120 120),Z4528,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u121 Z2102 121),Z5691,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2695 u120 120),(R (R Z6843 u4 4) u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z763,Z3647,Z7755,Z763⟩,⟨(R u91 Z1430 91),Z5076,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u56 Z2864 56),Z6940,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u108 Z3098 108),Z7133,(R u1 Z103 1)⟩,⟨(R u27 Z938 27),Z3922,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1658 u94 94),Z5206,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2455,(R Z6622 u104 104),Z2455,Z2455⟩⟩,⟨⟨Z496,(R u56 Z3266 56),Z7337,Z496⟩,⟨Z1140,Z4320,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z5453,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2606,(R (R Z6774 u4 4) u68 68),Z2606,Z2606⟩⟩,⟨⟨Z679,Z3447,Z7526,Z679⟩,⟨Z1347,Z4604,Z1347,Z1347⟩,⟨Z2150,Z5758,Z2150,Z2150⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u8 Z785 8),Z3721,Z7792,(R u8 Z785 8)⟩,⟨Z1506,Z5093,Z1506,Z1506⟩,⟨(R u101 Z2320 101),Z6056,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u56 Z2880 56),Z6978,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R u121 Z3150 121),Z7170,(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1010 u4 4),Z4116,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1752,Z5283,Z1752,Z1752⟩,⟨(R u57 Z2493 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u27 Z531 27),(R u56 Z3282 56),Z7384,(R u27 Z531 27)⟩,⟨(R u85 Z1187 85),Z4388,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1940 101),Z5487,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2647,(R (R Z6792 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z702,Z3564,Z7650,Z702⟩,⟨(R u91 Z1381 91),Z4684,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z5814,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2800 u120 120),(R (R Z6883 u4 4) u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z816,Z3774,Z7837,Z816⟩,⟨Z1523,Z5115,Z1523,Z1523⟩,⟨Z2353,Z6152,Z2353,Z2353⟩,⟨(R u121 Z2939 121),(R Z7011 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2975 121),(R Z7045 u104 104),(R u1 Z18 1)⟩,⟨Z898,Z3830,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5151,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2389,Z6394,Z2389,Z2389⟩⟩,⟨⟨(R u8 Z368 8),Z3198,Z7248,(R u8 Z368 8)⟩,⟨(R u85 Z1070 85),Z4200,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1815,Z5363,Z1815,Z1815⟩,⟨Z2562,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2562,Z2562⟩⟩,⟨⟨(R u108 Z598 108),Z3319,Z7449,(R u108 Z598 108)⟩,⟨(R u8 Z1218 8),Z4476,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u56 (R u8 Z2021 8) 56),Z5635,(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨Z2667,(R (R Z6828 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z740,Z3617,(R Z7719 u94 94),Z740⟩,⟨(R u27 Z1402 27),Z5059,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),(R (R Z5974 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2850,Z6917,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3052,(R Z7107 u94 94),(R u1 Z43 1)⟩,⟨Z925,Z3868,Z925,Z925⟩,⟨Z1640,Z5177,Z1640,Z1640⟩,⟨Z2433,Z6556,Z2433,Z2433⟩⟩,⟨⟨Z471,Z3245,Z7293,Z471⟩,⟨Z1113,Z4268,Z1113,Z1113⟩,⟨(R u37 Z1879 37),Z5431,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2584,(R (R Z6759 u4 4) u68 68),Z2584,Z2584⟩⟩,⟨⟨(R Z666 u69 69),Z3418,Z7486,(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4548,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,Z5705,Z2122,Z2122⟩,⟨Z2700,(R (R Z6847 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z768,Z3665,Z7763,Z768⟩,⟨(R Z1469 u21 21),Z5080,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2284 37),(R (R Z6014 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u56 Z2868 56),Z6944,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u57 Z3110 57),Z7143,(R u65 Z127 65)⟩,⟨(R u91 Z964 91),Z4060,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5214,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2461 u44 44),Z6664,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z501,Z3270,(R Z7350 u94 94),Z501⟩,⟨(R Z1170 u21 21),Z4336,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1908 37),Z5458,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2621,(R (R Z6778 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z683,Z3491,(R Z7541 u104 104),Z683⟩,⟨(R Z1356 u94 94),Z4624,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2157 108),Z5768,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2758,(R (R Z6871 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u8 Z792 8),Z3746,(R Z7807 u104 104),(R u8 Z792 8)⟩,⟨Z1510,Z5099,Z1510,Z1510⟩,⟨Z2330,(R Z6070 u104 104),Z2330,Z2330⟩,⟨(R u56 Z2885 56),(R Z6983 u94 94),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3172,(R Z7180 u104 104),(R u8 Z305 8)⟩,⟨(R Z1014 u4 4),Z4132,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1761,Z5310,Z1761,Z1761⟩,⟨(R u121 Z2523 121),(R (R Z6722 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u91 Z546 91),Z3293,Z7401,(R u91 Z546 91)⟩,⟨Z1193,Z4404,Z1193,Z1193⟩,⟨(R u37 Z1960 37),Z5500,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2651,(R (R Z6797 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨Z710,Z3570,(R Z7662 u104 104),Z710⟩,⟨(R u91 Z1385 91),Z4704,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),Z5851,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2804,Z6891,Z2804,Z2804⟩⟩,⟨⟨Z826,Z3780,Z7847,Z826⟩,⟨Z1553,Z5126,Z1553,Z1553⟩,⟨Z2361,Z6226,Z2361,Z2361⟩,⟨(R u121 Z2943 121),(R Z7015 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2979 121),(R Z7057 u94 94),(R u65 Z23 65)⟩,⟨Z906,Z3839,Z906,Z906⟩,⟨(R u91 Z1598 91),Z5156,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2403,Z6480,Z2403,Z2403⟩⟩,⟨⟨(R u1 Z408 1),(R Z3207 u94 94),Z7254,(R u1 Z408 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4216,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1821,Z5377,Z1821,Z1821⟩,⟨Z2568,(R (R Z6745 u4 4) u68 68),Z2568,Z2568⟩⟩,⟨⟨(R u108 Z610 108),Z3341,(R Z7462 u104 104),(R u108 Z610 108)⟩,⟨Z1228,Z4492,Z1228,Z1228⟩,⟨(R u56 (R u8 Z2030 8) 56),Z5664,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨Z2681,(R (R (R Z6834 u4 4) u68 68) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z753,Z3633,Z7738,Z753⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),(R (R (R Z5988 u4 4) u68 68) u94 94),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z2855 u120 120),(R Z6924 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3076 u44 44),Z7112,(R u65 Z67 65)⟩,⟨Z929,Z3879,Z929,Z929⟩,⟨Z1650,Z5182,Z1650,Z1650⟩,⟨Z2438,(R Z6570 u104 104),Z2438,Z2438⟩⟩,⟨⟨Z480,Z3257,(R Z7299 u104 104),Z480⟩,⟨(R u85 Z1124 85),Z4284,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1890 101),Z5436,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2588,(R (R Z6763 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨Z671,Z3434,Z7506,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4568,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R u37 Z2714 37),(R (R Z6852 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z773,Z3706,Z7767,Z773⟩,⟨(R u85 Z1488 85),Z5085,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u37 Z2291 37),(R (R Z6022 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u56 Z2872 56),(R Z6951 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u57 Z3123 57),(R Z7148 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),Z4076,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5221,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2468 108),Z6692,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z508,Z3274,(R Z7362 u104 104),Z508⟩,⟨(R u85 Z1177 85),Z4360,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1912 37),Z5465,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2630,(R (R Z6783 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨Z687,Z3510,Z7562,Z687⟩,⟨(R u27 Z1365 27),Z4648,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2161,Z5776,Z2161,Z2161⟩,⟨(R u56 Z2766 56),(R (R Z6875 u4 4) u68 68),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z800,Z3752,(R Z7811 u104 104),Z800⟩,⟨Z1514,Z5105,Z1514,Z1514⟩,⟨Z2340,Z6088,Z2340,Z2340⟩,⟨(R u57 Z2929 57),(R Z6993 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3178,Z7192,(R (R Z347 u69 69) u72 72)⟩,⟨Z1022,Z4148,Z1022,Z1022⟩,⟨Z1773,Z5320,Z1773,Z1773⟩,⟨Z2541,(R (R Z6727 u4 4) u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u91 Z555 91),Z3300,Z7425,(R u91 Z555 91)⟩,⟨Z1202,Z4424,Z1202,Z1202⟩,⟨(R u37 Z1970 37),Z5543,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2655,(R (R Z6803 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R Z720 u94 94),Z3589,(R Z7666 u104 104),(R Z720 u94 94)⟩,⟨(R u91 Z1390 91),Z4732,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2250 108),Z5872,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u56 Z2808 56),Z6898,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z830,Z3787,Z830,Z830⟩,⟨(R u27 Z1560 27),Z5131,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2368,(R Z6264 u104 104),Z2368,Z2368⟩,⟨(R u57 Z2947 57),Z7026,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z3003 27) 57),(R Z7071 u94 94),(R u65 Z31 65)⟩,⟨Z911,Z3858,Z911,Z911⟩,⟨Z1621,Z5163,Z1621,Z1621⟩,⟨Z2417,(R Z6512 u94 94),Z2417,Z2417⟩⟩,⟨⟨Z429,Z3211,(R Z7268 u104 104),Z429⟩,⟨Z1095,Z4236,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z5384,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2574,(R (R Z6749 u4 4) u68 68),Z2574,Z2574⟩⟩,⟨⟨Z640,Z3378,(R Z7466 u104 104),Z640⟩,⟨(R Z1248 u72 72),Z4512,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2070 57),Z5671,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2688,(R (R (R Z6838 u4 4) u68 68) u94 94),Z2688,Z2688⟩⟩,⟨⟨Z758,Z3641,(R Z7744 u104 104),Z758⟩,⟨(R u91 Z1426 91),Z5071,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),(R (R Z5996 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u56 Z2860 56),Z6934,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u108 Z3094 108),Z7116,(R u65 Z71 65)⟩,⟨Z933,Z3883,Z933,Z933⟩,⟨(R Z1654 u94 94),Z5192,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2445,(R Z6614 u104 104),Z2445,Z2445⟩⟩,⟨⟨Z484,Z3262,(R Z7312 u104 104),Z484⟩,⟨(R u85 Z1131 85),Z4304,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1895 101),Z5441,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2592,(R (R Z6769 u4 4) u68 68),Z2592,Z2592⟩⟩,⟨⟨Z675,Z3441,(R Z7516 u94 94),Z675⟩,⟨Z1324,Z4588,Z1324,Z1324⟩,⟨(R u108 Z2144 108),Z5750,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z777,Z3715,(R Z7775 u104 104),Z777⟩,⟨Z1502,Z5089,Z1502,Z1502⟩,⟨(R u101 Z2311 101),Z6032,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u56 Z2876 56),Z6973,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R u121 Z3138 121),Z7160,(R u8 Z261 8)⟩,⟨(R u91 Z982 91),Z4092,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨Z2477,(R (R Z6713 u4 4) u68 68),Z2477,Z2477⟩⟩,⟨⟨Z512,(R u56 Z3278 56),(R Z7374 u104 104),Z512⟩,⟨Z1182,Z4372,Z1182,Z1182⟩,⟨(R u101 Z1936 101),Z5474,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2642,(R (R Z6788 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z691,Z3536,(R Z7644 u104 104),Z691⟩,⟨(R u27 Z1377 27),Z4668,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2181,Z5796,Z2181,Z2181⟩,⟨Z2784,(R (R Z6879 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z809,Z3760,(R Z7815 u104 104),Z809⟩,⟨Z1518,Z5109,Z1518,Z1518⟩,⟨Z2348,Z6100,Z2348,Z2348⟩,⟨(R u121 Z2933 121),Z7000,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3182,Z7205,(R Z352 u69 69)⟩,⟨Z1033,Z4164,Z1033,Z1033⟩,⟨Z1791,Z5334,Z1791,Z1791⟩,⟨Z2551,(R (R Z6731 u4 4) u68 68),Z2551,Z2551⟩⟩,⟨⟨Z565,Z3309,Z7432,Z565⟩,⟨(R u8 Z1209 8),Z4440,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1974 37),Z5587,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2659 56),(R (R Z6819 u4 4) u68 68),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z724,Z3598,Z7685,Z724⟩,⟨Z1394,Z4954,Z1394,Z1394⟩,⟨(R u108 Z2255 108),(R (R Z5960 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u56 Z2815 56),(R Z6906 u94 94),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u65 Z866 65),Z3813,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),Z5137,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2376,Z6312,Z2376,Z2376⟩,⟨(R u57 Z2951 57),Z7032,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2956 57),Z7038,(R u1 Z10 1)⟩,⟨Z894,Z3824,Z894,Z894⟩,⟨(R u91 Z1585 91),Z5148,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2381,Z6340,Z2381,Z2381⟩⟩,⟨⟨(R u8 Z362 8),Z3192,(R Z7238 u94 94),(R u8 Z362 8)⟩,⟨(R Z1040 u68 68),Z4188,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1812,Z5358,Z1812,Z1812⟩,⟨Z2558,(R (R (R Z6737 u4 4) u68 68) u94 94),Z2558,Z2558⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z3315 u120 120),(R Z7442 u94 94),(R (R Z591 u4 4) u44 44)⟩,⟨(R u56 Z1214 56),Z4464,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1999 101),Z5608,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2664 56),(R (R Z6825 u4 4) u68 68),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z735,Z3614,(R Z7695 u94 94),Z735⟩,⟨(R u27 Z1399 27),Z5041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),(R (R Z5970 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2845,Z6913,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 (R u91 Z3038 91) 121),(R Z7087 u104 104),(R u1 Z40 1)⟩,⟨Z921,Z3863,Z921,Z921⟩,⟨Z1630,Z5172,Z1630,Z1630⟩,⟨Z2430,(R Z6540 u104 104),Z2430,Z2430⟩⟩,⟨⟨(R u65 Z450 65),Z3239,Z7280,(R u65 Z450 65)⟩,⟨Z1110,Z4256,Z1110,Z1110⟩,⟨(R u37 Z1873 37),Z5403,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2581,(R (R Z6755 u4 4) u68 68),Z2581,Z2581⟩⟩,⟨⟨Z656,Z3412,Z7477,Z656⟩,⟨(R (R Z1253 u72 72) u120 120),Z4532,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u121 Z2109 121),Z5692,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2696 u120 120),(R (R Z6844 u4 4) u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z764,Z3658,Z7756,Z764⟩,⟨Z1446,Z5077,Z1446,Z1446⟩,⟨Z2276,(R (R Z6006 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u56 Z2865 56),Z6941,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3100,(R Z7137 u104 104),(R u1 Z104 1)⟩,⟨(R u27 Z941 27),Z3930,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,Z5209,Z1659,Z1659⟩,⟨(R Z2456 u44 44),(R Z6624 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z497,Z3267,(R Z7343 u94 94),Z497⟩,⟨(R Z1147 u94 94),Z4324,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5454,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2616,(R (R Z6775 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z680,Z3449,Z7528,Z680⟩,⟨Z1353,Z4612,Z1353,Z1353⟩,⟨(R u108 Z2154 108),Z5759,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u8 Z786 8),Z3722,(R Z7803 u104 104),(R u8 Z786 8)⟩,⟨Z1507,Z5095,Z1507,Z1507⟩,⟨(R u101 Z2322 101),(R Z6058 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u56 Z2881 56),Z6979,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3155,Z7176,(R (R Z297 u69 69) u72 72)⟩,⟨Z1011,Z4120,Z1011,Z1011⟩,⟨Z1758,Z5296,Z1758,Z1758⟩,⟨Z2511,(R (R Z6719 u4 4) u68 68),Z2511,Z2511⟩⟩,⟨⟨(R u27 Z532 27),Z3283,Z7385,(R u27 Z532 27)⟩,⟨(R u85 Z1188 85),Z4392,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1941 101),Z5489,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2648 56),(R (R Z6794 u4 4) u68 68),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z704,Z3566,(R Z7652 u104 104),Z704⟩,⟨(R u91 Z1382 91),Z4688,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),Z5841,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z2801 u120 120),Z6884,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z819,Z3775,Z7839,Z819⟩,⟨Z1524,Z5116,Z1524,Z1524⟩,⟨Z2354,Z6160,Z2354,Z2354⟩,⟨(R u121 Z2940 121),(R Z7012 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2976 121),Z7047,(R u65 Z19 65)⟩,⟨Z901,Z3832,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5152,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2392,Z6454,Z2392,Z2392⟩⟩,⟨⟨(R u8 Z369 8),Z3201,(R Z7249 u104 104),(R u8 Z369 8)⟩,⟨(R u85 Z1072 85),Z4204,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1817,Z5373,Z1817,Z1817⟩,⟨Z2563,(R (R Z6742 u4 4) u68 68),Z2563,Z2563⟩⟩,⟨⟨Z603,Z3321,Z7450,Z603⟩,⟨(R u56 Z1219 56),Z4480,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 (R u8 Z2027 8) 56),Z5637,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨Z2675,(R (R (R Z6829 u4 4) u68 68) u94 94),Z2675,Z2675⟩⟩,⟨⟨Z749,Z3619,(R Z7720 u94 94),Z749⟩,⟨(R u27 Z1403 27),Z5061,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),(R (R Z5976 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2852,Z6920,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3073 u44 44),Z7108,(R u1 Z44 1)⟩,⟨Z926,Z3873,Z926,Z926⟩,⟨Z1641,Z5178,Z1641,Z1641⟩,⟨Z2434,Z6558,Z2434,Z2434⟩⟩,⟨⟨Z472,Z3246,Z7295,Z472⟩,⟨Z1114,Z4272,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z5432,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2585,(R (R Z6760 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨(R Z668 u69 69),Z3420,(R Z7501 u94 94),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4552,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2124,Z5708,Z2124,Z2124⟩,⟨(R u37 Z2703 37),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z770,Z3666,Z7764,Z770⟩,⟨Z1470,Z5081,Z1470,Z1470⟩,⟨(R u37 Z2285 37),(R (R Z6016 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u56 Z2869 56),Z6947,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u57 Z3112 57),Z7144,(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z4064,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5215,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2462 108),Z6668,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z504,Z3271,(R Z7351 u94 94),Z504⟩,⟨Z1173,Z4344,Z1173,Z1173⟩,⟨(R u37 Z1909 37),Z5462,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2623,(R (R Z6779 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z684,Z3495,(R Z7542 u104 104),Z684⟩,⟨(R Z1358 u94 94),Z4628,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2158 108),Z5769,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2760,(R (R Z6872 u4 4) u68 68),Z2760,Z2760⟩⟩,⟨⟨(R u8 Z794 8),Z3747,(R Z7808 u104 104),(R u8 Z794 8)⟩,⟨Z1511,Z5100,Z1511,Z1511⟩,⟨Z2335,(R Z6072 u104 104),Z2335,Z2335⟩,⟨(R u57 Z2915 57),(R Z6986 u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3173,Z7182,(R u8 Z308 8)⟩,⟨(R Z1015 u4 4),Z4136,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1762,Z5314,Z1762,Z1762⟩,⟨(R u121 Z2525 121),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3294,(R Z7403 u104 104),(R u91 Z548 91)⟩,⟨Z1194,Z4412,Z1194,Z1194⟩,⟨(R u37 Z1961 37),Z5507,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2652 56),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z712,Z3572,(R Z7663 u104 104),Z712⟩,⟨(R u91 Z1387 91),Z4708,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z5852,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z2805 u120 120),Z6892,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z827 u72 72),Z3782,Z7849,(R Z827 u72 72)⟩,⟨(R u27 Z1554 27),Z5127,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2362,Z6228,Z2362,Z2362⟩,⟨(R u121 Z2944 121),Z7022,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2980 121),(R Z7060 u104 104),(R u65 Z25 65)⟩,⟨Z907,Z3840,Z907,Z907⟩,⟨Z1606,Z5158,Z1606,Z1606⟩,⟨Z2404,Z6488,Z2404,Z2404⟩⟩,⟨⟨(R u1 Z411 1),(R Z3208 u94 94),(R Z7257 u104 104),(R u1 Z411 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4220,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1824,Z5379,Z1824,Z1824⟩,⟨Z2570,(R (R Z6746 u4 4) u68 68),Z2570,Z2570⟩⟩,⟨⟨(R Z612 u68 68),Z3372,(R Z7463 u104 104),(R Z612 u68 68)⟩,⟨Z1229,Z4496,Z1229,Z1229⟩,⟨(R u56 (R u8 Z2031 8) 56),Z5665,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨Z2682,(R (R (R Z6835 u4 4) u68 68) u94 94),Z2682,Z2682⟩⟩,⟨⟨Z754,Z3635,Z7739,Z754⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),(R (R Z5990 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z2856 u120 120),Z6926,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3077 u44 44),Z7113,(R u65 Z68 65)⟩,⟨Z930,Z3880,Z930,Z930⟩,⟨Z1651,Z5184,Z1651,Z1651⟩,⟨Z2439,Z6592,Z2439,Z2439⟩⟩,⟨⟨Z481,Z3258,Z7301,Z481⟩,⟨(R u85 Z1125 85),Z4288,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),Z5437,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2589,(R (R Z6764 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z672,Z3436,Z7509,Z672⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4572,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2138 u44 44),Z5735,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u101 Z2729 101),(R (R Z6853 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z774,Z3707,(R Z7771 u104 104),Z774⟩,⟨(R u85 Z1493 85),Z5086,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2304 101),(R (R Z6024 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u56 Z2873 56),Z6956,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u121 Z3132 121),(R Z7149 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),Z4080,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨Z2471,Z6696,Z2471,Z2471⟩⟩,⟨⟨Z509,(R u56 Z3275 56),(R Z7371 u104 104),Z509⟩,⟨(R u85 Z1178 85),Z4363,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1913 37),Z5466,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2632,(R (R Z6784 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z688,Z3512,(R Z7633 u94 94),Z688⟩,⟨(R u27 Z1371 27),Z4652,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2163,Z5780,Z2163,Z2163⟩,⟨(R u56 Z2768 56),(R (R Z6876 u4 4) u68 68),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z804,Z3754,(R Z7812 u104 104),Z804⟩,⟨Z1515,Z5106,Z1515,Z1515⟩,⟨Z2341,Z6092,Z2341,Z2341⟩,⟨(R u121 Z2930 121),Z6995,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3179,(R Z7194 u104 104),(R (R Z348 u69 69) u72 72)⟩,⟨Z1026,Z4152,Z1026,Z1026⟩,⟨Z1786,Z5322,Z1786,Z1786⟩,⟨Z2545,(R (R Z6728 u4 4) u68 68),Z2545,Z2545⟩⟩,⟨⟨(R u91 Z557 91),Z3302,(R Z7426 u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1204 8),Z4428,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1971 37),Z5544,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2656,(R (R Z6804 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R Z721 u94 94),Z3591,Z7675,(R Z721 u94 94)⟩,⟨(R u91 Z1391 91),Z4914,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),(R (R Z5954 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u56 Z2810 56),Z6901,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u1 Z840 1),Z3789,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1564 27),Z5132,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2369,Z6288,Z2369,Z2369⟩,⟨(R u57 Z2948 57),Z7027,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z3012 27) 57),(R Z7074 u104 104),(R u65 Z32 65)⟩,⟨Z913,Z3859,Z913,Z913⟩,⟨Z1622,Z5164,Z1622,Z1622⟩,⟨Z2418,(R Z6520 u94 94),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z434 65),Z3219,(R Z7269 u104 104),(R u65 Z434 65)⟩,⟨Z1106,Z4244,Z1106,Z1106⟩,⟨Z1847,Z5388,Z1847,Z1847⟩,⟨Z2577,(R (R Z6750 u4 4) u68 68),Z2577,Z2577⟩⟩,⟨⟨Z642,Z3380,(R Z7467 u104 104),Z642⟩,⟨(R Z1249 u120 120),Z4516,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2086,Z5673,Z2086,Z2086⟩,⟨Z2689,(R (R Z6839 u4 4) u68 68),Z2689,Z2689⟩⟩,⟨⟨Z759,Z3642,(R Z7745 u104 104),Z759⟩,⟨(R u91 Z1427 91),Z5072,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u56 Z2861 56),(R Z6935 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u108 Z3095 108),(R Z7122 u94 94),(R Z87 u68 68)⟩,⟨Z934,Z3884,Z934,Z934⟩,⟨(R Z1655 u94 94),Z5199,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2449,(R Z6616 u104 104),Z2449,Z2449⟩⟩,⟨⟨Z485,Z3263,Z7314,Z485⟩,⟨Z1133,Z4308,Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z5442,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2593,(R (R Z6770 u4 4) u68 68),Z2593,Z2593⟩⟩,⟨⟨Z676,Z3443,(R Z7519 u94 94),Z676⟩,⟨Z1329,Z4592,Z1329,Z1329⟩,⟨(R u108 Z2145 108),Z5751,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u101 Z2738 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z779 8),Z3716,Z7783,(R u8 Z779 8)⟩,⟨Z1503,Z5090,Z1503,Z1503⟩,⟨(R u101 Z2313 101),Z6038,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u56 Z2877 56),(R Z6974 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩⟩,⟨⟨⟨Z272,(R u121 Z3142 121),Z7162,Z272⟩,⟨Z985,Z4096,Z985,Z985⟩,⟨Z1736,Z5276,Z1736,Z1736⟩,⟨(R u108 Z2480 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u27 Z518 27),(R u56 Z3279 56),(R Z7375 u104 104),(R u27 Z518 27)⟩,⟨Z1183,Z4376,Z1183,Z1183⟩,⟨(R u101 Z1937 101),Z5478,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2644,(R (R Z6789 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z698,Z3539,Z7646,Z698⟩,⟨(R u91 Z1378 91),Z4669,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2188,Z5799,Z2188,Z2188⟩,⟨Z2796,(R (R Z6880 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨Z810,Z3762,(R Z7816 u104 104),Z810⟩,⟨Z1519,Z5112,Z1519,Z1519⟩,⟨Z2350,(R Z6128 u94 94),Z2350,Z2350⟩,⟨(R u121 Z2934 121),(R Z7001 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3183,(R Z7207 u104 104),(R u8 Z355 8)⟩,⟨(R Z1036 u68 68),Z4168,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1797,Z5342,Z1797,Z1797⟩,⟨Z2553,(R (R Z6732 u4 4) u68 68),Z2553,Z2553⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z3311 u120 120),(R Z7434 u94 94),(R (R Z587 u4 4) u44 44)⟩,⟨(R u56 Z1210 56),Z4444,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1995 101),Z5596,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2660 56),(R (R Z6820 u4 4) u68 68),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z726,Z3601,(R Z7688 u94 94),Z726⟩,⟨(R u27 Z1395 27),Z4963,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),(R (R Z5962 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2817,Z6907,Z2817,Z2817⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3814,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1571 27),Z5139,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2377,(R Z6318 u104 104),Z2377,Z2377⟩,⟨(R u57 Z2952 57),Z7034,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43143 ok43143)
