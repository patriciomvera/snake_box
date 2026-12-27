import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 106113677910161) (lf 806229004821676040) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679557) (lf 127552476479496) (lf 1679557) (lf 1679557)) (node (lf 2056403) (lf 87964151742496) (lf 2056403) (lf 2056403))) (node (node (lf 110510650499205) (lf 878307491728326696) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483674274) (lf 81367887405076) (lf 12483674274) (lf 12483674274)) (node (lf 8255152219) (lf 4026925068) (lf 8255152219) (lf 8255152219)) (node (lf 14020102025498824769596) (lf 15570108452) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6641530511650192507012) (lf 1035953271707844708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 135802974158896) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 78070694576142) (lf 70925010313249) (lf 70925010313249)) (node (lf 3326217) (lf 140750642741316) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569883) (lf 1144037460319125600) (lf 51131384569883) (lf 51131384569883)) (node (lf 70922862567473) (lf 15570722920) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121032745) (lf 8191237155624174780436) (lf 8121032745) (lf 8121032745)) (lf 3293509))) (node (node (node (lf 1597603) (lf 107215269789760) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 16577003528) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14966972559) (lf 78070694395916) (lf 14966972559) (lf 14966972559)) (node (lf 16980582645) (lf 1044923081459990560) (lf 16980582645) (lf 16980582645))) (node (node (lf 147336437276682) (lf 1135014320159031342) (lf 147336437276682) (lf 147336437276682)) (node (lf 4362477609) (lf 98416625942554) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057693) (lf 13153894412) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985919) (lf 13288128560) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10671546503) (lf 810733704497758236) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 491571) (lf 16711622825) (lf 16711622825)) (node (lf 106993846205060452603936802) (lf 8560172033800502018062) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375385) (lf 8560289158177139441734) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489084564) (lf 9371729701549977747484) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 1071984266676387944) (lf 680003) (lf 680003)) (node (lf 7449960547) (lf 140747421515796) (lf 7449960547) (lf 7449960547)) (lf 3473751))) (node (node (node (lf 107762072748165) (lf 954870333587488792) (lf 107762072748165) (lf 107762072748165)) (node (lf 6912548903) (lf 3422945292) (lf 6912548903) (lf 6912548903)) (node (lf 64327672045637) (lf 1044916484389896204) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 122056528871456) (lf 2023655) (lf 2023655))) (node (node (lf 9731948680) (lf 1144021520219095098) (lf 9731948680) (lf 9731948680)) (node (lf 101167217918100) (lf 87966299349024) (lf 101167217918100) (lf 101167217918100)) (node (lf 9298167940976811278492) (lf 15972810764) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590881) (lf 1044957166320730160) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 101715631349897) (lf 1134993977180651550) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311925) (lf 1044942877702815812) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 8781650056275731136526) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 130856648556636) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550765582) (lf 9298167905236374257692) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172895966150788) (lf 84671522357256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139654017630382) (lf 990876586591256602) (lf 139654017630382) (lf 139654017630382)) (lf 3539301))) (node (node (node (lf 13355835527) (lf 1035935127148740636) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 140749501890572) (lf 31338833158153) (lf 31338833158153)) (node (lf 9003002017000365523092) (lf 87964957016076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 891820483057057828) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 138551888470140) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515687) (lf 1466404) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 693632410356760590) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157564759124410592) (lf 891820483728162884) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 120409073901723) (lf 954865385248292922) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 1466448) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 81369229459476) (lf 131407143526599) (lf 131407143526599)) (lf 3424567)) (node (node (lf 35736342749213) (lf 900825489865179176) (lf 35736342749213) (lf 35736342749213)) (node (lf 127556839325892) (lf 9127297032) (lf 127556839325892) (lf 127556839325892)) (node (lf 958563) (lf 10335420442) (lf 958563) (lf 958563)) (lf 3424627)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 74770213634056) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449747535) (lf 8560280116893024223240) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 10737713184) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 110512261243017) (lf 1008913530189774888) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002214) (lf 98416223453204) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967087323) (lf 393228) (lf 14967087323) (lf 14967087323)) (node (lf 17249050869) (lf 1071978764487606308) (lf 17249050869) (lf 17249050869))) (node (node (lf 7822230220957683957892) (lf 1117019164512288870) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 2023472) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976316379168) (lf 1152999578522648590) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3260685) (lf 9445777908613570691140) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 9297870667660967264284) (lf 33537319477261) (lf 33537319477261)) (node (lf 96718788228421268288241696) (lf 15972884590) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 8191246162823429537812) (lf 136904835915977) (lf 136904835915977)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 123158389719136) (lf 1409359877) (lf 1409359877)) (node (lf 6644080675) (lf 1044933528968298504) (lf 6644080675) (lf 6644080675)) (node (lf 5839167571) (lf 1071934784021839884) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 8191237162221244547104) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593105863866925062) (lf 109964250480692) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 483379) (lf 10335182874) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 13288128524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106302) (lf 655408) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619768341) (lf 1008892088102420508) (lf 18143619768341) (lf 18143619768341)) (node (lf 67624059232283) (lf 127550328635443) (lf 67624059232283) (lf 67624059232283)) (node (lf 1035953273856082082) (lf 9530114062) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522841) (lf 9445804931310846591046) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 8412553052910864777244) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 74770012012552) (lf 1728707) (lf 1728707)) (node (lf 2072781) (lf 720660606801412122) (lf 2072781) (lf 2072781)) (lf 3342685))) (node (node (node (lf 2617319431) (lf 1135014318682636312) (lf 2617319431) (lf 2617319431)) (node (lf 11342766215) (lf 107764152565772) (lf 11342766215) (lf 11342766215)) (node (lf 12544308438262509879316) (lf 84665616777228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113643749955258445950943288) (lf 8560280130087163756576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 1008913531800387648) (lf 1543675923) (lf 1543675923)) (node (lf 134152566751380) (lf 990879885126164512) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690034775) (lf 1044957166320730124) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658034753) (lf 1044942872669356092) (lf 8658034753) (lf 8658034753))) (node (node (lf 828746454143238280) (lf 837761899331797032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696767540) (lf 990900775847247923) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1099005867797004484) (lf 693635709696950292) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424553) (lf 140752387571806) (lf 3424553) (lf 3424553))) (node (node (lf 122606352326811) (lf 9371972895929856196636) (lf 122606352326811) (lf 122606352326811)) (node (lf 12027736546106338197510) (lf 74770012209160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944145) (lf 882790193923850266) (lf 7449944145) (lf 7449944145)) (lf 3457383))) (node (node (node (lf 1122313) (lf 878294296917508126) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 98415820636174) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12618104422856248672278) (lf 990879885126008844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 1071964470836232228) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 1117009268907638868) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 122053777408036) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 84671925010446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1157564758855778496) (lf 8560181070686570725444) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 981886983818403986) (lf 1135009370343440442) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575583) (lf 120958292295760) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 9932505108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277117)) (node (node (lf 53328528777241) (lf 8486457139288823463994) (lf 53328528777241) (lf 53328528777241)) (node (lf 127556839325832) (lf 107761266884616) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007699) (lf 1071941381092147226) (lf 1007699) (lf 1007699)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 107212585435160) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 882803942382665736) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302181903) (lf 9445777875628221857800) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 1153009474127298592) (lf 8121131093) (lf 8121131093))) (node (node (lf 7379454317793297612932) (lf 1135014319756378152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 999897533499818004) (lf 16040583343) (lf 16040583343)) (node (lf 14967070931) (lf 130849266073612) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606975708) (lf 491568) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838725143) (lf 1144050657881211000) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 127550328561712) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474209) (lf 1044913185855242254) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211535) (lf 1071965570347958342) (lf 3211535) (lf 3211535))) (node (node (lf 51129237020685) (lf 9150341751067296202780) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115624272032) (lf 1044956066809086003) (lf 106115624272032) (lf 106115624272032)) (node (lf 136904835899561) (lf 999880487445594132) (lf 136904835899561) (lf 136904835899561)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 138551552508028) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 1153057303420731400) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698586323) (lf 81366276538380) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 108862389141536) (lf 16443547829) (lf 16443547829))) (node (node (lf 113810124972175) (lf 1135014320561684532) (lf 113810124972175) (lf 113810124972175)) (node (lf 1532083) (lf 999883785980239898) (lf 1532083) (lf 1532083)) (node (lf 139103053766813) (lf 655372) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841401) (lf 14764703792) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10330428896601853558792) (lf 1144000076923781148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845856923) (lf 1112497972765573188) (lf 16845856923) (lf 16845856923)) (node (lf 64328208785445) (lf 1152999578523009038) (lf 64328208785445) (lf 64328208785445)) (node (lf 3359007) (lf 15972810832) (lf 3359007) (lf 3359007))) (node (node (lf 52229017165847) (lf 8412580074508629049372) (lf 52229017165847) (lf 52229017165847)) (node (lf 1459212463387459588) (lf 1071931485486940168) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8523735147) (lf 8117288053041151606810) (lf 8523735147) (lf 8523735147)) (lf 3342687))) (node (node (node (lf 4764852231) (lf 878300893853155356) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 1466380) (lf 15503515783) (lf 15503515783)) (node (lf 134705007206597) (lf 10334978060) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283625) (lf 9445804910420125663264) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82814444134824463330082835) (lf 1135014321366990912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516147) (lf 7986348068) (lf 516147) (lf 516147)) (node (lf 69825364418591) (lf 1153049056546455564) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002305) (lf 655420) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 32437673631771) (lf 1035920282936459304) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 1044943972181000243) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 8117261028144852451348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 8560289170271767347292) (lf 3211569) (lf 3211569))) (node (node (lf 87421577519247) (lf 900812295054360606) (lf 87421577519247) (lf 87421577519247)) (node (lf 7896134315035445444742) (lf 999873890375467016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449747505) (lf 7305793443383040573466) (lf 7449747505) (lf 7449747505)) (lf 3441003))) (node (node (node (lf 1188972292462395396) (lf 109964250300446) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 127555698237606) (lf 9529876494) (lf 127555698237606) (lf 127555698237606)) (node (lf 1108007568553951430) (lf 1153009474127265804) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 1153030364848504868) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190675) (lf 1035945575126450262) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023615) (lf 140754065293348) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 720654009731645454) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227907) (lf 999906875724660804) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1135012668878323776) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819226783) (lf 127555362160720) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 882786895388966932) (lf 66527500755045) (lf 66527500755045)) (lf 3408193)) (node (node (lf 10625756967207516209176) (lf 9150621006130030886998) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1695949) (lf 9445624753240890982408) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 127553684439066) (lf 2023669) (lf 2023669)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 107213659177000) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 98415418146824) (lf 123708011454609) (lf 123708011454609)) (node (lf 14966972615) (lf 78067741605900) (lf 14966972615) (lf 14966972615)) (node (lf 8389566517) (lf 990879885126139936) (lf 8389566517) (lf 8389566517))) (node (node (lf 122891) (lf 109964250431534) (lf 122891) (lf 122891)) (node (lf 1071961176664227982) (lf 720660606197432346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 120952453562380) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 990899676335603760) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10268893319) (lf 109961364504600) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 107764152565820) (lf 12953526441) (lf 12953526441)) (node (lf 1859683) (lf 882783597659455502) (lf 1859683) (lf 1859683)) (node (lf 3391763) (lf 130855172161606) (lf 3391763) (lf 3391763))) (node (node (lf 121506840682651) (lf 8412499009715336232988) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620231119008) (lf 1071977669606621276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020816129425576) (lf 120956211920916) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 878297595049787416) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 81371846574092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8043744303020015894674) (lf 81369229328396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 999887084515360800) (lf 974951) (lf 974951))) (node (node (lf 927837191354318991) (lf 954870335869190202) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 33538661720085) (lf 87964353069088) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053717661) (lf 140746078945292) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808609) (lf 17180917808) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88520954929289) (lf 954849992085504030) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064504349) (lf 16577495108) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604255219358924836) (lf 130851414065166) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211553) (lf 1071978764487606352) (lf 3211553) (lf 3211553))) (node (node (lf 52228882915343) (lf 8412670146501176623132) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377182341) (lf 8559928836122088685576) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523735087) (lf 999883785980117018) (lf 8523735087) (lf 8523735087)) (lf 3342691))) (node (node (node (lf 11208302727) (lf 954870333855924252) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 135804584968204) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653364932) (lf 1071941381091704844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1121531563521933496) (lf 120952453464100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111059) (lf 123158725681248) (lf 10403111059) (lf 10403111059)) (node (lf 319511) (lf 108856349188132) (lf 319511) (lf 319511)) (node (lf 140202833862871) (lf 666610814203101198) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224751841) (lf 15972810812) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 85232590957988797898440714) (lf 864790094165835828) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8523358271) (lf 1112519963132674118) (lf 8523358271) (lf 8523358271)) (node (lf 128108608643271) (lf 8117288049742616723476) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506485) (lf 9445777922907221852254) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627843104918) (lf 900818892795314216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 9127198728) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657707057) (lf 9445615755937240875034) (lf 8657707057) (lf 8657707057)) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 1144021518340046878) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433763) (lf 1112516660839645198) (lf 1433763) (lf 1433763)) (node (lf 9076798001593970114710) (lf 5369004044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 130849266335780) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 99516071190661) (lf 1035951072684589152) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361316282518) (lf 107760126033968) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 8560009904213916385294) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 120959433146436) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025429) (lf 1008923973939626070) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738356260913) (lf 14764703795) (lf 35738356260913) (lf 35738356260913)) (node (lf 66527500754985) (lf 7305793440084505690132) (lf 66527500754985) (lf 66527500754985)) (lf 3178821)) (node (node (lf 123705863954589) (lf 806222407751811080) (lf 123705863954589) (lf 123705863954589)) (node (lf 1794255) (lf 1044909887320621064) (lf 1794255) (lf 1794255)) (node (lf 2007219) (lf 8560280126788628873242) (lf 2007219) (lf 2007219)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 123705863954577) (lf 720650710592782344) (lf 123705863954577) (lf 123705863954577)) (node (lf 1810637) (lf 130851011411976) (lf 1810637) (lf 1810637)) (node (lf 1859795) (lf 87964957048864) (lf 1859795) (lf 1859795))) (node (node (lf 92919001391241) (lf 109964250382376) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 882803943187972116) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 107756703318028) (lf 6241869851) (lf 6241869851)) (node (lf 17249050875) (lf 15972810788) (lf 17249050875) (lf 17249050875))) (node (node (lf 7822122132367603810436) (lf 1117018065000661092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 417840) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 9529753614) (lf 70925010214945) (lf 70925010214945)) (node (lf 3178765) (lf 8560280149878373056580) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 1144052853481914492) (lf 18143888187405) (lf 18143888187405)) (node (lf 70922862567457) (lf 16577790056) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835916005) (lf 8560172037099036901396) (lf 136904835916005) (lf 136904835916005)) (lf 3342661))) (node (node (node (lf 873787397950718084) (lf 13423370384) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671490523280) (lf 990866690986631176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040714383) (lf 9529573388) (lf 16040714383) (lf 16040714383)) (node (lf 16712114405) (lf 882793493264105504) (lf 16712114405) (lf 16712114405))) (node (node (lf 1206980094170578948) (lf 1144021519413788718) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381430824) (lf 882803943590625306) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 68725718556701) (lf 999906875724562444) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358887647) (lf 990900775847247920) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429708439) (lf 837755302262030364) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 1466428) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 108861181181966) (lf 15504023779) (lf 15504023779)) (node (lf 3408153) (lf 8781650087062056714310) (lf 3408153) (lf 3408153))) (node (node (lf 120957017759898) (lf 7084360458003596869660) (lf 120957017759898) (lf 120957017759898)) (node (lf 811075) (lf 1112519965414375528) (lf 811075) (lf 811075)) (node (lf 8255299691) (lf 8560280123490093989908) (lf 8255299691) (lf 8255299691)) (lf 3490135))) (node (node (node (lf 1105927) (lf 1008913529116033048) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 12012879884) (lf 6912598055) (lf 6912598055)) (node (lf 51132995510293) (lf 1071938082556772364) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 127554087092256) (lf 2023639) (lf 2023639))) (node (node (lf 10738606222) (lf 109964250579008) (lf 10738606222) (lf 10738606222)) (node (lf 134152768102578) (lf 98417028759584) (lf 134152768102578) (lf 134152768102578)) (node (lf 9298154428528259072156) (lf 17180917772) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658067553) (lf 1071978764487606320) (lf 8658067553) (lf 8658067553))) (node (node (lf 6789122479188201341064) (lf 1144001176435408926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 1071964475467087940) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 8781695092272004923406) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 140752253354076) (lf 3309861) (lf 3309861))) (node (node (lf 88521357615255) (lf 9371954881531346681884) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 8117261021547782684680) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 999883785980215322) (lf 131407076245678) (lf 131407076245678)) (lf 3359079))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 1112477078420455438) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653250196) (lf 882793492458504204) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523833403) (lf 107757508788260) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 139651400097918) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 120952453488676) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194702) (lf 693632411162066958) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1157564759124410560) (lf 108864805060676) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 837756402579759250) (lf 1008908580776837178) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341855) (lf 974928) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 882786895388868628) (lf 131407143297191) (lf 131407143297191)) (lf 3522871)) (node (node (lf 35736342749209) (lf 1026930677478359080) (lf 35736342749209) (lf 35736342749209)) (node (lf 110514207752328) (lf 990866690986704904) (lf 110514207752328) (lf 110514207752328)) (node (lf 958547) (lf 990876586591518746) (lf 958547) (lf 958547)) (lf 3473779)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 123705863938201) (lf 98415417884680) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436465167) (lf 9445723832432693313544) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 990879885126041632) (lf 2007157) (lf 2007157))) (node (node (lf 6198790635083801870468) (lf 1026927928699289640) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 9932529684) (lf 11745419407) (lf 11745419407)) (node (lf 14832853203) (lf 120952453464076) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719069) (lf 1153043558988234788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7822230220957885309060) (lf 1135033563021803622) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 120952453488688) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490653) (lf 882783596853985294) (lf 141302345490653) (lf 141302345490653)) (node (lf 3293453) (lf 13288210502) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521677) (lf 6420223628153316507676) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268019740704) (lf 16577839214) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915945) (lf 9445624759837960749076) (lf 136904835915945) (lf 136904835915945)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 125357412974692) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 1112516660436992008) (lf 1368227) (lf 1368227)) (node (lf 6107619411) (lf 1152999578522468364) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 8560172043696106668064) (lf 16980549845) (lf 16980549845))) (node (node (lf 9961593105864873598986) (lf 954870335466537012) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 417827) (lf 12013748250) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 990900775847247884) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099733975230) (lf 122052099571760) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143619751945) (lf 1026906486611935260) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751533025091634) (lf 127555362160700) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1876069) (lf 990869989521752078) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 14764703824) (lf 3162395) (lf 3162395))) (node (node (lf 18144022454287) (lf 9150422815860589019164) (lf 18144022454287) (lf 18144022454287)) (node (lf 1859779) (lf 74772159496200) (lf 1859779) (lf 1859779)) (node (lf 16913301708) (lf 7231844337501482516506) (lf 16913301708) (lf 16913301708)) (lf 3162463))) (node (node (node (lf 4764803079) (lf 878288799225069596) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 108863664209932) (lf 15503532199) (lf 15503532199)) (node (lf 121510330785989) (lf 84666422083596) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515448) (lf 8781641058972081029152) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 1026927930309902400) (lf 1812111379) (lf 1812111379)) (node (lf 466995) (lf 1153009474127421472) (lf 466995) (lf 466995)) (node (lf 69825498701911) (lf 1071978764487606284) (lf 69825498701911) (lf 69825498701911)) (node (lf 8657838145) (lf 13288128572) (lf 8657838145) (lf 8657838145))) (node (node (lf 828750302635278472) (lf 864783497096069160) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 95509714830349899919687708) (lf 990900781685899334) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1892455) (lf 693635710502256660) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 130857453863016) (lf 3457321) (lf 3457321))) (node (node (lf 88521357582479) (lf 9298275991627431346204) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217821735768159698950) (lf 74770817515528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944113) (lf 10335256602) (lf 7449944113) (lf 7449944113)) (lf 3506535))) (node (node (node (lf 22541666164743) (lf 878300893987373086) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447402121) (lf 882803942785318926) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609976631495) (lf 999887084514967564) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598971) (lf 108857020432420) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 1135023667417153620) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466519) (lf 127555362160676) (lf 1466519) (lf 1466519)) (node (lf 9371954918370892693662) (lf 8559982882616152113166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1157563659344150720) (lf 9445624786226239815748) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 981886983952621714) (lf 1144016569598197818) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114341567) (lf 135804450734160) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 990873288056373268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309885)) (node (node (lf 10625756950164884652056) (lf 9150539925943575281722) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127556839309448) (lf 8560172030501967134728) (lf 127556839309448) (lf 127556839309448)) (node (lf 1007667) (lf 1153006175592775706) (lf 1007667) (lf 1007667)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 107212853870620) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 891787497708085256) (lf 106113677861009) (lf 106113677861009)) (node (lf 7449862223) (lf 9445804897225986129928) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 882793492458635296) (lf 8121131061) (lf 8121131061))) (node (node (lf 7379454317793767399558) (lf 1144021519011135528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040452239) (lf 1044933529773604884) (lf 16040452239) (lf 16040452239)) (node (lf 16846151899) (lf 107756703416332) (lf 16846151899) (lf 16846151899)) (node (lf 2089087) (lf 891820483057057840) (lf 2089087) (lf 2089087))) (node (node (lf 84023517438318590189256710) (lf 1144052856904466556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 135805256138800) (lf 12416622761) (lf 12416622761)) (node (lf 123709958095008) (lf 1071934784022118414) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244303) (lf 120959567364166) (lf 3244303) (lf 3244303))) (node (node (lf 51131384569877) (lf 9371702679952213475356) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441922744) (lf 1044956071842349148) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108474212521) (lf 1044916484390387732) (lf 128108474212521) (lf 128108474212521)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 139651064135806) (lf 4630618117) (lf 4630618117)) (node (lf 10773132748219717271556) (lf 98415820259340) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14295916691) (lf 81367081844748) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 9445624766435030515744) (lf 16443416757) (lf 16443416757))) (node (node (lf 783713206245908614) (lf 1144021519816441908) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466531) (lf 1044919782925033498) (lf 1466531) (lf 1466531)) (node (lf 139103322218709) (lf 120952453726220) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658083965) (lf 14898937904) (lf 8658083965) (lf 8658083965))) (node (node (lf 10330428900450345598984) (lf 756691608480841758) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998078618) (lf 107764152664132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604255219359170628) (lf 120955809267726) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3408159) (lf 17180917840) (lf 3408159) (lf 3408159))) (node (node (lf 52229017165839) (lf 9298023790048298139676) (lf 52229017165839) (lf 52229017165839)) (node (lf 1459221259480481796) (lf 1152996279987568648) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960495) (lf 8560009910810986151962) (lf 7449960495) (lf 7449960495)) (lf 3440993))) (node (node (node (lf 4764917767) (lf 878304192388087836) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 2023436) (lf 1384489) (lf 1384489)) (node (lf 121510330671253) (lf 990876586591076364) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185273) (lf 107756703318052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 1144021520621748288) (lf 10134659219) (lf 10134659219)) (node (lf 417831) (lf 4026949668) (lf 417831) (lf 417831)) (node (lf 105785658228184424664186958) (lf 1153052355081388044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358969569) (lf 14764703804) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 85231410240267290920763402) (lf 1116985076229275688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 1044943977214443590) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 720657308266528788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 8781695135152958406748) (lf 3309873) (lf 3309873))) (node (node (lf 122606218076303) (lf 7822176178857304195102) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486430125394151096454) (lf 1152996279987765256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657903697) (lf 882790194729222170) (lf 8657903697) (lf 8657903697)) (lf 3285391))) (node (node (node (lf 1188972293469052934) (lf 963877533244899358) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 127554691580040) (lf 12013649934) (lf 127554691580040) (lf 127554691580040)) (node (lf 1108007568553951382) (lf 3221520396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144052860663316666) (lf 655396) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 117108257235091) (lf 1117010368419266646) (lf 117108257235091) (lf 117108257235091)) (node (lf 1368215) (lf 12012978224) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 7231844330904412749838) (lf 70925010329693) (lf 70925010329693)) (node (lf 3252619) (lf 1044942872669454404) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477275) (lf 123158725263456) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325167) (lf 135805256138832) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 891794094777925652) (lf 57731273498665) (lf 57731273498665)) (lf 3440961)) (node (node (lf 88521357631641) (lf 135800423866400) (lf 88521357631641) (lf 88521357631641)) (node (lf 1679555) (lf 9127460872) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 130852219371546) (lf 2056437) (lf 2056437)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 107214061830190) (lf 1597575) (lf 1597575)) (node (lf 7084274890716363292816) (lf 135798813491208) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16040714439) (lf 78068546912268) (lf 16040714439) (lf 16040714439)) (node (lf 7852564565) (lf 999887084515098656) (lf 7852564565) (lf 7852564565))) (node (node (lf 221195) (lf 954870335063883822) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 84665818185754) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810525) (lf 127550328635404) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 999906875724562480) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14429659287) (lf 711654512695427100) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 135802839924796) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 107761669537806) (lf 6913040483) (lf 6913040483)) (node (lf 3227925) (lf 140750776959046) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230805) (lf 8486285986010308657180) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441873568) (lf 1044957171353976926) (lf 140750441873568) (lf 140750441873568)) (node (lf 1049465172316979368) (lf 122055723565076) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 878300893584719896) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599102173188) (lf 98416625664012) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1744981) (lf 9932275724) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 1044923081460154400) (lf 974935) (lf 974935))) (node (node (lf 927837191354310790) (lf 1035935129162006586) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 64325524299813) (lf 135800423743520) (lf 64325524299813) (lf 64325524299813)) (node (lf 9298167940976811344076) (lf 14764703756) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658083937) (lf 999920069864292400) (lf 8658083937) (lf 8658083937))) (node (node (lf 88520954912905) (lf 963857191340261406) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860085) (lf 1112510067393658948) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241507) (lf 140747018862606) (lf 15638241507) (lf 15638241507)) (node (lf 3277089) (lf 1153043558988234832) (lf 3277089) (lf 3277089))) (node (node (lf 52228882882575) (lf 9150539909450900865052) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172896167502018) (lf 9445372551661757775880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438291503) (lf 882790193923751962) (lf 69826438291503) (lf 69826438291503)) (lf 3375461))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 127555362160652) (lf 31339370061861) (lf 31339370061861)) (node (lf 990909030104334484) (lf 1153006175592333324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 122052099309604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 125357748936804) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 108863664209956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 666610815545278478) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751809) (lf 17180917820) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 102815008792731) (lf 109963243552820) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1153030364848504883) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 81367081975828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 9445804950002544263272) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843072142) (lf 7084387486198430908456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 990866690986606600) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395038999347280) (lf 891797393983979546) (lf 1657395038999347280) (lf 1657395038999347280)) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 878297596123529256) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532079) (lf 806229005626982420) (lf 1532079) (lf 1532079)) (node (lf 1794139) (lf 294924) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 140746078945316) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 117108257235077) (lf 1117015865977405536) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 135802839924784) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 9445453619753585475598) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178761) (lf 122058944790596) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069845) (lf 1144031962760986710) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356162593) (lf 14765416540) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032805) (lf 882786896194338836) (lf 8121032805) (lf 8121032805)) (lf 3195205)) (node (node (lf 88521357598865) (lf 666607515064238088) (lf 88521357598865) (lf 88521357598865)) (node (lf 1794243) (lf 1152996279988125704) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 8560289133987883630618) (lf 2023651) (lf 2023651)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 74770213535752) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436465223) (lf 140746616209416) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 882793492458536992) (lf 1859763) (lf 1859763))) (node (node (lf 110511187435657) (lf 954870334661230632) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189316623) (lf 1112496870032703508) (lf 26941189316623) (lf 26941189316623)) (node (lf 8255168603) (lf 108856349163532) (lf 8255168603) (lf 8255168603)) (node (lf 141304224768221) (lf 17180917796) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7822230220957885309074) (lf 1135032463510175844) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543145) (lf 1466416) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450695248) (lf 990869989521391630) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195149) (lf 8560289157077627813956) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 6420178592157042720796) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862469153) (lf 15972810803) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659657) (lf 891794095449096212) (lf 128108608659657) (lf 128108608659657)) (lf 3162439))) (node (node (node (lf 1089541) (lf 116561319952468) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 999873890375589896) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 999877188910170124) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114389) (lf 107762877497376) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171471) (lf 878304193998700596) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 891811142845382682) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 1044942872669356044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358887615) (lf 999907975236206640) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7895918115861830975622) (lf 864776900026302492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 120952453562419) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 8560181040999756775438) (lf 15369789603) (lf 15369789603)) (node (lf 3473689) (lf 8781695123058330501190) (lf 3473689) (lf 3473689))) (node (node (lf 120956816408724) (lf 7084387479601361141788) (lf 120956816408724) (lf 120956816408724)) (node (lf 1614019) (lf 1153049059969204328) (lf 1614019) (lf 1614019)) (node (lf 1630370142700265570) (lf 8781641052375011262484) (lf 1630370142700265570) (lf 1630370142700265570)) (lf 3178845))) (node (node (node (lf 1006706695) (lf 1035935126880305176) (lf 1006706695) (lf 1006706695)) (node (lf 11342766243) (lf 7986348044) (lf 11342766243) (lf 11342766243)) (node (lf 64327135043605) (lf 720660604922314764) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 130852622024736) (lf 2039929) (lf 2039929))) (node (node (lf 10738606216) (lf 954870336271843392) (lf 10738606216) (lf 10738606216)) (node (lf 1098979476296319124) (lf 10737836064) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976408625308) (lf 999920069864292364) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658067521) (lf 1071984262045827120) (lf 8658067521) (lf 8658067521))) (node (node (lf 720660063086346376) (lf 783718703803252776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570810909) (lf 1112519962998456388) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644037) (lf 9445777878926756741134) (lf 134705812644037) (lf 134705812644037)) (node (lf 3375401) (lf 127558247841886) (lf 3375401) (lf 3375401))) (node (node (lf 88521357615247) (lf 9150611967044938924060) (lf 88521357615247) (lf 88521357615247)) (node (lf 12027736550504854511682) (lf 8559982879317617229832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139654017433774) (lf 1044919782925008922) (lf 139654017433774) (lf 139654017433774)) (lf 3408231))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 98415820439566) (lf 57727649128457) (lf 57727649128457)) (node (lf 1761367) (lf 87966299193356) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 13153894436) (lf 8255266875) (lf 8255266875))) (node (node (lf 46731190542357) (lf 1008922877850550356) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 122052099334180) (lf 2023609) (lf 2023609)) (node (lf 8265145767599913156766) (lf 693632411967373326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9482770506747171569856) (lf 8117459212916736180292) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 981871590655615122) (lf 1035930178541109306) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575611) (lf 2023504) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 891794094777827348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 53328528793625) (lf 1117002670025932840) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044945627757707400) (lf 999873890375663624) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958515) (lf 999883785980477466) (lf 958515) (lf 958515)) (lf 3539315)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 74770817638408) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989319) (lf 8560289124092278980616) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 999887084515000352) (lf 8389599349) (lf 8389599349))) (node (node (lf 7379382255801213173892) (lf 1035935127954047016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 12013699092) (lf 16040452263) (lf 16040452263)) (node (lf 16846135515) (lf 122052099309580) (lf 16846135515) (lf 16846135515)) (node (lf 17249050845) (lf 1153052355081388068) (lf 17249050845) (lf 17249050845))) (node (node (lf 2080579607) (lf 1144040762276560998) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 120958292295728) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212065) (lf 78070694674446) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326221) (lf 999907975236288582) (lf 3326221) (lf 3326221))) (node (node (lf 51131384602653) (lf 7084306414808068325404) (lf 51131384602653) (lf 51131384602653)) (node (lf 141300197744801) (lf 17181335680) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608430249) (lf 9932767252) (lf 128108608430249) (lf 128108608430249)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 126456924602470) (lf 4630585349) (lf 4630585349)) (node (lf 1859747) (lf 1071955126732570632) (lf 1859747) (lf 1859747)) (node (lf 102157552558725185994768402) (lf 693635708220506124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549813) (lf 8781532972581023940640) (lf 16980549813) (lf 16980549813))) (node (node (lf 96216999387271) (lf 1035935128759353396) (lf 96216999387271) (lf 96216999387271)) (node (lf 417811) (lf 16577151002) (lf 417811) (lf 417811)) (node (lf 123709890977949) (lf 999907975236206604) (lf 123709890977949) (lf 123709890977949)) (node (lf 9408965512754617893054) (lf 127550328799280) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 84626873552489231146975240) (lf 1116978479159509020) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 130849266171955) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 55531981545509) (lf 999877188910710798) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195163) (lf 14898937936) (lf 3195163) (lf 3195163))) (node (node (lf 52229017165851) (lf 9297996768450533867548) (lf 52229017165851) (lf 52229017165851)) (node (lf 1613893) (lf 9126903816) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 720660608143589402) (lf 1957999) (lf 1957999)) (lf 3211615))) (node (node (node (lf 1543626759) (lf 878294296783290396) (lf 1543626759) (lf 1543626759)) (node (lf 15503515811) (lf 12013142028) (lf 15503515811) (lf 15503515811)) (node (lf 121510330785941) (lf 882790193923571724) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872496543863466164280) (lf 9445723845626832846880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127763) (lf 1035935129564659776) (lf 1812127763) (lf 1812127763)) (node (lf 516153) (lf 3422945316) (lf 516153) (lf 516153)) (node (lf 53332690001951) (lf 1153043558988234764) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002361) (lf 990900775847247932) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 828750302635262088) (lf 109962438246440) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11658900734477227950108) (lf 999907975236206643) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 61029942616135) (lf 693635711844433940) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440943) (lf 140753058660456) (lf 3440943) (lf 3440943))) (node (node (lf 105014166282383) (lf 9372062967922403770396) (lf 105014166282383) (lf 105014166282383)) (node (lf 127008023060679) (lf 74772159692808) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657952849) (lf 990876586591354906) (lf 8657952849) (lf 8657952849)) (lf 3539303))) (node (node (node (lf 9740061028098481635332) (lf 878304192522305566) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 891811142040076302) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211661586583) (lf 1044923081459761164) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816731) (lf 13288128548) (lf 17114816731) (lf 17114816731))) (node (node (lf 83418980732527781374738436) (lf 1144030866671910996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564839) (lf 130853897093156) (lf 1564839) (lf 1564839)) (node (lf 9371950412022486253726) (lf 720654008121032718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162371) (lf 13153992772) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1008911879311720512) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 122057803939920) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 1044916484390125588) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 10625756967207516225564) (lf 1117018065336205412) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 745551) (lf 8781532959386884407304) (lf 745551) (lf 745551)) (node (lf 811091) (lf 120956614574106) (lf 811091) (lf 811091)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 107212988088350) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 891811141637423112) (lf 123705863905425) (lf 123705863905425)) (node (lf 6375989263) (lf 666610811518697484) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 87966299324448) (lf 8389566565) (lf 8389566565))) (node (node (lf 7379454317793767399556) (lf 878300895061114926) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384938639) (lf 1071938082557026324) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967070875) (lf 108856349261836) (lf 14967070875) (lf 14967070875)) (node (lf 70927023726687) (lf 107757508788272) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893331) (lf 702645114417414168) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 135805658841136) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 990869989521588238) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293455) (lf 122059079008326) (lf 3293455) (lf 3293455))) (node (node (lf 51131384569869) (lf 7822203199355556839452) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 1044956067815817308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835670185) (lf 1071938082557263892) (lf 136904835670185) (lf 136904835670185)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 878287699444989976) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599102173218) (lf 135799215603724) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14698602707) (lf 81367887151116) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 10738073632) (lf 991351) (lf 991351))) (node (node (lf 927828394321764486) (lf 878307492936286266) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466515) (lf 1044933530176258074) (lf 1466515) (lf 1466515)) (node (lf 123709890928797) (lf 122052099571724) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841377) (lf 15570108464) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88520954929301) (lf 810734804009386014) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738222026805) (lf 135802840023108) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604255219359170596) (lf 122055320911886) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440927) (lf 1044956066809086032) (lf 3440927) (lf 3440927))) (node (node (lf 52231030448159) (lf 1026930676673052700) (lf 52231030448159) (lf 52231030448159)) (node (lf 11953940565910645915652) (lf 639585919246123016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8523735143) (lf 84666422165530) (lf 8523735143) (lf 8523735143)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 878307490923020316) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 120958292295692) (lf 26940786663461) (lf 26940786663461)) (node (lf 134705007206549) (lf 999883785980035084) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812360888) (lf 5369102372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 116561655914580) (lf 10403094675) (lf 10403094675)) (node (lf 417815) (lf 107764152565796) (lf 417815) (lf 417815)) (node (lf 105784551419033653416149022) (lf 5903624714399380570126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358969537) (lf 14898937916) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 85232590831888008332066826) (lf 1134999474738790440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592303) (lf 1112516664597741638) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118569510) (lf 720657309608706068) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391797) (lf 9445777921807710224476) (lf 3391797) (lf 3391797))) (node (node (lf 122608365592731) (lf 9150539910550412492830) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466154191170060422) (lf 882780298319101960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8657903665) (lf 107762474844186) (lf 8657903665) (lf 8657903665)) (lf 3375473))) (node (node (node (lf 1188972293469052932) (lf 1008913529518686238) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1044936279962468488) (lf 16577052686) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108003719927611542) (lf 4026826764) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 120952453726244) (lf 2072701) (lf 2072701))) (node (node (lf 99516339658901) (lf 1135024766928781398) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023591) (lf 107756703342640) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 720654011073822734) (lf 53332690051105) (lf 53332690051105)) (node (lf 3514795) (lf 1071964470836330564) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521691) (lf 1008922874427998292) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325151) (lf 130853897093200) (lf 17114325151) (lf 17114325151)) (node (lf 8121032807) (lf 9932603412) (lf 8121032807) (lf 8121032807)) (lf 3522881)) (node (node (lf 88521357631633) (lf 135804450734131) (lf 88521357631633) (lf 88521357631633)) (node (lf 1794253) (lf 990866690986868744) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 140747824168986) (lf 2007267) (lf 2007267)) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 107214464483380) (lf 1335443) (lf 1335443)) (node (lf 8264866511433774596240) (lf 9127223304) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13893165199) (lf 78069352218636) (lf 13893165199) (lf 13893165199)) (node (lf 7852564533) (lf 10737909792) (lf 7852564533) (lf 7852564533))) (node (node (lf 1206980094170578948) (lf 1026927929101942830) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3288719401) (lf 98416625844250) (lf 3288719401) (lf 3288719401)) (node (lf 68725987057749) (lf 891820483057057804) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985967) (lf 1044942872669356080) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671546515) (lf 756690508969213980) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 108856349261875) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 8117450176030667472910) (lf 7181475939) (lf 7181475939)) (node (lf 3277077) (lf 8191345269503022563398) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682645) (lf 9150368772665060474908) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 1071978769118249054) (lf 565315) (lf 565315)) (node (lf 1117020816129196200) (lf 127553281785876) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 878307490654584856) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 135800021008396) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 990873288056143884) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 1153009474127659040) (lf 2040055) (lf 2040055))) (node (node (lf 88520417992841) (lf 1116999922454822970) (lf 88520417992841) (lf 88520417992841)) (node (lf 93091568025198314593337364) (lf 87964957171744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8265136760400524181660) (lf 14898937868) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658083905) (lf 1044956066809086000) (lf 8658083905) (lf 8658083905))) (node (node (lf 101715631349909) (lf 1008893187614048286) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570860061) (lf 999906881429028932) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474425541) (lf 8560280120191559106574) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326241) (lf 122060555403356) (lf 3326241) (lf 3326241))) (node (node (lf 52231030431759) (lf 8412724189696705167388) (lf 52231030431759) (lf 52231030431759)) (node (lf 7822338331541218279556) (lf 666607514862911496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773452463) (lf 891797393312710682) (lf 140203773452463) (lf 140203773452463)) (lf 3391845))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 130853897093132) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098999269653364884) (lf 87963346403340) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 130849266073636) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 126457260564582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 5369126948) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 81373390077966) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224555201) (lf 1044957166320730172) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 120407194837147) (lf 1035926880006225972) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 1153030368271532102) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 81367887282196) (lf 131407277777063) (lf 131407277777063)) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 900822191330246696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 999873890375565320) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395038999347248) (lf 108861986488346) (lf 1657395038999347248) (lf 1657395038999347248)) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 878300894658461736) (lf 110511187370119) (lf 110511187370119)) (node (lf 1532067) (lf 81367283302420) (lf 1532067) (lf 1532067)) (node (lf 6376104027) (lf 122052099211276) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658288700) (lf 14764703780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117110136316053) (lf 1135030264486920288) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 108856349188144) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313297) (lf 78068547092494) (lf 70925010313297) (lf 70925010313297)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 1117015862554853472) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222010417) (lf 14898937907) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258153) (lf 107762072190996) (lf 7047258153) (lf 7047258153)) (lf 3227973)) (node (node (lf 106113677910169) (lf 806225706286743560) (lf 106113677910169) (lf 106113677910169)) (node (lf 119860593524930) (lf 120955406614536) (lf 119860593524930) (lf 119860593524930)) (node (lf 2023603) (lf 8781695098869074690074) (lf 2023603) (lf 2023603)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 88521223381137) (lf 98415417786376) (lf 88521223381137) (lf 88521223381137)) (node (lf 6376005711) (lf 8191345235418162102280) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 87966299226144) (lf 1728691) (lf 1728691))) (node (node (lf 110512261177481) (lf 963877533915988008) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060943) (lf 891811142442729492) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376087579) (lf 5369102348) (lf 6376087579) (lf 6376087579)) (node (lf 16980599005) (lf 1044957166320730148) (lf 16980599005) (lf 16980599005))) (node (node (lf 7822230218758660702340) (lf 1144039662764933220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 974896) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 999877188910350350) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 8781695121958818873412) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 8412426952121298173980) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288241712) (lf 15973376110) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659625) (lf 108861583835156) (lf 128108608659625) (lf 128108608659625)) (lf 3211591))) (node (node (node (lf 872488965) (lf 117660831580246) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 999897532694511624) (lf 2617548835) (lf 2617548835)) (node (lf 184724396580942) (lf 1044913185854963724) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114357) (lf 8117450185926272122912) (lf 16712114357) (lf 16712114357))) (node (node (lf 9961593097067773902854) (lf 878307492533633076) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 434227) (lf 98416626106394) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 108857020432396) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358756543) (lf 1044943972181000240) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1253401) (lf 954848892573876252) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 122057803939900) (lf 34638710399003) (lf 34638710399003)) (node (lf 15504007331) (lf 9445624756539425865742) (lf 15504007331) (lf 15504007331)) (node (lf 3490073) (lf 9445777909713082318918) (lf 3490073) (lf 3490073))) (node (node (lf 120957017759892) (lf 8264979100320919928860) (lf 120957017759892) (lf 120957017759892)) (node (lf 1630403) (lf 1153052358504087662) (lf 1630403) (lf 1630403)) (node (lf 2072805) (lf 9445732846229017837588) (lf 2072805) (lf 2072805)) (lf 3277149))) (node (node (node (lf 1543577607) (lf 1116999920173121560) (lf 1543577607) (lf 1543577607)) (node (lf 11745435815) (lf 12012978188) (lf 11745435815) (lf 11745435815)) (node (lf 12544308438262509879364) (lf 84664811470860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515496) (lf 140748226822176) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 963877535526600768) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 12013797408) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 1044956066809085964) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 13153894460) (lf 8658034785) (lf 8658034785))) (node (node (lf 828750302635278484) (lf 810740301567524904) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658630518499585720348) (lf 13289021510) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16443547845) (lf 5903651739295679725588) (lf 16443547845) (lf 16443547845)) (node (lf 3408169) (lf 130856782774366) (lf 3408169) (lf 3408169))) (node (node (lf 105014166282395) (lf 9298185919634883772444) (lf 105014166282395) (lf 105014166282395)) (node (lf 12027664488512300269574) (lf 87970057289736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1144045712428351662) (lf 1071941381091885082) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 1144021518205829148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678582308) (lf 98415820537870) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 52232641372183) (lf 10737680396) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114833147) (lf 990899676335603748) (lf 17114833147) (lf 17114833147))) (node (node (lf 46732801155093) (lf 1035944475614822484) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 122057803939876) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194654) (lf 693632413309550606) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1157564759124213952) (lf 8191246189211708604484) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 981886983952629915) (lf 1116994971833925690) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575599) (lf 120952453726259) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 81369229557780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875)) (node (node (lf 35736342732825) (lf 8412670162993851039802) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044945627757707400) (lf 1044909887320457224) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007715) (lf 1044919782925271066) (lf 1007715) (lf 1007715)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456924258315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 98415417982984) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449731143) (lf 9445732839631948070920) (lf 7449731143) (lf 7449731143)) (node (lf 8121131109) (lf 1071944679626670112) (lf 8121131109) (lf 8121131109))) (node (node (lf 7379454313395251101828) (lf 1116999921246863400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 16577101844) (lf 12819226767) (lf 12819226767)) (node (lf 14832853147) (lf 127550328537100) (lf 14832853147) (lf 14832853147)) (node (lf 16980549853) (lf 107756703416368) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838675991) (lf 1135043458626453624) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 122057803939888) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 9529851918) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162383) (lf 1044943972181082182) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 900812294920142876) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197695649) (lf 17181892736) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 990873288056635412) (lf 136904835899593) (lf 136904835899593)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 136352529252472) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969251) (lf 1153019920025387016) (lf 55528088969251) (lf 55528088969251)) (node (lf 14430150867) (lf 720657306387382284) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 9445615759235775758368) (lf 16443547861) (lf 16443547861))) (node (node (lf 96217938927759) (lf 1116999922052169780) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482931) (lf 990876586591281178) (lf 1482931) (lf 1482931)) (node (lf 139103053766869) (lf 1044943972181000204) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 130849266335792) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598996) (lf 1134992877669023772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819325083) (lf 891820490371940420) (lf 12819325083) (lf 12819325083)) (node (lf 57731139018789) (lf 1044913185855504398) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 15570108496) (lf 3277083) (lf 3277083))) (node (node (lf 18144022421519) (lf 9371783744745506291740) (lf 18144022421519) (lf 18144022421519)) (node (lf 1459221260487139394) (lf 990866690986311688) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960551) (lf 87971265249306) (lf 7449960551) (lf 7449960551)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 878297595318222876) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 16576544780) (lf 15503581351) (lf 15503581351)) (node (lf 117112149942421) (lf 84667764260876) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259417144) (lf 9445777888822361391136) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570256915) (lf 1116999922857476160) (lf 5570256915) (lf 5570256915)) (node (lf 466983) (lf 12012879908) (lf 466983) (lf 466983)) (node (lf 69825498701855) (lf 1071984262045827084) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002337) (lf 999907975236206652) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269787) (lf 1026913083681701928) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696718364) (lf 999907980940656710) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 61029808365639) (lf 84672327663636) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178801) (lf 140753461313646) (lf 3178801) (lf 3178801))) (node (node (lf 122606352326799) (lf 9372080982320913285148) (lf 122606352326799) (lf 122606352326799)) (node (lf 8486466157489772093634) (lf 9127100424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8657952817) (lf 1044919782925107226) (lf 8657952817) (lf 8657952817)) (lf 3359083))) (node (node (node (lf 1188963496369373188) (lf 878307491057238046) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101166412513416) (lf 98415820800014) (lf 101166412513416) (lf 101166412513416)) (node (lf 122609976533143) (lf 1071944679626637324) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816699) (lf 999907975236206628) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840616371454885892) (lf 1008923977362178134) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564823) (lf 140749501890596) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 720654008926339086) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 990899676335702084) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1026926277821235264) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325179) (lf 127550328799283) (lf 17114325179) (lf 17114325179)) (node (lf 7047274597) (lf 1071938082557001748) (lf 7047274597) (lf 7047274597)) (lf 3375425)) (node (node (lf 10625756967207516225560) (lf 1117019164847833190) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12175328519692063621130) (lf 108860778528776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 111830139851395718072385586) (lf 122056126218266) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 92368640958504) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 74772159815688) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449731087) (lf 720654007852449804) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 10737811488) (lf 8389566549) (lf 8389566549))) (node (node (lf 106507) (lf 878307492130979886) (lf 106507) (lf 106507)) (node (lf 131404458745999) (lf 1153002877057654804) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569883) (lf 491532) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 13153894448) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671562903) (lf 756688309945958424) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 140749501890608) (lf 16711622837) (lf 16711622837)) (node (lf 140752589652128) (lf 7305793436785970806798) (lf 140752589652128) (lf 140752589652128)) (node (lf 3326223) (lf 127556637229126) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 7895990175650529263644) (lf 88521223397525) (lf 88521223397525)) (node (lf 140750441922720) (lf 1071977664975962163) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117020816129425608) (lf 1153002877057892372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162451))) (node (node (node (lf 4630683653) (lf 878294296514854936) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 98416222961676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430134419) (lf 882786895388639244) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 990879885126402080) (lf 1040503) (lf 1040503))) (node (node (lf 927837190414786694) (lf 109964250529850) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1482805) (lf 1153006175592538138) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 127550328799244) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658083961) (lf 15972810800) (lf 8658083961) (lf 8658083961))) (node (node (lf 84122774184073) (lf 864777999537930270) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311931) (lf 13154803780) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134550210374361710628) (lf 127552879132686) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178785) (lf 1044957166320730192) (lf 3178785) (lf 3178785))) (node (node (lf 17044242358287) (lf 1117002669220626460) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377215173) (lf 78074452492296) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927727) (lf 84667764342810) (lf 7449927727) (lf 7449927727)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 109964250284060) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 122057803939852) (lf 22542605918217) (lf 22542605918217)) (node (lf 134704470204565) (lf 1044919782924828684) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 393252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 117661167542358) (lf 14161191059) (lf 14161191059)) (node (lf 516135) (lf 135802839924772) (lf 516135) (lf 516135)) (node (lf 105785658228184424664121374) (lf 666610812592488462) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358772929) (lf 15570108476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 85232590957989897477251082) (lf 837765197866680366) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 1071965574978715718) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 87970862596116) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424565) (lf 8781695136252470034526) (lf 3424565) (lf 3424565))) (node (node (lf 122608365592719) (lf 7084360464600666636328) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466157489704943750) (lf 74772159791112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047094321) (lf 8560172040397571784730) (lf 7047094321) (lf 7047094321)) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 1135014319085289502) (lf 84122371432583) (lf 84122371432583)) (node (lf 127555698237576) (lf 1044933529370951694) (lf 127555698237576) (lf 127555698237576)) (node (lf 1108007568553853078) (lf 107756703219724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889361469) (lf 122052099571748) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 117108525703317) (lf 1144031966183538774) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023575) (lf 107764152565808) (lf 2023575) (lf 2023575)) (node (lf 70925010329681) (lf 87970459942926) (lf 70925010329681) (lf 70925010329681)) (node (lf 3547567) (lf 1153029265336959044) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1135023663994601556) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 140754065293392) (lf 1581121) (lf 1581121)) (node (lf 7047274537) (lf 990873288056471572) (lf 7047274537) (lf 7047274537)) (lf 3547567)) (node (node (lf 106113677910173) (lf 98415417589768) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695939) (lf 999873890375827464) (lf 1695939) (lf 1695939)) (node (lf 2007251) (lf 8191345245313766752282) (lf 2007251) (lf 2007251)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 107214867136570) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773784) (lf 12013600776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16040845519) (lf 882783596853706764) (lf 16040845519) (lf 16040845519)) (node (lf 7852433461) (lf 990879885126238240) (lf 7852433461) (lf 7852433461))) (node (node (lf 147335430619140) (lf 1116999921649516590) (lf 147335430619140) (lf 147335430619140)) (node (lf 4362477615) (lf 84666422288410) (lf 4362477615) (lf 4362477615)) (node (lf 53332555767837) (lf 107757508788236) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985951) (lf 1071964470836232240) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14429642899) (lf 783712106733486108) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 5369200691) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 8191237152325639897102) (lf 7181492323) (lf 7181492323)) (node (lf 3227927) (lf 8560280150977884684358) (lf 3227927) (lf 3227927))) (node (node (lf 87971467575444) (lf 9297942725255005323292) (lf 87971467575444) (lf 87971467575444)) (node (lf 581699) (lf 1112519964743286878) (lf 581699) (lf 581699)) (node (lf 1117020815994978472) (lf 130851816718356) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 109964250251288) (lf 13221666949) (lf 13221666949)) (node (lf 3154452519) (lf 12012781580) (lf 3154452519) (lf 3154452519)) (node (lf 46734814781461) (lf 999880487445102604) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 120957017227296) (lf 2089207) (lf 2089207))) (node (node (lf 87970662170760) (lf 1135014320964337722) (lf 87970662170760) (lf 87970662170760)) (node (lf 93091568007182266614972436) (lf 1112497970349654048) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9298167940976811344028) (lf 15570108428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067577) (lf 1071977664975962160) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715094446217) (lf 1116979578671136798) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 1112511166905303108) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789637) (lf 8560289127390813863950) (lf 15369789637) (lf 15369789637)) (node (lf 3195173) (lf 127558113624156) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 9150593952646429409308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 693629114774667272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139654017630414) (lf 10335158298) (lf 139654017630414) (lf 139654017630414)) (lf 3457381))) (node (node (node (lf 11208351879) (lf 1026927927893983260) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 135805658841100) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098995421161226388) (lf 87964151709708) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523849851) (lf 107756703416356) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 136352865214584) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 12013142052) (lf 1564857) (lf 1564857)) (node (lf 122610245099679) (lf 8559955861018387841038) (lf 122610245099679) (lf 122610245099679)) (node (lf 141303956119745) (lf 1071984262045827132) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 120409073885339) (lf 864793392700719162) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 655411) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 882786895388770324) (lf 128108608413863) (lf 128108608413863)) (lf 3408183)) (node (node (lf 1318945) (lf 7822257249148155150376) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 1044909887320358920) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007733) (lf 8560181047596826542106) (lf 1007733) (lf 1007733)) (lf 3391859))) (node (node (node (lf 92918464454789) (lf 878304193193394216) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550791331) (lf 98416223191060) (lf 12550791331) (lf 12550791331)) (node (lf 6241869907) (lf 127550328438796) (lf 6241869907) (lf 6241869907)) (node (lf 14020102025499227422780) (lf 14898937892) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 117110136348821) (lf 1144037463741677664) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639465) (lf 108863664209968) (lf 3825639465) (lf 3825639465)) (node (lf 53332555735073) (lf 882783596853886990) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913))) (node (node (lf 51129237069837) (lf 1135030261064368224) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221944865) (lf 16577708126) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500738601) (lf 8117450179329202356244) (lf 66527500738601) (lf 66527500738601)) (lf 3260741)) (node (node (lf 123705863954585) (lf 693629112828510216) (lf 123705863954585) (lf 123705863954585)) (node (lf 14832738501) (lf 122054918258696) (lf 14832738501) (lf 14832738501)) (node (lf 2056419) (lf 9445777885523826507802) (lf 2056419) (lf 2056419)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p24948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x421604c86fd0e2201bc05381270352087202cc05700b13e0e2a5859a80b3016417c474da08201bc1858f8285130b6c3b087ef0e9a0a22841c41f0912143427247018eda1c0204ac19913b5024e049801101293e160259040852b0b6c2f78f850ebd017e02f8295016d420624586089edb3db48314f0d9e1a10342078f38a0d309b417c4dad9b5a06248344dad98ca05f46d6476385b61ddc3b1472d8ff21cb283fc52b0a960f8c2cd4da99b5231846258175193136a66d48171031637326d4ce1f02fe36a283ec6fd0e0b1fe4382507b87520ff27c9c0271f2537de1c28eda998b0ac47b64c559bee33140c08c549bef05f40ca8df6a0f30714825466d8cda1aaa04ec027013941de14782f8a0eb015401d808a852f1a9414b85c486670ac41b68332a0e70e4417181d8a0df41bc0c48173031a314a838c2931ed541be837819503023112837cc6902fa36c2836c2b1066511d632184748f8f1fbc3e3506b885e18227c9c2651f251f7e3ef85eea0bf0a4c82f506982e6313a827c293209d01d621d84c280e701d40008072a0cf0bbc1c8506581de1c6e3f3871a8f671fb43d9479f8fde1e7a831c2930b89404e24490128e7b1db439e4ff38c863fca830c37f03d9417e14080190175417619282809e230c441c84f0d9e463c442098f0c9e4710242038f22a0b7124c1fe4167892a059a82cc22d050140f6287903ca0af1a8c2e24fb787fe3eda82ac3ab0c11414e18d8390a0a313cc25447d3827602323b4c7d30ed11c363b6870c8e771f4c39d504f850200841fe504d80aa0312825c0d513b5412602a80bd0169411e013809ea08b190c31f84e2a0870ba430285668e57156c2e1409d813a1c0c38287f70ff21cac37e8155000e01c2816c1cf2059410601380708e5f1f4c397503f89fe3d0281ec6a309d140ee02d83db07a540e61c6838f05f140de1f99035856a0acc011503384ba08ca818cf3d09fe3902817c55b07b20f4a816c293017540ae14980b68ea71ebc3a95029839e1392813c7950f52109c1f684a69fe300cc7f85025a04609ac17c502384da04fc0485021807e0ffc22983bca03f100c1fe501d812e00bc0c1809ca037072c0e682f889d709047ae44e789d60fe42735019823e11ca7e5c63f06de3f2a355c63f0d55405e32f86370d6616e434b470f8e1e1fdc37d501598be05fc70c50138a1a1302808c77b0f21403e019900d813e402e21390098e1a1db43ca500786d60e4a231c63d08c53f8604f870700e21bfe3f386fe900b3f844024f918c7a3e427e6cfcd057940161918f909b83062c6e0432d85520544196500385520cb2800c80710093ffe24381b902a93ff610883969ff708341cb4ff99fde027a3bdc7f90ef53fde0aa8ff59ef61c0a7f8cff10139118e2ca84629fe710bc23a4ff187623fbe386876d0f053fb63c487e70e251dd63ba877710051d5e3f787569fd7039c15e4765900e1d927f4c24b0ad13f9e29d86088cab18f419086549fcb0dcc2e1479b8c6a18447b9864d1fc21e6a7c1c26705b63e0c3a2475b8326314a37bc6f70eb50af615382bc8f331ffc3cc4fe39fb204c2162c2af062218b41624fe1900e1fa23a5c7db0e953f7e3b987ed8fde1fb27eec6290d213f6e0998fd98dea1fca164c2af05913f5e3a587db0fe13f56157831105893f4e0bd8c448e731c143fc87389a97352c0bf8d769fa318b43484fcf8dee1dd26fcc36b07311f266fc8cc702e239223d0c7a10fb61f223eec721025d1be637c87dd0bdd3f363b887558ffe1d527e5c66f0d551d7637c875d05b51d263f787488f87201c3e14fc9825e0b6c7c187208cab188432a47d98fb61f626a3c18b1a8d1c96185826902661d2c3ed87248e4f05fc0b88d588deb1bd43934fc7856218fc337860885870abc16142c7855e0b1a7e2c66106570aa41954fc3900e1e6a7e0c6670d51088e0ce82228e3b1f4c38e4fbf885e117a4edc48f02c90b0615782c093af26344eb833913b53ef6321811b085e11ca7ddc63d0c463eb23b7c2db1f061dba7d4c63d1f510e6e320824d0a4e159a0a6c5f30c0211720a2c14d05c605121cbc39b05be0e5a7dcc68d0dd612ec19086250cb13ede0ce845309793ed60e48fb381aa05927d8c6d706d61aaa13ac31f04e91df63f3877c9f5f0bb41c9465b863a196a1e9c3a707a5118e190865a88b7116c2fb846284ef17cc300845884e709cc17082769f5b0c8432c4fab81fa117a7d4c3230cb11d4638287f90ea13dbe05a80b7011e02340918371063e3dba379c09f0e0e1bcc3be83b29f4f0c441ca4fa58e121e9e3e987a69f4700ac13180709f4304ec0804f9f8f021d0e3d787429f3b12443044f9b850e3e3a7ccc49507f93dde0188f77013f025c04f4f9780723e5612e8f93809601c27c8c6210cad3e3e04c80a89f1b00e412f852f046d3e2e047808d1f130c7c1384f8788d217bc3ce8f858ffe1f7a3c2c7f70f093e0e403875c9ee30144054437586ea199c7b84f818e063dfe3fb870e9efb04e417c4f7b8fee1caa7bcc72d0ff21c427bbc2371eeb1c1c3a0c7e70e811ed63db87b49ee710a42344f718c7e137436786aa9edf190412582f89edb0dbc33783329ed7108c05d4f698636084c0a54f678c7e16f47b2c24f0ad53d8e12585669ec3046c23949f18c7218ec4f84f5f85fa0cd41c34f5d8a36154a323c6350c8d) (q (ReplayFast.packedGroup 6 0x1f8c1e84f9b882e3e6a8a7c3030c9145363a48268a297032c849436f8cde0dbc354514986da05a2865c0372195451e3cb867aa28b0cc433951438932125c8a0c53f0a8e182289fc3db204144f62ab90dea2770adc119413f85f204fc83a5139824611da834c26b20d144de244901ea26b104c38c5133862a0b1a83bc28b20ed44c623283c4a17713d485d512f833603540b4512d8dfa1c148125093835a1e7624381548a9b103c2a64429885211a422487990f391d163ae874504d110e6011848f01aa05a44ed836d08aa0e9c80f9093045a106430481db089a11b421c5087874e421a895c13705f144a603282f8a24f105489340ed819603b2893c1b3014d44960288411035605c4891c0a71f02028a22ac4030d1e115426150d9a1b21822890c04500dd447e87f80a2900f106c403511d8e3a1c2288dc22d0a5143b631390eca23306e43ef51178802150c80c5115a1fa3dc2889c415037202aa888c1010c66040a887c1cf08424122886c0bd0846017c80d9048a2170fe48245109817a441e02a902b884640aa882c5110981440e01991018a5e027c87fcfef076543f638890fb8e0a027a87cc101020618cc16150f7819605dc3e750f587920a0c879c54b0b8543c61498280a1df0e9420083fca127126419881688e1f094c038406da1261c3c036495b882a256a876c3170cad436606b84389fdb0974085d0d91f0904161e48fed1ee1004e0858013020943ae12e90e9a08e41f482050e780123dda872c1c50175438e84083fca1c3125c30447c58f8a1e3429a50df880616ac83dc68f0d0e420483d8608a1bb07148484f93a1b23e4a86dcf9721b341f482350d78322110c3f0495b8372029a48cc3b11232039c4ad50d588460a4c86250d39f023dc2856c03d215943463448608a19f100c866c68d0b55432e22183b0a17f42fc2d550c98cea16aa863c6eb0dd2199c35650c5816e07d405d50c386de19bc3564fe78a823f9a3d7c5230acd1d7e29a87af0ebd4306366869080bb02d402e82f88e831d0438380a2a17f19d42555093882e424a85ec48302b142ee23e84a69efb05047be50b98e1a028a85bc52f076542d63c390b38e0a028a858c62b0d2142be3c286faa15b0f6c02d808ca1571a8c2df50a9819605ec0aa46718ce20cca853c11d0242008a852cf7f014d428e22f84c2a143156c1e74f99883e3e6284fc2831f1d427601a823b01de14ac21d83c0a137016c011505d844a417284cc52b046d425e3189095862a0b0a849c0451f3542460cb8fb28797152c23283caa11f113c304508d832200bc051508b807e0f027afc1971ebd1f4624a87d0a113110c1da50798d461b9a831c03d00b60f6c047503d8876129a817c483019605622a6c54d0791409601380a2a0470ffc01f845307811cae20d872a9fff121c3ef4ff1808a029a09ec135027a0be27dcc41b07a13eae0228f8e9ee71dd433e4f6f883a018405d4f5f81aa040a7aec2871ee13c8e0dc87cf1e1b001c05348078ab60f4a3ffc41d00c202d23fec0450e061fe67bf8f8e8fef0c943f7c42320bd1f9e2018fb88fcb00ec81247e380aa3dba3f0c0971fe11bce01986f28fbf00bc7fb429788460a5a3edc03b20451f4620f903c8f9f026c7ff44eb8c7213aa393c1770e4d1efe3198faa8d3318e47ae45558c7215522a8c6390aa1154e31c855287630e741d843b5873a0ed21d7c39d075d0ece1ce83b288d318ec234464b8c763dca31ac6350c95193e31a864e8c9318d4324464d8c6a193231bc6370d311a6e31b869a8d2f18dc34b43cb873e0f2a0a9c09b02a5056604d815882af026c0ab43c5873e0f121e4c39f0791055604d81548157026405542bf854e0afa053c099014d0f1e1cf83c68f7b0d4c7af40a1812e0282051c09701451ee60cb90788eef1ddc78647b78846418a3bbc4051e451db620d902e8ecf1ddc3b347298eee1ca23b0c7ef0ec10b6e3f782da8e2f1db438b43ef8ff20fba007c7f9001d1cfe3fc873e8f471edc3d147af8fb61efa3d5c7ff0fbd03463ff80d08f2f1ffc3fe478d8ffe1ef22d2c8070b491cc640387308ed71ebc3b541138fce044a378c7e70de11e263f38788885b1fdc21647198fee1c62376c7f70dd91e2e3fb87aa8bdf1f942f747618fc217ba3afc7e30bdd16963e785a48e3f1f442d245218f721482216c79708590fbe3c683ee8e331e2c1f742db8ec20b6a377c75f05b5044e38f811281a31c64068400f8dde003a378c6f1001d1bb6376800e9ee3104404c8f70a03300f41df50058c7a401280bc361202d3fa63208fe8886f10dc80c4fc18c7e3f027d8c63f1f61196e31e865a9f5b18f47d643d7874e0f5a1e7c3a7079d1ab631f86ac8d5318fc3544439875210e232cc63d0cb10ef61d283bc81bb0ad406e46578c7a195a2b4c6410ad13d963208f648ad719042b545658c8215927b1c6411ec5159e320856687ab0e9c1ea43d1874e0f42294c3ab0a510eee1d283ba87830e941e043bf874a0efa7b0c6431ec111c6321847088f3190c23c44738c8611ca23bc64308ed017e211805ea08717f48215021874a40827ddc5911f7527c631a89f09fef025c0bb80cb1fee028a843c41b07f9420624690808a8b14f42a28608a0530e941f483be8e9b1084244850d205102a60288099073e1bf4388878700de01c405380a9078e043c1af823f0e99) (ReplayFast.packedGroup 6 0x32c29d85d71ef1033e0438272800711ec88981b90f9e1c440058003055a032c06780cd0e5a1cfc61a8a37147230c40ab9081047208dc19383290a320bfc15d825505292a7665a8c4f236630e2549d1c505062a4c553848b091a123c244847b155a46dc8a08a7f161e446454e4aad8a562a1a553c52b09161234247848914ce450454391b6952747141418aa7152614ec5399080952714ac245848d091e12245f28aad2282175c5494be59da234046978cdb0062097c15c80a31eea08ea556c5d7150e3482553d1c50a56123c5568be51da236dc5538d4d0062420415c80a30a761c2c6f3874304be08ea5f2d1c5155a14ac141848b091a123c24485d7150e2f9454991411bad2f96247853b0a862a8c8404b7f8a764202556d1c505062a3c556802f238a0a0c5478aad0a561224051870b0e061d0c7bf8b7f1da239dc5b682b9210208ec29d825f23612dfe1418f7108163eac7c780090bae2dfc11c82b917ca3b744038ece96ff2f4474388071cdd2ab6295848b091a12245489141150e3602547d1130f9e1c4400190b294eb11ec5568a7514a62a3c88c8b7e950f00cc88f49d193a200cc0178a8293a3028c3818f7f1ef62a1c539422d856608b4840412182422d3a397c48f091a04742588cc523061b9a1b6c293218a006414082b11ed90476246848f07f20474149812120be1a348e2867123aa2d3a13ec72f0e12028a090c3f90c8218fc2e3411d93a2123c24483fb239204741b6827d214e077208ed1c913a2047434591d7097d0476247848907f646ac0ee82f7024204745a782790045475e4e891c9095e475c247848907f60e340ee82f7024204740118279169e47548e251d78c4a1baa8e4d1d313a2122424780152396077417b82eb23aa420429d848913a2123c00a91cb03ba0bdc17591c9091612343469141097e10ec65f91bf1df94756345862f097d474e1fa90cca39b315c7bc80cb1881472e1b8836d050147268e4868d097d46ae17891aaa39327442b691c9239647328e8c40b0155473e01d80c0a39b12bc244848f0dd61b9c32c86a505c607728e5d1c9095e2744246848f09120fec1c6918303ba0bac17b8121023a42045a7822d0046472c1dc91c4a39708041c784af091615b432c845f154a00ec13983eb13df27bc4a651c9895e47224e8c68d097e27448e4c62f2389471e19e81511b9546de6b18dbb019646da8e2c3f50b552746346821f091e12348c1838d071e08748de8b4f051a0a0c4e8514f8c26453a8d6c7ed0fad3efe3b287fa93a346f41fa85ab097e123c246918309163efc2a183b7228247041388659154a2aac4f7898f13a205444ee49ef8b0215dc4f74fbf818246f416183f50b5612fc24583f9235a3efa8ddcc49183630cc06591baa387375c6908ca51e0a44646c14f799882315c64d8c271ef233228d6d1bd091614ec84082b508be00ec87c4fbf84e23efc8d651c18916123424784890a86114c54991409f7f016c2a486050a460be41e983d70102047c0808fbea37f00cc7fc83b0a35b117c2a483e1007618148d651bd87f246be320863f0b7d2e6e0158ab5808a01c2549cb2b156a29dc5cd91af15251bce1ce86f2a36f358c0bb91b6a37732346198f79190146e61fd82eb00ce40d28dbce9b0f9e342a8dac5890cb146ce06587cea3633b446978d931e6e46be0658f7982f21f3e8898f790f9d2d3e140905905664202552c5bd0dc12a1e7b88a87169e43dc55251ad80b202424f6d1ad0afa16044f651ad93ca15ec4f151ab85ce0dc482c9080a0bf087c8c1905ea35306a427251a782fe120c0aa51a5832242347d2cfa5094d468e23e840707dd1aa638387050efa1e441d88427087613bc25f44c580a20f2225fc4bf07ea1312198c32f06621aa28cbc7051efe465c05151a1806645ca8cfc08d011e091c7c4519d80a20f1a3f1c03d07b61f8a854c4832151466e2119048a3331e3c21347158e161c5404f91978002029a8cac04b078d464e0bf91918066028a8c7c5951f5946363078646a317199c26c8fb0826704340f281328cd319a41fe518986c21a5a2b8c5710d31201e1ee805b100d461e1d283ff07f9461637486e70c423eb28c1c36520d94606030841d016d45fe32f8696a2fb185c18383411fd50e261ab8388a2f7039c097433382b60cca8bcd16b1f1d459e33386aaa0a311f4828514d8912107c1fe5149a29a20023cfc18b22ce1bba2f6c7c70f3e154c2f6846888ff012c23e847e8e8f45247d9453584ce14d43c68746a2ef19247ef8386a11f115c8475175a2ea40243775175804e45ce0c580a2a2e3034421350a5a14a1bea7dac1971f6945be31e8598a2db150c81146f18de21c1a8b4c40b22d2109a8b5c7170f2945a63c78f7f1fe11bbe27f842681a31c043ca400f801e034437750fb8d1a12ea3c3c405004e43ec3c347898f121e4a8b3d00901451e1e02586fd0f0e0f242bb8f84a2cb120c1f75163805e027a3a7cf7f0e9d14961d385250a46008c1ea83d3083210da8b0c415036602aa8afc4191f7945762af82f8a2b710641e940b187f202c47d951598c620b0a3c0c3b30f021e0c3a18701046e00240385157824e041a8aac493092245028a9c7630fe912060288411014d11fe240847f005a0f1c037810f07620ecc1e383c90882146c7c3511787be445a8a8c28701551f8e20e805b07a6))) (q (ReplayFast.packedGroup 6 0xd1a8e9c04b03b9473e2028a7aa39b11f48d247d380761f4a191c3230cad47260e69068a38710641fe51c1a0fa01ca842c045210946ee0788022a373101c2788426a353101c8d450558752415284ac62d2129452e0b7914aa36f1be43fd51b387da109a076c16f01d946c61cf847d081a1c62814c03f20513ed624a8fb48e0300f41ed83bc8ce31de43c18f7f0e023e3c14e807082c3058433851aba19604ba8d4c4f9084d467620586eea26b11f489a518f81aa058a8bdc11b028d19f6330867ca2ef1854330867aa0df187415e4da9a0de36a2899c4cd126903f631980fd2265456e12185b70d31454e307857f225b0c343245129861e045288fc10f025d3f163b28fc4a2230c142c086130d9245da87dc625231d43d630685810c9142e630c82bca1670c44853c62d0585429636d831d1f21428607a819e8f9f184c3e746378cbe18da7bacf750471353e0be818f1a9d417e378809e983b120c60e8ff50141402e33186369fef009c022912d00e13db63138ff682ab3db40aa4ff7862e19627eac411154d3de6051834d0ed31da43844f6d87da029a791c63301fe3f5276ecedd1b5e05fc71f4edd82e2062c6f64ecf9d9e33dc0d68d349d9f06e40d58e409d0f0e9c1d482f69cdf20a401146cd8d9a3e426ebc31d0daa401a38bc7170f6136060ca80a09a4300c404f40cd819a04340aa455d808e1572685c0610045048620a8120996b0c541604c81a14a01ba4edc0d52122125c4ed8c7fa22211640814c7980320e6c1e94c4980b60f4a06cc0d903860592618c18d20c130860698137020d30760bf81549837083c0fc87fe982b0aa41ad876297cb0d8c34d4a9388222a4a3afc5a30ebd2d3e201914d164f19b41fe4aa780a23dfc3c290f51f1d2a96241817502a92a8601683b0953b00cc1d84a938f0a3dfc028919d014e11948d44a7b80960f2253ac53f0a8e420425d40758cea01d2536c12308e529a60c587a9895242e43d44a278c561172500c4890a1643ea4f7cfa501412746180917a926b044432547cf860618d2031c06322511cfe313831705851cbe0fb87028dcb011420587030e0e3dfc37f8f8f014e01c40ee810d06be08fc1858fc88bfb05f40fb455d80921d72214d00b01450ee60b8919086db018420e83d08653106c85042f7823611d20abc231069d05261a9915282830ffc09ec03d078104e6208919c826b102c213412183723fc208ec18f014504661ff83ba822b184431a407d88ea456c239407b808a42940384077899a10a2001c68d00050166088879a800701f403d800300b201dc08e848d091e055c375838d23a646f43178b4f045a0a34194868b022a04f4020407d823a000c08c40598006047403e84af00b2046618d86ea80b301f408c83b9000612bc229845100b201dc08e848d091e052417b908122362a940ab8b4e823301f42298451095e0164001811d0dd60e3c0a482f7045a04561fd80dd82320454011405980b201f6346807b8006047425f82090dd50166247848b023a04ec09c80dd007a050403b8003095e114437083fb0c7e1a941168059004501de001811d07ea0fec15a82b1056617e40908283052604d41b6803d004601dc03e807b077a40642578aa50bfa27bc8e0436d856a0abc09a829105ba0bac0a4811c85230674229803f021104d62fc82b102420a4c141811d024e04d45b08a73081601147c787130dfe2cdc0eec02d00dd04d62fc82b10c0a474c2a4812105260a0c08e848f091211ec09a81dd100e1574397836d0522157451986e514d10db658c8a4906da2a0a397c55d14ae2c9c372c17d13a1157651d8aa114f60db60c789d08523444c388870514a20886019809e83bb289c4fc8a0113fa44644fb41358276287a07dc40b1f1d03ce022804b14d9000e08e848b091e12241fd83f90c7a0c8c1b6822d0006067409d81350cb23d840ee84bf01f603cc01182210522019c850858f23890a461498297169e0ac417c422187f2157414685c283bb18f41fc86db0d9a1edc2e285bf051a0a44345855b03ba46e48e782208d170a3414882f88a3314f428c400386da04741918659091612247b0863d07f2474c2c785830b860f3c29d829321020fe42c185bf0d9a170c141863d0916123c244854308be12fc0b689d1000628ca28cc55722350db6345862323890ca614682911ef907de7bd8f7f082a3c8a0abccc523061b9208ec1570bf217c41fc848f091a04740ce836d096205b4245848908f647148a0852b0c62188c2a086eb041a07dc194851918662a1c6b145198e5e306c6468c490a321f3a397c02f0e5e3fdc39f81b9150e342a39fca871d351cbe5438dba865306740b6848f091211ec194873f0e5e3b4449a8a75150e35ea53ac02f01461c2c38187431ef628e473b90f71b6d28e612f82b9047524d679b8d932232379a397c19d02da123c244847b0e5d1cfe5f2872f950e175c8e143298e5e30541948c1e8e5f1cfc2eb8ed118f232d4627872f18711f3e0dc89348e7f31fc62b8c411992326c397c1b9057224d228ccc81057231ca0abc3f9091e04741b6872f02ae0482194c037183a306461382b904be0aee1d98f9f0475055e258819d02da4714244848f14ea0a0c54991bb000628cc0ab8c208007122424791bb153a000c51d8157a10214ec2eb91cc8007122424791bb0a56000c52b8c3f2102) (q (ReplayFast.packedGroup 6 0x3552538cde32296363a393c72714e2060c0c88db094e31c9c6a38d50943b069c51181a28953120c0bf84a887cb0e9c1f28822942f1904321806107ad283650681950322354a506ce1f031e3562502c0a31fde0ec24fdc4f109fa303a3e8cb7b08862a323dcc13b20e91cc632083d68bd70f8404745e58806438a1a6c18b21750d2620185aa85ab103c8ca42d1963e46a2153c407090e1c620edc48308fa37920a9c2b5056205a203ac1db14e22c0c5af8033013e1c2c3b587d100ea2c84346867505520a9c8ea8ab7069a0d240c7838115961ee454b40758066027c15687031ef61c2c3b587430fa2100c24d81db05aa17ac16885e505520a9c50281df142e2c841a68347070219e43fd873100ea054c4fd8a9a82a705640a98487038101d6019809f0e0e1c6c385876b0332123c03a8a0c942f2814019809f0fa2100c0b690131642063c0be8a0d1562101c3544a0d8f722a2a502c033013e1c2c3b587d108062ae450e8a038a5616aa3e8cb03152a2d7c5bc8a030066027c385876b0e860aa415387d1155e2a7c564834713f70a848eb47d196f2476c019809f0e0a1e443858743141a2acc33a8a1713f61f448dc8a7d1f6a2b924fdca0513f6287486e852b2389285e0e2904907f2108c86e85d1142d28360e28ad315021f4486e910b14192a565818a9915822a547684a99953200cc04f87050f221c2c3b5874315721f445548ac5157a2832562c03315892af655e8b290dde2c7440385d116592c2e0d4869309ad01d615682a9054e063c03a4a9580662a5257ec3810ed3028c3b4834695c71e2c2694add8c5e117a3a0c0330e823e32557caaf1406065454f4aaf964a05f45574ab995722b4a24cc49921c12b6602a80bd0fa52b2654d8a0315c52ae68ea8ab8956f0aa415386750d1a0d341a4817d07022ada562c09f0e161dac8ea8ac495670aa41538033032a3de254cc033164a2c2c5648a95a3aa1da404f4a39884202ea511c0d502d517fe2f985ff0a91017680d805c942f2e5c8ed8a94942719048b74a098c5215224ffc13720e911b680891b8823f047c23649db832e276a2fdc035147114962fd852493eb0a8488849f382fe3072377c4050ddd246624391188fc3107c85547d1805640ca378c6bf21e9000e28880028ae700e485b4521805642da216c39d21ad0e8e1d1852087430e8421644eb806e4222262c423209d10e62b7915a886f00ec610435d882213121a5c35d20150b4e31291b4839307243e842cb82f640ba152c57309d508e6321843683b70a9437881db069600cc04f870b0e8608e45c282cb15522aca165cb110ba22dba152c1db08060d2c019839d01320ab415586f1054a027c50987030dda011450489ff091e421c5c285d1142d0a9603486f10ada076c590834b0fc200cc1ce8099014a0ab415582a7013e1c2c38187430ed61bb402182cb054a2bf456c91dd0a56100c15482a70b5643344fa42cb859617ac16985e505520aac153818923aa0d341a38acd070608cc8a48678854b0f7448c803b0fb60a940ce813b012243e412980d504662a6a152c3a7054a27cc54c819b01aa10e24fac67516b60e041a441db96420d2c3f08033073a026415682ab13ea2abc585809f0e161c0c3b586ed23aa010c028804515922d2451181db07ba2e442eb8b6683b70e9c1d680a5054a076c48c4ab38b922b7211cc403156608e454d8b4d15b12ace5598b51169b123c8434b1fa0220eca554c52f1439284e019839d01320ab41558a13008a417a50ec03314391bc6019839d01320ab4155805120bd0d2e1a5817d16410d2e8c8870303ee0d2c5be87e120ca2de21a5c2ad055246443818f7b02b211ec0a981a903ee1c2c3b58099073a1bc4022805115521f841538b1d1692284c5a684030a1a2c7c545813b033a087c26083770cea0d2a58fc2ad055246443818f7b02b211ec385876b054e2c7c21d84bb0cea0d32554c2ad05522aa40b8817d1579419620c83a7226d2aa68c887031ef6054c0d58ac492332a2c55489190306063c55e4919814a2a2c55480c312312aa65548a8a9feb123c0cc84c095531f8401982a9054e2de45548403091e0664590811d031e1c2c58f876b08760d3433a84c2923300cc15682a723221c1c38d877d01d6049c049891906260b0258fc033055a0a9c832919080eb0d3403a80ee943b027c385874323b9135623e84d48fcb16e426b41db80763ed40cb813b13b602440e381c30076035401182450fca28740ed4a2588764782236c11b08da31fa11cc03305560a9c2978238943b00ec06a813b032e0244080831304e1280e0bf91931fea477a3f0c7e11406062c0bf8191143a289454e843b23c528963be879323722a2c5548ac51f6a2df250ec7e1032a2c7a501c033073a026415682ab20be011450e47e1873a02643f086f12322476c02287030e0a285c4fd8f7b0f22102c8dc86ef23be28945018fb513fd1f863f091a10e0a1e448ce8b5e8fc30e743f0919123b610ec3818f7b23be478e5548a8b158a478601d813b1ebd477e15682a921791bc615682ab00661bc48c84fe59fca16fa291c5230b0e3d8a8edc033055a0a9c846844323b5477615582a7006208e28edc19120cb419438351d9873a1f82825c19b209540661ed9018a0670aac1539032a3af0aac15380310465447688e80eaa3ab0aa4153818906fe) (ReplayFast.packedGroup 6 0x28438287910bb217445d38b431e1a2e648d4844d173901e60ae807f160a2b1c1bf82b305620a0414182e705ba0e4430282e90cea169c0b182930ad61d3c050870b0ea61dac15185d10bae094c5168aed1742055c2cd88cb00f225ba3a7cb050b53174452e4163960a0abc061895912de058c0508a3f146608c47b8874f0545058e38587030ea61dac7bf82a302ae404a0aec07f160a2b1c1bf82b305620a0414182e705ba0e441578a4b15b60624050870b0ea60a8c2e8825316ae0a4c06189712292169c4b7407f960a2b1c1bf82b305620a0417382dd072224dc0ae80c5015e26cc03f81630b52067c5b381a68b530ac415789251345058e15882b502da06240b98163147501fe58282e705ba0e44563837f126e057406289b305660ac414080af074e018481a807f083a0a4c15a85a70b520ff44af8163124206240b98c4492bf12c40d3492185620abc4d189d7136217441188aec82bb10741d382b1055e25c44ac895f0ffe16a419c83fd124212c40ae81a2926f0e9c15982b105020b9c16e839105d20abc061829912e225644af841b0b4e16a419c83fd12de248425881a7034626cc7cc815d04de24dc8a48a6503662b9a4b8c2b1055e25644af833b12e128b6516825d15d945264a5823112b144ce7c09190a1371e448cb878e9aa7009c6a94b6785620ad45b3454f88020f642a750878806421a214c02f08513f3615982b5074e426a4d9c3a705660ad401d909a934b015486e47bd85fa0cd47e687bc924b26cc19d89a48103010c011407980f2020481a492185620abc4918921066a2492897ca0b0ba228b25cbcb61170e174458245e58a82179254fc061083a0e9c5cb8c79153d446e37586e70ca61a9c17c4fe19fc23cb288cc6310c113f8627a8f2a8993403c8df849f150d10ae23d90ee85ab009c04b804b081e0e7c7f0809f0e061c1c38287850dfe1e448e782d500de109c2d7810f06161c64097842b09921c847e18468a22310041df510b80621e7a5bfc54116fd02ee0e980ba9aa3354438350f58a56433c66150f38a560d22871c421226d003627c800c8a9f150c1dd43a383a6288a114c54f04520e8a133c30d04cd438631682c8a1bb0e9401e9034854f071405a83f902d509f60be90d8801b121c0d68171012e104c13e80a3001a1c0c3c582a70b62135a86cc0310145435e8d48f44a18f0ffc2604477823611da85dd0bb186e00d463b50bb806200bc6af4f75831e0ae47ba80a29fe328f451d82f89aa31df41da4d4b8ae632fa64dcc9b02e631b2622cc45185a061462549ff82ee3732285cd4b02fa06546a8413f93fe04fa226c4890806142c2264f0d9fe21bba226c68d1409035e22680d702052a960d58f0d15494146202842680d708cc003806b01d53f260bf81f698170c2c0228fab014e08fc7e44c078c421a424fdc9fb180e13dc605445588061154261868721b11f1627b900e8cef19dc828447f880a473c3e285af08fd4226281900e9a8310246a04f838a563e0a83ec033013e1c1c3be83b30e0a1e4438187851efe46fc8198134a0ef411c0198d530dc93f26086835f1f91417e06a81970201413e1ee83d0a0673fbc816502f83661202560c54b158140b61ae813909023dc412186990f4244ca80dc36b0b8929f653e8ed0a02729947b88ada954f104420f8aa696df0ad45b7459d8c8218f42ce50118842074c05a500ba33a3fc680491a09fdf3dc42db835c96930abc5a44d53813e1c143c887031efe102c6a98ff103ca04d27d6cf4703a637ca7c3c6d921d93df60ca817d1bc53de686391851f5a17cc3564ebba11a3fbc2754e3d882a1c6270fcf4d180a201c78d4db18ac2446a6acc05b07a928ae2ac911a945328ac51482f8990301146404d53a08e41f48904d478c7a18fc3744c219e56110c6c64c1d8a960d72111c13b0445303e2de86e8972f01841e844fb82e206b427d4b9194f60a4c87941eb96b606b40f54a05806612ec260843b02da28125c2c52f150d1fbe66287ee96fb0f7421bc26d04d6406c0599077026e11c42fb842f058610da5bdc25d23823482070c0e100dd2de6062902a84fb05c413e8b5a96df0abc08344858b46121438c4b67891e05aa5adc17121252d462d884d2969b201434b475f8b421d7a5a4c31105f12cb615882b305012ca621081cf017516f62de85988fef42a43fb82ca89ab11940d484d4964b120c221817b094d13b623a84ec812710741e987ff0abe07340e590691efa024a3e2c04b005a01c48ca83c923a6043c3e24b21884240b258fc6d11f812c76123827096230d9c1c94b0b870238f2581c62f08b12b960958d8c88ff0e743c2847f0e312b4e220843d1f0d2b2e3d184688fef06a43fb4ac988123ada562d1a91d752b0614185c0957b13fc7584ab9a236182255bc3d107ae156c1f547c58c961e8415245c788460a4c3db8b0b0175119e27c84d681c30384376437b8a361f142a941eb83d6031c8ab41ef884618fc32082930b8d06d620284071d4904a602a907082270dec0da81ed01ca07ba064c0c900a604a42338112956746a46464137826e034c0924ab189f240c2557c3dd0fb645741e94aa982e6418250bc41d142d2a7e11c802295371a8c3db4a99801603ba27dc38509f607b254bc187088642ea511c49514452a568e581d8951706240f64a81891e44ba53ec189031e)))) (q (q (ReplayFast.packedGroup 6 0x116c0d38926940f123c01f845320963edc0ff8f5e94033dfc3c2902c93fb133476a49f980a21a8c20f81058b8a16fc141854b02090cbe02d8aae83ab07541978a2293ef0a4c0e9871293db1c0c38387850efa0d742b783b28bcb00ac12e80708a7714ec2f249e584ba2e6a05cc42301711db63b680110521278e21d854e817340ac149801900360ff405c81610501278620b915093bb434c84649d99e863c042218da093af3a5c75884431ad126c60198d510145268e01d89da92e3302c890496fa102461a22ad08108a9257e346910481c310ec2d44029805203820b3ca1d02cd251624a8937874e470a492c41900b60f4c291808e924300cc1ce809709061c6438182a68ff3143c83c47d182fe40923a7c40314011c4e02a8a388a4f093429385688d530c7431186df0cad181e0f183888c0b326461a817b189516f62798f4309e23cca279c4f309ee3caa2cdcf491e5a13f479e43c785261caa1b8c0b706e202d2195c66306550a9e0bf80a2815b05f405140818c4a195a033c94b053e2512020c061083a0f4a012c02500ce29240128067015a458c38187050f220104535840b026a02045088af70ba2175c5a18b41100e2cbc3c28f7f00a23f541e38481083e133459e408180ce0094056804114d6458c205895e80832b5405691630e0e1bfc06f82a7142201040408b2f1f0a097457b42a780f2015488780bd15ee0a9c59e85d115463ffc5a181a923350fae2fc8607055e0ad422c8108815b2a0c56a80ad15ed0bae2058faa815b00c404f87070dfe17445a182eb015a284412e8ab502c629aa056c0790bf2181c01d845901590bae03c82af056a0674175833980763e82175c4030062181c1758a1104ba2ad40388f8514d6010c5978423074e45342398ab68567107c82b402580ce00941598b048653117c25d42b3943e1aa416e82e904de176415983eb15c209745cb802d0bf20b7420d872b0ab616fc19486570b7a14ac1d987830e1a027c53043298836156c2df872b0506181c17586a302c611cc1eb804321d201c452b8a330df6101c3fc42b38bae17442ec80790c0e0bac159833915de2bb4194841b0ab642ac2394339805a097419c852b0f010ce62cd855b172d0ace30285f905ba0ac415785490cb22bac159825d13b227744a689e313ca14c418186490fd61d54837833506722784106898e8d530b74174826f0c0a17e41f186a90a9219644f68b808d532c1435482dd05d209bc52587131f2e2b82389c02d0dfa1bec3bd878507663e0c8e746a9805a0b74174826f013e1c0c38387850efa0ecc295859b0a96473c5a342b384ba0abc4ec82b9165503ce2a587e081030acc15a83a71a1500960408011004a00ec0798a7314a2027c38287910e0e1df41d9852b0d521c4c21691b915211c4e205900f0e26175c2e885d920fa1d3c8678b4b1726201c5cc474f974a2d744038ba68e272c3c58684f706921a3458b46a9951a10b458285d70ba2176483e86a9170e201c5c046a9969611345ae41f388064532079cb0514a22a3403c80bd054e2aac03c910f0ba203cc82481a91ffe058c5ce40f38ba2108c5c3408180ce01e40408a730bf2181c15782b500aa02f481a80f3104a07cc22f8459033a04020f9c5f90c0e04ec22f40f380aa40d41fb9049017a0fec81b843b015a03cc0f981ff097a1f42079c2af103a20440738a8c815b04ec5b7408180ce01e42fc8607055e0ad4040813b02022dbc0ce845881033f340408b470bae41f45284081959e2bcc53f8a4315fe063c5c2907c80cf020435480ad01e6011420580a5074a0ba415982eb056a2cb4011828300ce3e3c14887110e261c1437f89210e9e2baa490c04500563e8c04f8a5a81e702941d282e905ce0b7415982eb056a008c50580670bae0a4451440ad815a03cc3a7c5d7159d03ce88b8aea815b445c4908a5b222e248404086a91a421c0c7bf80ad1f9a2d4a056c9591ee1020635480ad14ce02044fc91170bae29da040ca3314ce0e9415982b501e60a4453b8265010243a2148c401126d03ce079874e815b1aa405683a505660ad4011804305221d3e49290e8852326943a740ad947e0e9415982b500460a440568b2c85230b744d282e904de0e9415982b5004601840218079055e27dc5258a43005609742028071128e1bec37f87850f260f1c232896f146e0a4452a91b9084e174452b85d909de29740e784e70d4629824b7c2b9148d24de2a183d9077d1aa652886a9126e29ca035c00900d524de49b80250816027c4afc7031efe3eac4acc283165924de354803f007a009400889f7140e27f450782b9013e1c0c7bf8937140e27e417482e705ba0acc17582b1055e09bc50580c1128e097c1408a2905061db47b88a14926f0ba4173829916591aa601e86a90e9f058c89746a98d52058c3a742a785620ad415346a9804a027c38386ff0d522d1c7c28925960a097457046a98d520f645c089218bae2c12354c41d0022181c175836d07a611cc354803f074a17e4303854f226e1172354c163208516a627891cc82c70acc15890f082bb108c7b5904d0171055e0198a87013e05b4354407f8802150c2d5407996462b1c17482e705ba0bac1588079031206140b9818d146e3fc45408a5480f305745828ac706fe0acc158828105ce0b741c8807912e2031406180ad052643742d48ac7160a) (q (ReplayFast.packedGroup 6 0xd464e989df06b6054419e8661147e19f20a5c31501ea0bb41c88209042603f4493831501ea0bb41c88209042e0d4433a873f02960e4c3578213162e25fc494892d093a191c3f587971246198433c44778f66141a1a8c73f029603d458b831505da0e4410981fd0726082410b80fd125e1b44494835108ed052e2b68f6d212e0c5407a82ed07220824109892a81eb052c2b68f6d029603d42b6831504e1124e42b802281eb052c07a897d0926425c4bc892b010a084c062414b862a429c0a54351924e184449640b380aa02ca128c5b92311052e07e8b17135e142c1b4849301ea25f418a915906a21cfc0a589a9130e27244dc89c5137a133c4bf834a82971cfc1a880f512fa124c2858369135e2c5c07e8603029609442de86b50c0a26fa301c60f0c3626ea23bc923100a24b41a5893082971cfc4d78351029611dc09d86e1072d16f62de89ce88ef03d44be80fd06a212fc249850b062a049c15b8147071a11da2dec96b13820d2c4e544779bea330c6d08f43019600bc88e908c829703d44be80fd097e124c285831502963da41c68af71e850f36200908a86a30c548ac80f512fa124c285836906a216f44d78b1701fa085c1cb86af0dbe262430a8995130a26844ce89990c36202c4c5912d0fd2400431b917f098e13442d685b5132e266c7b084770c060f342cf8566901729fc041891e8c2b0c5407e835122b2262430a89c91372271480b897f12f5185618a835122b2262430a8315101627344c08993047e0c34896829d0fe21d2c13480690295260653f80831261202e2dc90171012202c3f687d90bba0a748c6892d130226424c4c9ad139e267c4e389cb0cc616e434b88090fda46324c1ca910bb9260604180c486971ae41a5497f8c22185c4e5497d84124282360c30d02291ad636086b5139925ee40487ed0c8d25ae4e08989099e273a495c92b125a15fc48e401d803a0a0207ac0f512d5246e27a84f11c292016494891b099e24c21a5c647100a0d2a4bcc98f136925ae58b850b06d22d0a249c50b06d22c5c0b68b43062a124c10b83971b52456486749438fc638fa249d095092626bc1cb873f0dc1124e2498cb4927305b45878af28d633b440c981811a9917de5e18baf02fa2f8a249cb17135e142c1b48213071a270c876816d231e03f42fb84e71d0e24ec24989390d6224f47e886010cd2106423a493d82da25a457981511bd91ac625086b1067a259c3608f428d63128476d8dcd0d8205444b3449389ce43b44b1897d13021ac427484931fa225fc19e89a68d630c5420c86b105ed24ee1f883f509d117de0b6918f13fe24ec7b085f70c021a444a1896312ea24f44bf815109460cf46e649439272133c4b591c7130524e649c893f1286127c35c8f42927725e44bd8943099624ea4ffcc551da9270e0b680fd062a2cf24bdc4cd099e25ea285c3150a1516f618a83670a17142c5a4459b8b7a166a358c5f70585181635889c281eb03d465a45f1831205f46d5450b8be20b0a25ec3f307f612f20bcc1790c0a142c0c889fe8c0b05e43024b43a31e32d259ed0a7097d2cbe6d68ed09657134449a4979930225e4268893c873735641e8841b07352c8e5918c9b18ad2c8e5918dcf031236ca591c17d02e238824dbc63d0c7e1b824d7c63f06d62d224d5c3670c82093c5a4475b8a5615ec5914179935605e46168181187905e60bc875a9357063c285498f931e15fc4db49a78d623b6a128c9a713561ae44d7424d849a0942591c88f0afa240a58bc365196a0c5416185f3230603d48599159072207f48e28fb2946f128c25088e484a3094451b4b0f894612844ba4b0d946e0fec7d98dec95ff03c407c80fd146e39bc4128813093e3b4a57bcaf3125212744934af3925e25dc24f897e95c30c343cd4a3781f246ea4d1c24915c125c638386ff0e063dfc0138970924b11f42788ada8fcb04ec4d147ad924a28da388c1b308fa102c27f87110f5a1f9405541d588de07541974aef806643f48934aed805a43fc823410580a210440824aeb83662782573c40b0ef21df47bf87850f26120409c84cd084d0ebe24e83ae95c30914011445b8966116a1b0c5b90d6e0d8432488050d352b6e22191a4959f091c14c4ac788460ff2561c68d00fd08ee309914f046b451c3f540058476001411a4ab7956e3af412e8c08956f097c1318bda89b7136c89c4ab18c0617d422c4aaf836606ac6fd4aab8b163fa2551c5ad1ec92a463ec880a951b08c47404a7f85da0b7c1374a77837201ea535d1d9150e1c145248a6a94e712048b5905094d71e448284a67804e42d41ae4a65883e43ba530c4010e0129760e2904894b700fc8a083be94af00fc1484a559fca2d3a528c17103ee1c0c1dc4a4b832210a2524c7030f0a3dfc4f69032948f13d48d24a43854e05fc39747758d8a0cdc1c3877522ed28fe7df900294770c4c853467f8cfe177c34042f9855e0c4c17c4a39870e3f7c8a74a3780b60f6c01e90ad011e3ef42918d58946746a48b59126945b01848c08b29018928a60158f94944700f41ed805b0121287612e82651d0128560c581831aed257e201895e8c0f0c1c30340c9836203223f1c1df15611d1e06a8746826f26943f1405780ae04da3dcc0bd0f711bc618686f0942301e456140a9882202a204ec09b01391f9e6a387e6941f1c443828d209417) (ReplayFast.packedGroup 6 0x51c4b38f3305ee46fc0fd818f1db507ee4b3814704b23ccc17b816d03f6005c00f843b0206368217bc03314d646420fdc147014a183c06083a9074e04ec17b8215040e07ec042801f07f605941fb84e50042005c00d88d711b221c424984cd02ee369a12cc3a71e35051e4b380330c1e005c00f83a71d72051c7388d271a4202f4385870717e21d0c37f91bf04ba2dec2f2843b024e002411982b701ce041c6c541479d72259c3078d3b017a096473d814717a509664b3860f1a7602f475c80330756006c1fb90db17f628c451786f3080a14ac2e8900d21be304c59089fa828f175c085c2210de646fc08587030c3609643c281468c1f183c75c460187f60e942f986008c1f330c3078745874a0e9c1f188228c1f3ccc1d38f1b03be25e44b3860f027610141fd83f307560e941fb91bf201e10ec4ec84ef09762e3c5c6907a8c1f208c034856d002e006c04588110b2616542c6882b105e20b42e8860f061e19243f487c30d320b643a24979904625de1d383a507c125d62eb85d11eb525c646888b1066a22fa4b5cf81208d25a6308864692cf0e947804963874a005c1d4801f027631fa0aac00b00123dec7bf8154825b04340f1812c92c3043c1878fe30c691f8e3f18fe092af016c8274941831e436249fc48f210d180620186010d0e428a496c4bb01fe13020aac1ab02a9061e2e98eb8830b24b40c38189031a061461e493d98423bb249cc7b3222124ce00e816888930c147b9892285831fac3cb87990d5e1bac33c83110892037c16049278d86249a498c367125f084c829492d941a061c617819318d1061e4968a15030e3262496ca0d18c124ae308864c8e4b043c392475d821a0d5c3ae4927893a19fa491c6c505420e1a48fcfc50fd1178e104905288d30c3c35c810f223e1c843948fc30fea11a42f1863482f73a8c0bd8d6480c7018c1eb491b8c0217cc0a690c708bd217e18090b881d303a4072883a901b2134428823110bd202e0728d988caf0c7432b47459fb6193238bc3110725093e2df824f0b89061e0c3818d18691c462008a5a89af149c2b483ab004502ae23e840b013213fc38891a30b6616c4055871709ad17861aa823f060a1d1229cc6830b5514de29b85e10a7120162018423235e41548408ac6900714ec56347fd806240323fdc7c912bd14961ff87010896114480c805b07b600f41fc848d079e3f3429286088f932dfc8674545839647220bbc177031e372a1e9c1a914e50f3e3218641079d0eee1ff848b091a15141dd845107f242042ac852900320f4a0fcc0e90579056e16f82e303f2056c0ec453b87f214ea3d9d15514c91eb6341868920a91e060168780858f18b416344df89be29b2133c23f053a099a08cc3d9089604622ddc2430b761a62053c40b014e45ac8ce477f8efe1df43d38793236612923d2c41f1faa1de23d1c05b07ba02423b3c03d0f591c9e1498a2c8d831a341da81568ce30114205802d0ce111fe8dc878508fd04de05e8136859b198416646b58632091c13746ab8ef21df4549879309de414233eca63142e2afa2b1c1f70f490196032856307a5051e2e8837b239d037606e814685130c2c144466d813238f2097c0e3025e3f643e7439586ca1b741ca438983c20e2231bc31d0dbe02022efc36b0cd90c8e31283228893177c2f484488c2b083c0d3460b89a20d8c59586370f462032302c6d1072516f636d83928aff043c0984579885e01f2284c6750f5112fe25a8458878312cc22c43b58a56433a1ccc17f151d0d6e23e84f10f510d460128b6086731ff482342b5855e0ad419c432d808a102c04f8d5312e243a2126ce1b12363862124c0331ff20ed2122c67320a908f61b3839883fb0dac355417586d61b541cc416f8e4e05d46298c3d02de31a20bac1751fa630ba0bac18702ea30b208ac36906ce02ca07cc7c91be205d40bf8c6c81eb2ea4647826318e503c620083c080ef0c5407a82ed0722085c10981fd0412045484a8cb501fa12fc122824901be03e4078873f00ee24e465d8b0d02fa2bfa03bc9a31d0e2164425886510ba216c4bf849d022201da08ac315214e04520a5c81b053a206208ac73f062a03d417683910412085c07e84bf04262c5c126811512d20c5407a82ed0722084c58b896702960c5407a82ed0722084c58b8949062a03d417683910426085c58b8963062a03d417683930722077c25186170d5e1b043f487eb0fe61f0c3cb87b50a123ac418a80f505da0e4c3578391042608f458b8581053a174433c89570bce26ac2a98964822b093418a80f505da0e440a583930d5e07f410983510946185c19e86610a1620043fd87ed0eca0b3408a831501ea0bb41c881fd042624fa166c35b065904563608115059a400c0a8893286a30c5407a82ed072207f4109894102962c5c18a80f505da0e4410981fd0412085c07e84bf196a463c49e424d862a03d41768391042603f44bb831501ea0bb41c88209042e03f425f821312ea052c18a80f505da0e4c3578391041207f458b80fd094209344ea89eb06b6054419e8661200637343b3918f10060b1c305850a849b052c250831501ea0bb41c986af072207f458b80fd0c1a0d4418685bd0afe15e4126850b1002180e3f68634849b03f418a88b913ce27a4318824d058d16f610986af0942183489687eb0f2e2584285c33d0cf9))) (q (q (ReplayFast.packedGroup 6 0x17ac18e83928d7f083c41045eb8bd61afc0a346f78486206a354c6a90422086440946a98042005c00d801f10ba083473745eb828e0f9446786a9131d14ce0a385330bd51aa610c882e848b0fec17883650489196e1d283a90f7d17ae35b86b3121d14ce0a385330bd643b438b865b0d521bdc47047178d66051a37bc4630b121a4c1fb85bf028e1acc48288b11122242c11885b51d0517ae35986bb11f914ce1f281470d6623421f2c377028e0f944c344b58c5e15221f2c53307ca23842c7897687cb14cc0a389050bd60c8c475861b11c225dc231856d0b122244876890b060a0a8412088b10a3608c429a4323874a005c1d4801f0646189404083e5062e0dca1f2c3a5075212d41f240e981d222ac07188408c1f183c35d88d28d8b183c46445eb8d8a17aa32bc989028d054645a83a502a2372217dc3fb003e05a417d8164842b0854410464d8c5618761d283a908b1183e36586bd11fd180636589848bd71b2c47e453787520e9c4d145338d8a051a1f2c62508b10dce080845e86630fdc1b3901a86370e9477f42fb89ba3f2a167c179102505d63ad860e80b30e944d0805902ea051c2ec8ef285870e9400b801b074e17ac1f242bf874a0e9c1f14059859e0fcc02c85ab0a82195c1f980590b56150416783a905f60c6c15f8fe705e20e4a15fc147131e0e5c1618217057d0c6e1d289aa85f70b3c17282dd06360c4482a82bf828e263c1fd8017003e0e5c7fe820502ca0404300817913010166167802100b20c744d44059859e269c02c82530b4e284c4d0814707e60eac1fb83a70b320cc42b585c506ce2c4438b82dd05f60c6c83d864d057e241c35b8902857f0e941d482310c3a14dc3e0878d0dee1fac15f80df06e614cc31584608c9b22bc35b88b28a6723a435b88ec86e7039c32688468663016412985a714260b3c0ba83f307560fdc1d3836b0cce3d9c38b839305ba0c6c83d90b1053a005c00f8107074a227444a8839113608c44ce42d9930e051a167c33102ea0b3c02c89a1028e0fec1f983ab074a0fdc1d388a705fe0b642d388cb0462187429b829d0b9e2b547308ad718ee1f0444b8e6921be1bdc13d84c51cce0afc4ee8cfe85b30fcc2d582cf028e0eac1d289870c460b642a44331828e0eac1fb82af0e7e261c4c485a7132618fc86f42d99186163c4c342cf82ea0a8402c420b87e60eac1d2897b0b5505d61d28e9680b3224c02c86210c7a0b3c1f983ab074a005c1d483f7003e3e44876900505ba0c8441b907b10fa0cc422c887f110a041c19a80e71ae10166167889300b226b44d0814707560e9c16c81751ece16642cb827b14761b241d283a91206242445e88af0d96146c17e83350c3a23ec29987c10dee41bc06f820b11d218ac25984608417037c07381f9108e218c044820b028905d60a3817513110b662d38892859f05d44408893028e0b3c4518988859f05d444988811476229c2d388cb0c3a01644d0814707560e9c7b38373119a3f048b3851b0b5a14cc3dd87c30aa60b3c16c889f119e228e1908f90913f131c1d283a90d8e232426c88c70f3623141e0c62b0781224e0ba89ad028e224c4da8986912705d40a38893110101660ba80591102051c0108b2d0502227c19886c9111d227e0a388938d8a2242198c63d07e60eac1fb866b20f6301a02cc9ad075600841fb8b2d0502016431e8591136a437c3358c0680b300841408175135a26840a383ab0752227c4678989198a3f2c7e38331098e224c51d862b0d8e229c46288c906060dd426c886f00b2231a44fc9ad02ea227c0a3898900420a040a38cc50662224c51d83fb074a1b24365829f115e23ec7478e5306ea265415c90911ac5227e0108281028e0fdc44b86bd1146331419885c30d92162c44f49b587e616442d5499587020e0c7094175804205d418c89a891270fcc1fb85c30b0e16aa0bac995112605d40a386b7214a223a4d5c025166526568038175135a051c1d2801700360e9c17282dd063a0c6c44783970d6e1b1c4498889132a08642cf808b07c505d60a388910d7e1acc361888f1126222418e89ab02e926be01089a9962226a41c949ad93420e9477e49ab843220624d4c3650501269e1708fae934713642384901921215ec48049a1874a051c2ea85d31d29267e31f866720a926760738d5e9337127442e499987560e944bd499791be1604441499587e60eac1fb907b0cce3f724c9c1471fa21cfc33389888153009c82387050151263e4c788fb0d7e23f24c8c4052019263e36186c7121d26264c486bd0d9224424c4c8d30d6e233a4c3c98711a21afc46749878d921b1448749858d9223ea2f8c3fb074a007c0b681690be126064c086bf0d8a218c10888ce9303219448782110d9223420f2c62f104903b659280ed03ca42a24bfcf7f0f0a3fba4bec5750aee223a4bdc6230a9125e6125856a92cf20b42da8832828f3ccc4bc814712ce3ae20a3c147074a0e9c6388e331c5e33dc83e803313da08824bcc1471c8e3ccc66181471db60e9c0c480a10e0a1e4475c839706fe208406285d112f202bc437897b20a20a4c794497b83ca230c042883c92f30dfc4108897053a220404388c292cf3b6c0a3837f072e030c41042bb85720aea445c8a7067622d2307c88b0b02240a2f2c1a920e1096640e8335103d051e0a38cc283f7002c119414784b2) (ReplayFast.packedGroup 6 0x7c335868502d236a21bac6bb0d6e23ea1b2c3a507520f021b0c62b133d0d560448253074a0ea4412862b097211621a5c089028e1f3c36d882e86631adc36388fe85af0eac1d384750ac9094e04483ab0042005c1d4801b003e0cc40a3834b0c7e199c1298e6f06a21b1c3048621105d094e044834b06ea20548c5882702220dac1989167098e199c31f82d704a60eac1d483510c1218a4310817515c220ba1a5c331028e022441986b7214a20ba198c2d70112008400b801b003e1b4436e86db106639bc4178581061a184404583610696206c40f82b10f5a20cc010801f002e006c737808b07f60fdc82291af07560e9c7b28967173d022e045856885af022401080170036007c40c833106ca0494419882d12ce0d5435786dd0db639bc41786110aea191c3f487c320020b5c41588230b262e845d187ac85af0494416808906ca20cc00d83f70b7615c440d82d706ce2b3c34d808b01690d5604481470d6e20bc32a859510450cc640c83f7066211d41aa85be86630cc418c86050111180e1738390854b131c26784cb10ee1d2447a408b898e132c3a488268113022c044423f8f8616d41524089811208fa0a5c3a5075218cc22c40898296022416785ff86220ebe1f982c3a2b216aa0a5c089011620bc2ff8831103a0b0c2b682050d5e180c0a5827b075d180e2ff808902962074418833b04f6207a2ffc08b047f022440c823f10610b0e04482c28b2325f444685811211136626c89708117163404487450c46005c00d808f0116163c7d4458d87e616aa2c3c819103a08c44154569899e205223ac01700360fdc00f83a7049e135c2df42cf90320a84410408987e616ac044831322b10226044827b10620fcc2d581e50dca0b3c04482050dc60e9c1d58f6708e914161d583a9055e446223ac82f105a15d423a415b89ba056a26cc627111511d610286af0d862082167c089048e0c6413886b5106208141f985ab0b260b3a1d7c23b0cc2207a167c367002e006c04683fb003e0e442f187d304f605a44af82ce871718f431f86e284d324042b785751205092e3318217969a453a108c4d113fd02261fb80890b8a04944188833103620b410286b3202e20243e387ed087220ac0f286e30dc220bc30685750c92453c187881d10220abc3188217048a3c420f2c59113310226044836b07ca1a9c0f286d3106209a441041e58c7e022417383ab07520dac1f286a10c121a94418838b10350226418820501121b5c36a82050d5e18fc1fb801b016e0fec1d28021002e007c40d8e6f105e18341258125042220b4263869f0b6e090c2ba86470fd21fac3f987c30f2e1ed421c85530aaa20ac2f381e51046164c6a18f070d560ebc33c41e5840a1abc1d583a916ea1414304849d03c9092e1d583f7074e170c125856906ab163441142118c1a081435783a50d5a049441685750c8e1fa43e18439105617fc2c98822824b0eac1d38978811320c41028021002e006c1fb801f1042206c14f8125011209a410886d30b8620b473785b71d5e13e4761426990360a7c1aa82050d5e0eac1fb83a7105e183418484750b86092c2b4856d0b1a161c32491ad04d111d6184860d040a1abc861881f066e1dd41c3882b0ee6148c3f6882d0aea1922044c351040a022441141259036208414f83511062081431f83ab07520494351869f0c120e2c2878e168717208414f820507f60fcc01080170036007c3758e6f0422189441684bb104a16dc24e8ebe824b206c410829f06aa08141fb81250dd608442e190c3103e0cdc7484125840a1abc369882f0c1a0c241c586030ee5022631f83a50036007c1d383e107c611d4834808909ba13640924475874a0e9c375859507c1048e1fd83a907ee0e9c2388475024613a23a4c3a9074e048c23c4717861e18d2372c6190c1a22ba361c82f103e0c243248353066e247a1f2c3e5040a2342299c2050a66244a134c56d040a1abc1d583a70b2e15ac2d685dc847f20bc37885810fd2400411f826900d21d1211fc2050d5e0eac1d382d7047e0904361881b105a20cc7b285ad22fd1b0e1d583a7047e090440d8f6710591afe436833b10d51aa626688f684d30c34134462786820cdc45245eb860a17ac3b985bd0c4e22f4134c2691fae1bc22dec3050b79189e18282d70482248c307c337117517ae3f687490de209a412089088b7b0d4c19b89228a6b0d4c19b838689bf00d47ba424586d60912251c4ef0c1d05560b8815483f3187c0fc42678b02099a242c36b0c090c5e18b85bc88c70c047f5439b80b60e6a21ac03307651046187892a859b0cf4166437b886a137a032c41b00c90d961b58b1e840b19d410241eb82e207aa191cd4722350bfe01686e485b310444fc406b800201aa10ac413090908461d583a7155508161088205072d084616c83e50422229c30c8147118625dc231858f0ada162444088cb119a0bfc11882410a3614d42e7837a842343b416c420587ca051c10282110d862322108c3e5040a1afc10283e50bd60c8c46283fb07e6215426184a3042a21544628017003e20f4081880a840b17ac1fd83f306ca0c8c10884c30422007c00b821702060fec102816509de05e435443658bd614cc1fd83a907ee0e9c38b82ef05ce0dac1b48365048a23fc460887909d2189c23c88b311ee0cec4fe4461874a0ea431284608e2f)) (q (ReplayFast.packedGroup 6 0x3d9446e41f98d76051c36d88df02b709d418c836711be02244988391107e0804187864f10e21fa4267900117c9045e04188e300ee236435d814707ee22642e285b9162a1eb207ec6d1133e051c31086c711bd020e04188e1040a1b5446f860d06d61abc0448017003624bc41f87170fd21d9407e8391063209a207ec08907f6008400b801b003e08041068871092605941668cc5116d038e4978088810701dc1fd83f70246138c46b808311ba238c46c84cb07ee16fc2da8f4681070fcc04182d70b0616aa041c8e10dc2081203bc0fd047e237c04188e30d6e051c0718309061e0c0c461883f11521b7432d807711c2235408d811711ae182c43840e391be238c35b814704ea022407188c304321b7418c88e10c1a19243f49001202e22641b3839081c7237c47186b7028e09d41bb86e303f21fa43fa87c30eca3f3c071815b116e238c1fb827b0b4e171444c88db024a16ec46e415b866a28ec45440e386b21adc1c3829f113209ec19588b6810703f411f88df04ea008400b801b003e09dc35786cf0dae2384461860d061219243f487eb0fea1d943aa8fcf057a020c17182df06260c7c454883f0682217c30380e310e2124c26e815b03b222dc0a7866106a6400a15ec0890042005c00d801f041e080c249887106860e2213ac3ab074e15b42ba8fe911b9020e07e823f11be09dc36b88c301120eac1fb83a70586020c15e8fe904ea237412385750b86226414f85b71d890af607e80890586020c11f88df04ee1b5c46183090d9e238430686af07560ea42b686490fea3f3c15e854104de3f1c12388b711320a7c29a42bd91be1834184856d0c921fc43ec82bc858708fc46f80fd04ee1b5c46183090d9e238430686af05862354167856d0c921fc43ec82bd047e237c07e82770d9e238430686d711860c24357856d0c921fac3cb83ab075218bc7e388b70cc20bbe19b867a859f238430683ab074a0e9c7f488dd0aea19243f487c3059e12d446d42cf874e0eac7f488dd08722c7444c42c3907e230c47086af11be0fcc89487eb0eaa45f416188a8857b0eac1d3856d0b2e3d9c09288990b5a0a7c2ee42778112051c36488c304320c646fc423f81fa0c8411f88e10db23e4211fc0fd07e619d411ec1e50b5503f644180fd11be08f447082050d5e1b7c36988c311c60a841ac823f05ae092e46e85b50aee260c8bf423f910608f447080fd11be081436f88c30da6238c32f83590ca208fc39f88a8847f0c1410286af074a0ea430c8341124611243b9849b0eae116415e844311a908f607e88df0112008436c81470496238c35e88c304320c7411e8395050103f644180890c8a160407e859f11b609dc470823f028e1b2435b88c311c608641b58fa7151a22a211fc6af0d9e454c47182d70fd208fc46e427787e6432207ec0fd028e081435b88e111c618a41a8899e81fb220c07e88c30dba1b5c47088e30de21fa4800901711320d9c0448219002e006c49782698122031207ec8830b020d4407e88e10d9e238c10bc7ad07ee19048d7859d174616d446e41f98c9218441b288d481fb0ddc18686450756008400b83a90036007c33a86f107161b8c3f587f50eaa3f3c2de88b70cde3f1c282862f115223541a089f503f20d5c249833310e1022e1d283a90c5e12fa044c0fd028e022c0448821042e1b24417824b8c42267c16e86cc842f03f40a3808b10421af441940fd811203f415782118f5a0b9485340fd81fa0224367883304ee092c2a5821101fa022436786af06b209a41a58663103a259c2ba821684d309dc12586af04d2207416788090fda15d48a742cf84220d6413b824b0a9603f404486cf0d5e259c40f85750d2e453c2f387e90f86154c13d86f684d308441ac82770496152c07e80890db21abc40e830907560e9419a8a390ada2824134427781fa022436c882e849703f404486d9049620ba12cc2af0c5a1822125c369105a190413b824b042203f404486cf0d5e0eac1d48833103a20641ac914f13ea1fc412c874b056219ac13d8609103618a42c38266849709dc12580fd01121b3c1fb81250b8a084413d82591d21092e10880fd01121b3c357808b059e04941a58833103a16b41a9824a84ef03f404486cf0422190431683ab07520abc304866b05de197435783a704ee1fa4800883304a21a5c551881a84ef0224320862d07560ea415786090d0a084418486af074a1924308827710490da607e80890d9e15b416b882c86ab199c31090c08697207c13d829f10350c5e1a887ac85df0d641a988c084a7180446486c7119d03f612980fd10510b1625186c484a70d4404581471a8e1eb404442118116208207ec08b0d962082045c2530112008400b801b003e20941e081df069603f41628311090a204406f883304220c5c1c9882f0dba39bc04584690246209a108c08906960c442428833058a094c41280fd07820d5440983fb07520fdc1d382ef06d21d1c276821d102a11e42598211104d0d2e0448253104a18ac00b80210036007c30e84b31cde0d2c23a82df135d0d2e010801f002e006c0448253104a18ac1e0861d096639bc24d881d03be1abc3688833011611dc1a544758112094c412862b028e0e4c16e831d133e20bc35c88328783022412988250c560d5440983ab07520e5c1e082f10c120b7430142f185ca0bc41c843c187f6) (ReplayFast.packedGroup 6 0x4bc1b5863f01fe0fec4c782bf01c60b0c0fc8165055e0c4407288eb11d2239442088590c1a191c0f487eb0fe61e5c3da850b0a0e22e4263866f218641b41c880d90d150396097819f041603fc1fd83f30976263c0a380e306d6049416181f902ca36642b6844501ca219443182c112d103964c780e5108e25a442481470c2e0b020b2c2c3025e0dac071812501fe0fec1f984bb058a059471f8d99031a08d6163885882cb0dac09283fb07e612ec044801f0402059466282351b320b1e074883501ce2142162c0ff07f60fcc25d8ed2858703fc044820d07e60fec25d812f06d6038c0bcc1a7024b022400b801f024a05e2071c12f06d6038a15fc0ff07e6067c09783ab00420ea42d585411f8e0a0211ac8eb10b20cf445c420b9bae04ba0fcc1f911d6219424f88fc83f328dc4cd8858833f25dc03b41858dae0e5a097c3a5074e01dc09783e082f3005c00f8f11020d04be097808901fe01dc166821907f60fcc00b801f0b5615042c282451e22041c0cf84c302f2022409782190309067e07f83fb07520d44178819f228a3f9a0bcc01f002e041c1fb85bf106a2164433885110c2039c2da8d9e825f01dc07f8533025e1b820a9c2e320cd04be07f83f3041604b62c785aa824b083408140ff824a04b409780ff058a051a07fc12f025a03fa097c12f011208341a88153072d04be097812d024a05e40fc8147072e0b120fcc63d062d05e6097812d024a085c11a814706a2054e17887ac825f04b403b83a5002e0ea400f8153097a18ac16681790c7a117c080812f0d0a43b20bcc153025a12f4167862b087604940bc8235028e1a1482a91bf14a505e61d283a9056a117a0a9c07701120e941d382c3025a04940a9807701120fec1d283f7003e0e9c1f189630c9a048c05e84e30b36239442e8843057e03940b28d8d1b0e0f4c66e4153825a049404483fb07ee054c341868902f2085c10084e906a21eb43218641235e07e44ff8b9f10ce16d44304179874a005c17d802507d618745448b6902f2110c42c415381120fec00f815302d20594335820105f6085a15fc96302f104b615f812d055e0b1c17287ac858f429c09642bf825a01dc7c38365059a04940448017003e051c15f82c70206083c1cb8988857f051c0968f87024a0c444c44253896e1852096c12d096e007c03b82cd002e193408381758c2a0222096c077059a0e9400b801f074e0b9c17a810102ea19ac22d885910a2215441a861f04a60bf423180e70eb21bd415f8069025a15fc42584db10b505d617a8175002e007c080830d028e1a140bc430d861a0e9403b801f002e040422d80e905ce04946b383a508b603a41fb89890b9a25dc2c485bf1add0c361d28077003e005c080845b01d20bd40ba82e7024a0c3418c814701d20fdc4c485cf12ee36542c485be86331a143588d8e861b0bd42ec8683028d0bd61a882e7024a0bec32b83f705ea46bc3d642f5861a0bd43d6430d87560e9c2b582fb0b4e01dc101c089074a0e9c1f083e3010e16620bac2e701120fec00f815302d20594335820305f609ec09280770112005c00f80c5010a021c2d381011312051c0ba868d030905d60ba885110c62134406884f229e3f5c13342fb8c7a188482a42e78112086436e8396831b03a46ba818d1b31094e19f833510a5049603b8089074a0e9c092808707c504960928252859f0afc03b42cd81120e941d382c284a701dc04483a5074e094c161c08507c5094e2d382c3003e18fc333812f002e041c1f983ab07ee094c01287ad20f6051c166880d01d217647488d6b032a30ca129c63f05860eac1fb825306a2437a129c63f0cce04bc00f8017020e02241fd82cd101a03a45448d8f20aa1eb43588621028e059417d825304020e5a166c63f01120fec00f8615034a069c0fa820d06aa05ac12982b10f5a051a161c01f0c7e199c0978017020e19d404483f307560fdc15e87ad20f6051c1618e751caa3b446b0844303260e0442c8ffb11890b0e16185d91ab50b0e16185d91cb10b0e22190cb09fa1dfa15ec02515bd09de1fd83f70d3e138a134c889110e1334434425991a20a84448424585ce091211ec2870066445211ac3750662244210bc2530dd2051a0fcc15b11fe1aa443c415b82b621d4265887282b7133c26888ee825f0eac1d48258824b0d441b041178b5a176a07ec3a507522c0a041c60d061208d4324407780ee236404188c30d96051c07e86e701ff351c18b40fd810601dc46c88c30d96051c6a383f30756008400b83a90036007c07e88e10dd60d4408b85ab03ca188c4418fc70c120c1445b865d066e14d43b887970cf6249c33f861911aa126c25088a908c203fc249411781fa020c03b88d911861b2c0a386eb07e60a8411e888281fb0d4404188c300ee236436581471a8e1eb2041c07711b2020c08b835101f9045e471808300ee23640448021002e006c00f86bb028e1b6c46f8117055e0b7417388a9125e0e44181883f03be080410688710926043409741178106238c03b88d90d76051c36d88df07ee045c0ad88990b8a16e414e888304ea049451d88dd1152090c8a787e90f8640042a985e704a1056e041807711b21aec0a386db11be08fc0ad808300ee236435d81470db6085a08bc08311c601dc46c86bb028e1b6c08b823f03f2085e4cb8216847f0eac1d385ad0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1641d583a500420ea41d386eb0dc208340a98fc70d3e02fc7f98281015e3bec7328e9717d2097413440fd87e616ac2a08089012201dc02c83fb07560e9400b83a9003e0e9c04289ab020e022c07e86eb0dc206740cd81530c7e3f1c0618ff320aa131413b8eff1dda328477d8e251cca3754018800c82f305940a3807700b20e941d381791506360c5428d790f5a30dc85d818509de26446bd418587e616ac2a0808900ee01641fd83a507521bac1068329034d05e60b2814700ee016404483fb07e60e941d481790b5605d4375820d034e2b7425d4175811602241078091059a01dc02c86af02ea22c4457883b11561b9420887eb0f321e5c0c281a682eb0224107807700b21abc0ba88e911d6184c8a787eb0f2e069c03b80590d5e126c3a786810cf20d0432e865f118a3ec4476417581220b3403b80590d5e187c0738849108e453c3f587990f2e05d40c2c49b0cf217a42234179828e0224129814700ee0164344868d01120fec1d583a9003e069c0d2820d03ea085c7e3816a828f021c0a341658ada024404480cf12f9021e0488017003e021a0a3c54b00ee0e940998d7b028e0e9c03b83a51af210141f9805915062a143d683fb098635fc0fc84ef2176403461b414781220e941d4845f0c5e080a099c3a5075204cc074814908bd03a6074823482670b340484125874a0e9c1f0809082470fec1f984bb02f1041603b83a507ee46bc5a240ff80ee0e9459a40f780ee01641d28b1916361eb2072c1b31cca062c01891228123024409980f701ca0d4482a88d911aa01dc1fd83f3074a048a072c09111aa049446f861101fe03dc099807700b21abc04483ab074a0ea41fb83a7166e3b8c32390550fd21fac32e90010f2e03944708147116e3f1c4718251113208fc77f917f020a0d8c68d80af10e1051e470865d00ee016435783fb064a19cc36b82ef118503960998077074a2cdc072412581ee04cc04888d500ee0fec1f983a5024a23641a890550247048c33388e10976127477c412391b201dc02c83a511c6048c46b827709963bea092c07700b21abc36f86d30db2230c47188e106b204947dd88830542092c2c182d6824b01dc02c86d90b1903de2fc85f301ee0bec311858c81ef03fc0998077074a3bf407b85410b1903fe46f8275132d03de2fc807701cb1eb402c40ab836602aa048c0ff07520e940a4845f028e039424d807700b21abc1fd83f3002e006c099812506a241547dd865d0d0a024444188e10f7e03dc45484c110ae186431b86d3068a230c47183590891051e0a381498c5e03fa0a3c0e500ee016486780e507560ea40a38fc7116e01dc02c813306a2415434288e1074a117c06f86af07f60fcc09286d503ca1b4c4618883125a0a8445486190f79051e0a382d701fe160c092414781ca238c03b8059074a0fdc46e85bf0b6a2fb486785b500ee0e9409281e5110639a412e8e9e824b04cc0728351024a4152099c077074a0fdc320863f235e237447185b51689049646f849b00ee0164357865d0d0a2384306867910021fb4378888304ea19248a7830f1152196c41f40ff81ca01dc867805881cb0fcc32680fd0b55036648585b71141020e2788a72810310148288789079101de07f858d0756020c31783a901ca3f1c1d2845f01be067c2b680ff01020f9435783a700ee0b341f185930b1e161403486eb011614dc0928133025e223c44380d9106d04ce07f808107ca1abc071c0e3119d04be15085ea824b020407f88d1112223d448582591092219412081e70e4903960cf80ff01020f94371858f00ed020e07f808107ca0e2c0cf83ab075201dc2c9858f0b0a1bac37182cd0a6e27c407286310a0a3f1c32e869f024a020c467888f108e23cc45e8909060a043c15485bd06a609043b74083833e03fc03b85930ada02041f286af025e220443f8337010504be306863101fe01dc166819f0ada02041f286af0112005c00f912d0fd61e5c33c849b0592040c1078512824b27c407f808107ca1abc46888eb1092224448788f5121622fc18486110e2e043c12082a90291039607f807701020f940cf858f0dc60eac1d480e50a823f1a072c0e5003e03fc03b808107ca067c2c786eb059a005c08384ef0dc60e2c29583a9074e3b440128fe70d3e1a743bb84270f221dec1d9803700723572072c08101fe1362071c60d118e258441e40d98c1a2582043c2cd020102061f980ff01b2039407f80d901c604940408205010e1b841b5863f087602241fd83f307560e941d48fc708b2117c54084c102da08341a891d920aa1a7c64b8c67197a31440d690730d7d021e07180d901fe02241fd83f3074a0ea4312831d048a1164260820d0721020607180d901fe0fec1fb88fd010e243c312831d00ee020416990fb0daa1964092890b1122048c48984e30b7e163c45882a50b6a24141188e88810f03fc06c80e311fa191403b898f028e1b8409288b10606184c322808907560e941d483a707c20b341f1856d109201a4043914f11221fc43f9874b0dea04cc43b812f11ea258406f845f0c5e16644828f670462099c450412f87520e9c2708470824b0fec1f98f230982052a071c0ff01b201dc16680e3024a03fc2ff412581fe0fcc1d280170752007c080845f01cb18bc2d540e387e6022c2d540d9811204bc06c821903090366105819f0ada) (q (ReplayFast.packedGroup 6 0x58414085270b8504b620290f302ad043e20285cd0d823ae206cc01708062b1c06c853b0bea155c1168528820f1e0c3868220820b005c0f940e981d2389400b8403080a319c110900f237e00cc383877d0d8210d42958a490b561a1c34781050ae6041c6778eb921c613dc70d4107a37e1014807803304421c1c3be843514921b0438187851efe01e42e881070bb2393c67d810f0aae2012082ce010bb23842074c0e9080a04b40a88c631c26389c6798031013e403408284f10e063f5420f8e2882a30544633412d81d2101409680e90072319c70b8405201a17442ec815309e239147238a9b1c81054e7258e4d1536250a0a8c031013e1c1c3be8405201a46fc21a8a4919ed04b66318e131c4e00c4806810509e213f409687b681d310147008c5d1c0a380c7058033032a0bdc676900d01d2176427887b71c221a8c706414b926a0a143d0869882930894119414783ee1e3a0a1c2d91d7104ce2eb8e42810706e4041412f85360d1a081c103178d04b671786a31c5101c6015804b073e1e3c057878f024a1e1431c91ce805300ac3c8878f0f261dec37f83b3076201c41178028824b0264015804b080a0e7c3c8878f0f263dfc3c286ff1ee212048e7919500e2090c1af811104c20b6c3b187350f9a154c28f83ef2346120c0df40fb80963dfc3c280fb1582473a091c02d00d21e443c7877b0f0a0ecc83f91ce8207385c09181030bae176409285431c8504968678e46824738247188a290dfa1dec7f6802b0206318c1d9852b0bb2433c638410f802e0ecc1d8852b205a433c7288cfb084629542df41078bb217440828c6f0d823942082c5d11c59040e07e8e311c2e382471f840514521bec37f87850f2617648e791b9084e152c81887e11c8d03fe2eb8e8081fb391407bc5d11c2d03a670785d11c01038e06891b881b3005c21184031006437a067c68321a102fe0cb918e816702f405940af85560ab437640918e362a62045c1b9082a05fc89140898c5e41aa043cde11b1a34a479690f71961021600b836f03e63f2a03bc017164d0166183875d0fb9008600f81711b81007e80a8dae80372874760826504c6396a00bc01b00ee016400b863d074a2cdc3d6401b824a005c04883f30259005e04883f3074a0e9c00d80170b5616141f040178042242400b88cd0612006c485860d00ee016435783f30b560e2c37186350fd61e5c00f85050cba19bc307867a803f005c03b80590036024437183f30b560e941d380af07c1006e00b802101ee006c466801f055e0ac445683351175007e010801b003e23e403b80590d120fec1d283f70f5a267c3219045121a23c42658b3e803f008400d8909002e2334184880f00ee01643468091074a0e9c27782cd06ca1b3c42289ab11ce24343d686431662041407f8b3b11e2103c2d885c9021e1e6c8d89198803701dc00f8058802f01dc02c80170036007e3208316803701dc02c80170da2008448686dd062e01dc04483fb074a0fdc321904505e22cfc100815a802f024404483f3011616ac2ff80af017e005c0678590802f022c1f9807700b216ac2ff80af06d61b5c31f809101120fec1d583a5002e006c00f83a70aca135c34e82f305d20b8482a8149097603640fc80871afe03a404282130285036606c8088817f022c1f9807700b216ac2ff80af06d61b5c31f808907f60eac1d283a7168202fc2b2869d20aa052425d8f0303f2036610685e3024502fe03b8059011617fc1b586d7004202241d583a9121622b405f8345067624bc43088bb041a3f1c0a48122817f01dc04585ff07e616ac05783a51d9102be010809100ee016435783ab075215b42a085851f8e242448588ad1176198419d823a81170244166807700b20fcc04580df024a15b42d586e10bfe05d4099408b8bfe01dc02c83f3074a005c1d4801f015e16ac370814901160dca057c017003e041c1d280771af9008605f807700b200841d783110dd60fcc2d580fd0a0a1b8c34e83a70d3e1ddc27783a5015e3b4472f87fd192502be057802107e602fc2d580fd0a0a01dc02c83af06221b8c34f83ab0c620ea47e380890dd60b2406c820f01c62a0428940e3811202fc03b805900420ebc18886eb07560fcc2d5863107521b8c7e380af01b2083c07e85050d3e024416480df062a0b7c17183a50a92164c0b281d9017e01dc02c86eb0dc614dc04486af018a01a40a3810301c62342081c0bf00ee0e940978337109209640f18e1281b32154429833710c902be01083f3017e16ac07e850500ee01641d783110dc61a741d5863107523f1c048831505be0b8416483a50a92164c0b283fb002e007c1d3816d02d2040c0a583e312be01a418d80d9053202bc59785f10ba2320a057c08900ee0e9406c80af028e05440f08e130ba2388a097c0bf0a9622fc097887e81b316dc05f854b10f603640978896828f02fc2a5887710de04bc43440fd85ca0eba05fc021055e01dc1088058804305e401080bf028e01dc02c808906a21eb407e8d46817f024400b801f06ca02fa07ec20d05e10086044814702f202441f983ab074a005c00f85ab004203f404284b5020d03f61d283a707ce0242010c091002e007c07e8021017f0b34083402187e616ac2a0807700b202241d4808b0dd61b84010820d0c7e3f9c12282dd072100861f985ab0122164c2a0808900ee) (ReplayFast.packedGroup 6 0x176478080f315363bea079c0150152101406d8d2100aa1c0c3c584f103c1036e00a80a91cca031e06380db01f626941ff80f317060764246848b2282050425785aa81e7269401e83df03de03ca07dcfed01363002079c3ff08460ef41df84510a7a25ba06dc0c71fda00c41e180db134a348438287910e121e9c88b8f3f170646e47a2910f04ca03e206dcc0117fa287c2ec8c05080201fc33a868917c204f40ca835b17fd031e740809b222e10145e78e7d004e411c80687030bb213c43c28e851cfe02be0798a7a8153019c68d801500ce340c7f68217176d00560338ca11912005465f409b804a08d200ac0151845025634485aa802b00542ec8cc2802b108c01284010a8616ac87791af052e14e434482930a321824218849701e241b400a828080f7101451490af232901c6381878b0b8d01be80491b880cf01bc03380711dfa3a0475a83ff00f605a47a2407b9a421c0c7bf8481035210140288f8f05061c1c38d870b0ed61d0c7f683ff078640bc4ad8c0101d237c401e848f0332281c49980951dae367419280c7031e0ae4097825880e332fc033c06f00ce01ec88b8e970786026c03880e91df63994018840302c244946ea4071880a02a47328d2100e21c0a054cefb013701441e18e651a4200c43818f7f090240bc4ad81a901d237542478199003a4244763895f064a35f40c782b915fa3c0203dc09b00cd01c620f80511efe1e147c78481050606a42e183cb2105019e037806700e202a40188bd900f6411a054cbc915a22b34054407b8e063dfc24081a90f0a10141e18d53232a40340748465099a420c759407180ce01bc0388e651fda2fa2038c02507fe01c47f68d210e063dfc03f86870d1e14640f38bff090206a402883c3205e256c51080e91782182406d809480e317645618e8480cf322465083c3010201bc63d80670a86433c0384067814a0304028840504ba28a4015807b0df606a47bf87851f1e465414184652106150c03f80fb219e1a1c8b381fd14fe019a037c0af1e7e02bc03791171df102be0578eb5015e01bc88b8e9681cb065433b40af815e0394092840500a23a0469087031efe3e3c14185d91e8a0acc7a6412581ca02bc0378051080a445c7328d210bb21c0c7bf8f8f05063bec1598f0081cb02bc20284f101ca1ff474040e5815e01bc02884050786445c09280e501d10496278847d00a210147328d2100621c2c381808b0e861dac7bf8dd51f1e0a0c14f829d1d8e06544f7843b23c235f415c834720ba08ca088c225050102be105806e8137445c650406f80de2f640378bfd013601bc05791b90bb20444018813317fd04461298bd0815f1e443828d211b022f2a04dc06f175901c62ec8bb280df014404c85ad080a0e7c0388027013605b48128ff714ce448c38187070c7209047bf8785015e1bfc7c7919500de0d7c14e81110511026e0388027014a030420283c3040501c62d68405078602040ef807118e6322c5208a45024a109c8dc84fd02863232038ccbb0b5a0f0c04081df18f6014404c8405073e2794015825d00e21bf437d807b23723dfc3c281391f1e29ec8ca81b701360a1428f82430aa617a456587ca8407411c6a9900d0e0a080c07442758bb234ea108c21122e109a62eb8d0e84cf175c75b41399efe1e1409c426589fe03a201ac03503260ae40fd825985724272129c2d917a5090e7bf87851ee20d74142851f0aa61f1c38f41bf8bae35a209cc4811ee20d7409c835f048604440df85ed0e6909462e88d0e8497175c7584211805a19c410842458bae2f2211fc4f11a6904f620f81e5027a1a442ab90aa8463443413687b8840713bc84240bb884202ea053c28302b9020607480a70406020403c8c7b047e32fc2028c23020a328465e823122da06cc0158c81025630ea11fc235197d020665f808109f208ee0828cbc810301e463d85ad0102308c11ac423235e0362118c20b175908b6247815a835f1744660408180a228cc01c8a7320a202040d787910f1e1dec7bf878507620ecc7b881390a5a090c32587a10aa507d60fa8eb907063a4210bd1171a6d084e2e68eb882d7140c27c8e8a803b12047b881a9050600740b5413fa0d204fa0f3c41f02ca079a108caa1076628a450086fa827b107c0ba81e681f310040ec847b222e1ecc0b0813d01f240f2107c1a90251082e1058ca081a317647a640a781d20344053820ba22e32fa053c0a71941034665d8c7b191203445d642058ba23bfa053c0e9040632ec10286ef0f2a1cf43c8877b09fe16b46448c7b00720ecc1d880a7184601546448c970bca30c2102c0e90dde1e3c3c284ff075a0f8c06289730a26145c20f86a30b7e152c8e78bac840733040fcc5d11911048e2e88e8280971e4c37f83ad009600b4387812283eb0dfc6fb41f38ba23d020f4c73d1861079e20f91af1f3a055a068c6ef01a228a20a5c6752389029e377878f0f0a3dfc0288a33014e3dc41ae814b0271026e04d916483cb107c0b241e188fa171a074c0e91c6104ce20f809f1faa1c0a081c1a913e503a670b813301bb040c88b80e8802f005c06e41d9802e2b1a0cfc01721c5063600b9136830b005c5a74179802e40d20bac0170cd105a600b914c82cb005c82d4161802e3e620adc017203d055e00b83fc8047005c0114153887603c20a8c01700aa108c563829320e2))) (q (q (ReplayFast.packedGroup 6 0xd3a120c0151d5209040d3812d211a1c1c37f801503fa28a45f94259802a3bb2120c12d034e42343818f7b006a005488b82531a3209043fb8dd28483005401a9117015e388c02a908d0e061e2c4fb82411de1094e096842d034d090e696834d19e90906206847d09ea171a11fc3850a0207b210bc0151e550846796808b1bc1082e15391731b5d080e00a8f2c806b00d40dbc0151d5100d600a8f2b002a00d479741a7802a363201ac1b7014a00541e1803507d2069a01ac1b7025a005401a81fd1a421c0c2ea8f331efe3dc414182b3090206a402880151faa0fe40f9cf2d224e256c71a90911bc100d60f9803d025a100400a8ed1032a028438587070e861c6c0fe825f006a36320fec0151ce5069e06081a6836f00547978015036e34a20fac52b079906de09681f5002a06da0fac3c303ca07ce00a8f2f025a005477681efa20639ca0f2c40102a106de7c98bf2834f09cc092894c82ef440c680416981aa008a0a1c40114ca1ecc0f284911571050600a8d28827b14bc13187808273450c0ab412f82723b42092c125025e2fe209cc1f516163852099c94f0af6254a097c12517ae097c5e6412d802a32c2092ca1d1d5a098c72a40f5943a03d2091cbc102fe17da089c18b03063692087c5d71e95020e0ca8d1502fe020a085c1770851029e0ef8c3106fe06a405382a281f7111421f8113052903ce2eb8c8880f7175c6414015802a175c03d40d985a2309203dc07b1911031e1d1827f0e2502be0e2919a80f701ec00a809b8bae395a03dc0150f0e01ea041ced519b23ed4672407b802a01ec04185c90bae3adc0188405201a13c40998eb281070f0c2028015006201ec3cf80e90bae02bc041407b80f6092c00a407b80f6101400a85d700620f0c04d80c701d2041480684f91d65031e20080250bae15b42e98eb90d1a433428885470a7e26dc84084bb0896450434e86e10dce0e3c32c40af97b24424687409b802a020e2eb80818b923ada03dc0150bae440c74b40678a8e14fc22a405d819a46aa025c1a7125100560258c89002a41f40258eb5002a012c033805d00ea025c8df82210e061c1c38286ff0efa1e4421a8eb117b22c1c23f4067802a41f4025801500ce0f0c074807b1e1a3ac203dc405025a1a348448eb880cf012c00a80671a22443c760807b1d7a10b48dc8d6d0f221c143bd9193153a28946e2407b880a04b434687c51d71019e02e8d0f1d62443c2028eb300bf13c4807405d960a043c75b82351a1d012e025805d18f5012e02e8cbf002a01742e885d900be0f0c040804b175a10141088a28809710140258067176630ac6698a2908461bec3c28b9080cf101466080670df61bfc3c28793197646e45d680af1979019e7cb8bac809700941e180671852297c5d88cd30ff628a403d804b02da06740cc86fd08ca41446218c590e5a1d340658ccb099a1e7202fc5d90ba2005401c83c300ba020402f8ccf19a2442461382d919922b9c1d883b3087614ac8678cc70106432c62b91e11881017e2ec803900be026c66080c7197a0b6466140c795ce32ec1d890cb010610ec61d91e118a1026e2ec805f0072330404d90f50765026e20185d9004a00e43bc8ae70f4a3dfc52c8ccd1ee21fec866829d033a14ac76a82bb187d019e04d8c2280bf308c05e80552056330202ec01500ba017c0858bce80bf005402e8fed00be0f0c03380e91e1a2ff2033c015080a41f402e8d210bb2403c27787050f221c0c3c28fed00be174403391b918062edc6028bff039e1f84351854b2262139a054c7ef0f6d019e7f68bfc80bf005483e805f1d02174400a8405004a17643608e8d15e20364684405f80ba17442028015004a3fb483e85d90d82304c6088a3101b22eea02ec0150ba2019c02f8e81080a00941e1900f20fa1bcc2ec852b00ba03a427f8e7c80bb088438187851ef6101480780a900ba3a1202fc4050786348438187070e0a403c83e8f7b0f0a1df43c885d900be031c07484ff23523d4c69e8f5515363d42063d1bf087641f4202900f01e6442427784051a7a351486584f119be34fc8f0841f0d4633ac06385be81e7350c7a9910f09e23d5a02fc40520fa348480785d90de61c0c3c28f7b004a0f0c02f80e909fe250c0f98d3315363d0a02fc52b20fa101480780a900ba166c8878d3a80bb101480784ef01e6015405e8423052e017c05b91af00ba09b4329838f181d03ce202900f09de1014699823f083e1a8c0e485bf19d2031e2a583c9078a001c23291a70352139a054cd39221e3d042788f4680cf17442ec83c3002a41f420184050d82019c7a7809b1a75019e7ad81511a8900560338c8900ce005475b80671cae031c07980a900ce0f0c018812301f603a2091c405157a109c3c8870522e63ac207dc1df1d6203ec06f82d517b103ee0ef812317b20b5404b8405073e42343818eb30f0a25fc53d80fb1a1d048e20284f1149635a207dc5af084210ac38c40f380ce02a475a80db8a8617348678eb8818f02a403391171d6902a674b80678ba2019c00a8efe80cf174403380a9002a3d2c88b8fed180502a600a812280cf06bc00ac0150152019c74b8e571d6a026c75880c7222e2f62063c031080a027c806870309e213f43c28eb3015e3ae2033c0a900ce343a054c0150152031c06d809b1df9036e0548015018e036c7f68be91df2) (ReplayFast.packedGroup 6 0x6fc0ba805f0462318a0bac1bf100e05d40f7826d04e209fc68291031a7909fe01991730e0e340c69b877d216d09c60ba8c2284db05d402f8cf683df06fc0f78175004a092c68d41ef82ea346c0df805f04e105d60f78175037e201c1368cbb1e7e3b4c73e827783122e12136d00b04d905a601d816884db201c8ce87910ef6352c63d41ef837e07bc0128807049609b20f7c1ef037e017c1388ef883df06fc0f7805f1cca09c6012824e83df05d413881ee83cf3c140f38dfa84e3102c88541ef804a06fc02f824f194105d60df880700be07bc0ba8e0b1c92440c63441759c1205d470e42659f12418a0f7c1ef00be06fc71280250497106c01e83db079e24e20f7c05f004a06fc20d81ef1576382c62e8e0d1c0613c40ca824b1c0a01bc8c8424b88fa100438081e7087636bc2b184a683df017c0df880704ca00e40f7824b1c9107be01c880704e238840f78ed484e3201c0ba426580be06fc0128e25049f106c02d8401007a1c0480c83db21de151c7dc83cf0862450c22e82391ec211cc0d182e321f1092e8808c68844300e46358c6d03df11b485b417598ce05d472141e7880204e480c41bf84220074691801d00be39b40db803101d20074765809f0e121c1439d8791037e04148ce8f12837f062478a8ea1036613e483041a786fe2a2a0b1d0cf1e4d022600e8ea080bf017c0d38807196202240f78f2e8113022402f8eec81071764668405f834e106c02f8003100e01a400e8187010503460828f4481073ad42ec8e1e8007000c0ad405f84ca069c044805f01060344699880702c634dc5c28d0281a302240d3826500be346c041c80700d20074138808304421c1c3be8f3f0066175c85b8e588107102c012841b01063a0475a8ed71be22e0c69085d9032a1c0c70f8f7f03ee3d1428782b30d460a0c2df824f23a215840d4893b09ce079c237868920721fe2041c09b0a5e132202fc1a704ca09dc02f88071a6634dc06880df23c210ec54e877d0f2647648dc808281a310b466b817519b1017e403805f01a2061c79f40d1837e034475a405f900e072402f824b1e7d017e2058807037e017c7a241bf885a06fc8f0843b237d061e2eb818684ef069c0448271900e09b677e85d71d2d09960d38253900e3224101c5d7197d069e10881a7003a02246548ee3003a3a84101825284b3041478a42538bb23c6a101c511040509062fd8ed084071a3400181fc834f084400e8e6d003a02241018ca9034e3b8a096c2b9031e04b20d3c01d1e26007469182210e063dfc012856d00d200747508ecb0bb2065470f81a71bba07dc78a841f0a1e0acc35182830b7e47442ab81a91276079c2a08094834f07240d34203803a02241018e6b194e3c3c8818ee0840700740448203048239b400e91031e2d090677485d71d25080e65785d7190902260448203046314948434089a22e100410183db00b61c0480c8fb900ca151c217845d011204ec16e8271144505367de8a2304e20b8c23940898802406438083db00b63ee429f841b079e02242178065007a445c0a6813b144609c4171893908e5080e1018211803a3c2a101c01d222e3a840fdc5d71e2d07ce0bf8dbc836f007465441a79a421c143c891b91e2905de55690ce82eb06545c24163832a05fc67240918572250426f80910e0d050e078845702850546201848f03b104be22182b9025b07ec07740878442028c0188e62810b060462740678806054200ec01d025900d67cf85fa803b058c00a8d2902ea00d40db812f02c6084400e8085002a019c0cc848f12be021a08ec02f0239021e79785d51e65019e00a83c3010e067415a8eed16ca019a043c0151e5a00546f089191b1902160bb803304421bcc88a8703040614ac1418785091e066486780851265007600a91171dda00546948015006644544ac828304421c0c7bd81a7003a07cc043401d834e3dfc3c28199003a257c042c085183a17020d3c3f9237a069a0f9c2210e063dfc24081a900a200540f9421787f2177c2e24177802a05dc697420380a21c1c3be87031efe005410185731e6e256c6f342039b6e256c73b41fd880628120d3c40302ae170c5bf913c82c705d4884812f802a38d400a8e73042204bc00a8d2900a2080c5079126825f00541e18175006a04bc0b181e51dd9058e88b89ab046904be0fe8d210e0e1df42b980151e5e069c2638175006a3484383877d00660ecc29590cf0a2a46fc2b987030f0a3dfc00a85ad025e0e5c0b180c312da40b4694416382c608d2108c175020a00d20d3c1b71a421c1c3be85730e0600cc0ba8035002a16b41d991bf0a56433c0828e391e6e2db479d8235070a030c6968397140214544b64067807a04ec0ce80d708a6408c238806682eb005475481fd002a348438386ff17e609747c2414182ea422a01ac0151d5207f411881a7007600d488b8217006234843818f7f028212040d482410276276c553814100a2005410842419efe00d488b8141154e014400a82411c6a2bbc79642419c46449c77840d581aa065c87c423183fa00d40d3803b00aa05e421191af0462085c69087030e121e2c39d8055002a38d43db8129031606a411f8f330d463cb43f1840d03c105d60ba908e834f005479580151d5209040968015006a094c0d3908d0e063dfc7b881910e161dac0fe8ed10572096403f8675053e)) (q (ReplayFast.packedGroup 6 0x62c10581db09ea1c2c381870913de1d0c7bd873b087629846e98ef3212607ac12f800b22750366033803100ca02bc0ef8039003e017c0b780a30e061c247bd87a701b203e477689a50495036606c8a7081f301940ef805f0072007c2118b6d00e23bc206cc34d087629846e9914b1af5034e03281df0072007c02f8423160a01c474a40af8072007c0ba406780ca077c02f8039003e108c5268071193d019601c8807003e017c02a806502a2041403380af1c0e38546328e3b1c72097c06c8d55007603e4112802301a62a5409440d99b5e083c7ff4065803e017c03291091c0d019601c8807003e017c02a806500ce03648848e3b1c6e097c2978ebb1aaa03e4005822502d236bc07fc103025103e62978f7681b34424632406780be007c01c8423221228440388e2280cb442470a40398422007e00f8e570072201c07f4039803e007473640219d26445c753401f80be019401c8067003e036401888070042348438387050efa1e4485b90d700623484383877d216e176454d8f4c804300c4010852f1d6900860ef8a8705a200840b881051b850366033801f00be00e40ef8807004a108c03880d91a421c143c885d723523c142ec8a9b1e1101c6125807081b3009421180d904963a5a06cc1df004a01c474b401f803e019c018805f00723484383877d216e201c8848e42803f00e4012805f003e443c1258e24803f00e4012805f003e175c4038423221238ac038d0ef0a4a093a00fc01f0072017c8848e190462384a00fc0670072019402f801f0bae126c403802500e204dc77e4071849e051a00fc49b0062201c88380bd1b5e082c0a3801f049a120c38484010e021e9c81e406784a600e600e805f00723a842ec8a9b1e3500e602f80af01d206dc0338039004a00740388d210e0e1df485b80d91e2e08d478940d99a421c2439d87030f16015409481a902d501c602f80af01d206dc0338065004a00746de80d9077208d43838ea70efa15ca033c05f015e019400e8067020a3c4c00e80e902a600c40388d210e121e9c39d802509fe062c2eb80f9222e0a4c00e815d056606a411f8eea81f304147748b5501f103c61598f1a80e3041407480251d262c047518021007a1ecc27f820b01e21c3421d902680cf007402f8065015e03a40a98025026a3484381878b025206a40339117046a1edc6e88ee71dca1a4c241840708cd019e03881e500ce3b92038cd210e0a1e442eb8070826b04d47494153993a04d688b81e4815f442402f4071a3723c82032c05f13ee02bc01c806500be054409a8807031a01c40a98f51198e101c27c900e82a713fc0da8d210e061c2439d8153025206a46188ed482a71e2c27f805502a506d64038cbe80e3201c02a8c8f1d7a3b0427f9173080e01c20c6c039216e1e0c3be870d0f26175c5629173156504d6057806500be054402a801d01b204d469087030e121e2c39d8129035205ac78e8ecd09f2069a0b5c4ff18623b540a9c40703c104d6032805f02a202bc06c801d00aa32b4655840709f211f409485c703521ec40f48c9481b3007402a8ea31d4a06d40a98ea323423212057c05f13ee019402f8151029e009402a8423015e201c50b813501b232940f3816b1e0503660a885d71d363a640b58c82815f054402a8423003a02bc06c9117193a3b9c772816b9a42101c0a9c4f900e311f403840d9804a2d546578f1f1e423ba427f818b08fa100401e813902a627ba057c56d0bae0794749406580be0544057842301d204d44fb80af01d2201c0a380652206390a032c22118d1017e0b581bf00ca036402f8105127e063465841ef900e3cba01ac52f1b2200d4755418d9e5a34a45288de080cb036479580d9037e201c79780d91ce605ac06c8065031632c2032c05f0a5e2a1c06c8cb080bf036477681bf07b60194403805f031a030c132418d837e017c06190ac82eb106c776813580b6100486e813521dd00d601a84ea82d7017c06c8e34828f38ac2eb8e12826b40641ed83cf228503660df805f02ea04d40a380d9100e24fc0b5841b03de33ac1dc87050f2246a40c68d3e83df07bc670827719c907be0b88a8702ee14bc2e98d0882d700cc676910119f103660a38135037e05d4403841b00be063460c8c270a5e00e406c8c16828f06fc20d8175031a051c09a81bf02ea24fc201805f02d609c467f8d1f0062101c27c900c82d733cc6768daf19e21c0480c913f006205f421d852b012233520a3c13502ea06fc1188c1e826b05d4082814703de06fc0ba893f00be09b409a8807127e2abc2058b23213605dc8d48f590bb23b0209ac40b220609fc0d58171213605dc0b5813484ff102c6da8db9031206cc84d91a884db051c0f781bf02ea24fc403805f1b5e390c8818e0d1c0605f40b9c72f2321051e0ba8105037e05d4403805f04da051c664893f18ae2c8c0fb878f2351051e02f81bf100e05d449f81ef04da09fc63e8c4718ea46a40b9814684ff00e429785d705a23232136cc6d0bae317a0f7c175020a06fc0ba81ef04da09c413f8d211cc909fe381827f02e207dc77d427f927e3752138c1bf046205d2136c175020a06fc0ba81ef127e09b41188c4d02e6324a136c93f046231346518c93035613e40fb87371552320a0f7c175037e106c0c681ef037e05d449f805f1b5e38947208ecf227e121c3ef8d5683df) (ReplayFast.packedGroup 6 0x17e0078043804a1bcc295805e80732f742eb8c0c806b007401c8ca9001e009420d80a900ca101c007893f007200ac00f8035008603d403d809b146a29dc51e409b880e24fc01580250106026c2ec8c88813730ac53b8c5a8107433c2a3853f2102421a03dcc1f14ee3132021c00f0072285c012840303b212342458cbf00f64504021407b807200d403d8cbe806b00e4007801f01ea00d464787810a56433c0414065807208ec0074039801e009400e8065007208d404d80a7080e00ac057807f0d1a403427b8f1a815f345c0578e92814f101c0159047201a1c1c27b86ff0d82349c4f28eb881370074007806504b100e6032800f0806007406880a703b200e404d40a78072122c24680251dd22d547539141014d034609e8ea715da14ac053c5d902c5026e75380af1a49019600780250836026c05380a900c902666e281211a2101960328039127e034404c908681a329e458980af808a43aa04cc48b091a101c01590470132403438190cf09ee3dfc6a281211bfd019620d91af00c9029e007841b004a029c054c55b0b7e3f948d7840302ae1f240c240a7801e00e4068409b801e285c032809b0073098c01c83b5030d026e20181d9091612340128235142e017c04cc0250a56450401c825d1d39017e50b841b00bd019620d802b004a411c383877d076614ac02fcdb121bd010e86781868073439c874400f803e003c5e7800f1cfa003c63d800f003a39b4007803901321db47324039804e003c02f80390086019404cc09b1d01019620d855b0b7e1a8c72b85d91d09010e216807515d241dc6834039803e0f1c74087270bae396a00dc04515da15f4874400f803e006c5fe800f0bae006c75840358a5e1e02007c00f0036010c01a804521d63af43958283013100d600d8043006a00e41e38f3e806b006c6998043001e006c01a80750836007c03083c7080e00c455b8ebd172a34845bd90eb15da1c2c80691bf024e002402387530e8613e421d82331c920adc18080e713a2368c3908723002615743aa90c520de0a0c1bc82a2806b003c00d80650069027613190e880cb01148758eb0807334f43b68d1c806b006c79e8d330086007c393401b803e006c038801b001e010c00f8065083630042ad85bf17b217645ff86a31809006e00d800f006a098c134804521d100d601a84f1080e1ff40074035801e006c021841b00721cac2ad82830b7e00d404cc96b05d500e669b804521d63ad201acd350d4609d4687401b801e0194021801f00361c9c5ff401b806a010c007801f0e4e0a4c00f91811ede1cac06281a9038a006c0148dfa806b010c00f8035007101c62eb8bd880731c9c2eb8bdc806b010c007801f0526098c8c08f6f145a03140d481c51bde00a60bf84830139003e65d8043001e03cc1e38cbe801f010c0338c23006a029c01a8099194200a40388a451482003a01acc2304c600ac2058045156a00d42eb81870df600e464640a7814e01142058cbf19861cac27e828322f2109a053c41b197a32fc351855b0b7d02663b68cbe811306040fb4067803e2eb2021c043003a3c4a021c01f036e029c033809900ca10b4018808904ba34845bd90e90e1646fc093800900861d0c21d8233056e02a45908b788153007c00e8d89002643545bc4099814e06dc00e80d3015202bc27e8293013102be00f80670062108c00e80d901c6348438487a704ba00c4211900d21d217641f680091eee14ac0578ee715363baa057c07f015e19d40c88195094a10ec1e68d7281c73a4c7528401015e05840f940d9804a00747748b551e42100469087b302c21c246ef87a7219212a2054c0d3036e007c0538423003a036427f84fd01d2175c7528eb9039e072405440d98062175c2b68025003a2c047498ea5080243bc3d9816108f640a46de817b21921ea2069c065036d02be877807f08f61422053c01d011232a4789801d003e2fbc0328d231a421c0c7bf840b0bb23eac141809981e23c52038c0e313c9019e00e8bee80cb00c402fc4f1080e4032014c1b909e245a2007c39d0056011404c84f1237245a43c88793005206ec0de877b0dfe2a841d98ab5087a098412b822f001d00e67bf909f056500d60718fa2803f007c7398035020a007c79680a700ca02bc033805f006a00e4403801f1e5e34843818f7b0e161d0c0a88f8d00162d6c6f04067814e00d401c805f210e1494082815100ca201c00f8dd31de23a547318ef302e206b4018825f01461c2c38187431ef617543ce8ef7001642648674035803e39cc00f8f2b00ce029c032805f003e00e401a8ea9100e01c4797818b0e82175400580d315363cca069c0ff1bc901c6053806500be007c01c8ea903de13d469087090e761c2c3a98070806b029c0338039003e017c05780351ce601540b482251a421c2c3a18f8d03dd00d60538065015e019c01c801f00be39cc4038d210e161d0c01a8f351b1e14bc1204035900e034c01a89f71e6d00d676889f70069034e69087090f4e1cec385875309ea2a5c6c9807184be01c2057c01f1d51029e00f8cb080e3029c768406780ca077c01c801f00be108c03380af01a60af473a8db71cc6120c1258a6100e239dc21d8a471ac1034e033806501a602bc0ef8039100e007c02f842301b201c47778ef301f23bc42ea8a9b1ded01c64d9807081f3131c01d803103be)))) (q (q (ReplayFast.packedGroup 6 0x11f427880f115b6016c1ee8d690fb600ec09d80d5148636fa080c0d700ae000c040c0811d69035e02b800301ae17447a340ff9e7a10b46cd40d780ae000c06b820481f317442eb8f0681b3175c77e40d780ae000c05a80d70123174404840d78ba204ec01d8015171634e478c8f411d061e8c690826b0e063f246f987e520be071c0e182f8816b015c043c003010d02466cf89251e81021e2e8810e80af3aa479680f901ea036402b809113563bdc59a87fb0a221a340b681991ba635ec0658ed1005e2cd44d584031cc616ac15c8b7f097610ec077871d0e12021a048c0571e661444201868d1fea00cc02a80bd1bc236347688fff035202d48678e7307f214ac04884ba80af015405e803b02762b6483a819d01ae05e41ee859308e2433c5bb85450436015c08a906881b33cb477680f501f2015405e8f2b08fa03fc6f081011b1a11f47ff81a901b202d2080cb6116ca015405e813b15b22df483a40ff838a1f9452e8d8d01b30fc422181910066028c75d87090a561e9c85f40638a221a344db8055017a00ec09d8ad920ea0674111817907c2257c867821d071a0e3c20e837b0a46018a009c055017a00ec09d8ad920ea05e41f08a17083a46043ff8371048e072c17c90391ef2306c00980d915623d8c1eb40f99e663aa407a80f91a52144434689b701fe3cb4143851108061a347fa8e730202378207fc51108061a347fa80031e723bd45ba8de90ff605b40b940f9810634a47968eed050e03e407f41019a423e0488940ff9e560e646f040f99ce63cac69087070efa2a74216843b23c2363207ac0031e62172c79740b781461d4415140b39d2a3d7468c408f80aa023405b808f233e3e2c21180b305da07fc7bc40f38c820f52078c0151d4103b650b8b3081cf13e4712409188760242072c36d09aa3dba011c05b086610bc1cd802281c70fc438040d98472036408440b780aa02f48cf80b681bb11f40c584f513dd03667de810081a72b945f94091831e0242046c055017a0232068c2b91ce503062008a75069102e652b8a270a9d00e6200901900722982057c5cd1d6d02a627d87390771029e0198a688137285c5ac409580063a0a044c0031d6d02160018d388107000c798407b87e216aa03bc3c301b901ce013832c80cf00dc07640658c762b4a02fc29b0bc1010e1ec83ba80730edc3b3403585fe464200fc20d04321302007c00f1da10076277821e8037190c398400b80163b42007c00f1966064c61c400f832a063c6c7400b9efa0214659400583c60162001c00f1ce6003c00e8f0b001e32c40078ed10006156c395856d003e007400280c11d52002c12e8bf2801734843858753050616b414682a30702176c3eb87c700162544137831304f6257419a8964801715542a882270a363dda002c3c70007003c00180050036327c0078cb7149e293464380830baa32e2001c031000a24fc00d841b001e007c768800b024a09cc0608105210e12342458035007205f4051891d0e161c0c25884ad0e863aa402185d500be433c4db80030a56450411b8a6f02aa284202fcd3103ee3cea021cd2f03ee3cda01cc93f1bc100d66e98d191de205f439780ac8017001420180b9003e031420d8003020a100c1498072800b00140078cb0800b00e4033841b003e09cc007812500ca03040188ed1000a286450d8bf5176a2efc09182a7123a1c0c0d28089007e2fdc3d981430ac2010a002ced1006200146958de3006a02b2002ced1083643bc23d84010062065404f891d0e1206943d38005211610ec0a584aa800b00c404f87031ef61c2c3a1852b0b4e3ddc002895500160cec0ac8de0808710040a085aa8073019c20d801f04e6003c0928065018243bc200803914322fe450d80428073019c20d801f04e6003c0928065018243bc20080391e6a2da45b580438272253c09985ab0ade188402f89508073007c03282730182003c0928ed100ce106c0188195013e247438187090f4e01dc00f80c1083643bc0af89490062027c38386ff0e161d4c0078ed1080205848d7807b0086065c04a82a312960a0c01c8216812b0cd419b894721c2255201ccb2d20b200e2021c40102c2010a03dcab51a1901de8778195123a057c4a4840102c211ec40b85ad16e22dcc6978f37027219b4072894f0a3a19942d287d5022d019600780651e5501ce20d8f6f0b8a073403b406580ce007c139800f024a01cc0078ed1032a1004030841b003e02e41499071018a43144c5820100c901ce0078ea880e301848c090e50189019e00d800f1dd9019614f898c8073100401c405f8ac21262021c031013e1c243d387070dfe098c55a8fa300e634ac67a8243001204ac21d8f7703ea336a01cc139012a126200dc00f003e006c5d5813d196d006e007801f0036440c5fc40358e0e1bfc55a401b801e3cbc0838520801f007401a8e6d006a31ec20d800f004a02a401a801f1d02091401a800f00363a0420d91af0bae394c74080250106061a00dc00f006a010c74085d7003633f201ac01f003a00d45f78039006a019a01cc41b001e0094054800f006a007c02f8065020a00e2032c031127e027c381807117722f142fe8be680bf003c49f80350806007c50b81d9020a1234245803900be101c01280650bae2f548a090cf20463ae45de84f7021501960128beb17be450486785d91821) (q (ReplayFast.packedGroup 6 0x3b7c7408d81032a1c143c8802723723d5a013c0270802000c0168081145a2514141806f1bf9010e008802d01b20202008c02d01020094049807500c60f6414880110132150c515854f013a010c08c845121de1824343807a813b1744001856d01423d0203ad06500e9024e001820480ff2dfc86f4075883243bc52b854f00fe1244513400b877206ac005402d808e00b405740478ba2011a01ac0031e8100b605a808b006a00b4049407380063c6202cc5d1010900b601a80b5005a176402c800300c341947a340598006101c3608f4e805b00d401685d1000601d47a0842d171201cc69c402d816a00b400180b3208d00b603080350006016406287ff202206a42e88f410ba200b410587090e7637cc76e8e45005213fc15081ec80b302d401a8a2d0506000c7a0842d03be01d40168003208e1c0c04e8b891ef63ed46f98e8302fe120c12e8b7b21d6033405b80290092016205ac5d1006902ce38287911e8e46e47a0409d9e8210b46cf406fa04a1c0c7bd870b0e86097487580b70012001c119833502b101763c5847d16a244d2023cbd9006b000c75b8047006a0204109800300ba1b04644404780063adc01a801501024194642844d042500d601a8c891d62000c70b8ac922e900d60408035008e322202ec409080e3b0a023ce911d6206548c8806f1d6500d674884c7006a029400181df01023ac46448075085a06548c891d9150e2c1c75b8d690e06186c21e84091f6a3dec6df85c9124216842d1875f0df21eac390873300ba001c02391a7217a0c9c0e0405d89064644383877d0dfe1c0c7bd904103ba098402e40358102077c6878e91191201d4758842d032a2c1c01a408b80063302040ce970006022c04080db1d6d022e0458eb08133190c079408b97b203c474b808b0006020424d83d906da10042a78543085e02e42d5408b8006343c059808b0132150c2a78a570802126c759841921de124451385aa8133322400f8ec5013a3972045cc8908fa13c40458d1319c61f440bf87030e123dfc3d385c90132278c253408b804e01140458dc70b92371452b854f01c23522059c0030802251475984f108fa02cc2a7843b1d2232240ca89ee816702cc2788407004e4032059cc910b92323a057c003180502b6001808e813b011404e40a19e8e3d2c2a78a57087616a46cf408d80063bfa043c05503a6031c0b4408383a6015c13d871280fb10640ea895680af12540b3404f87b6016c81d8d590af2038a00dc48302fe3e948c940138572063c075400b9f022782000c0130002002c00180ae80273aa4005c0010bb200042e7808280030004005800302123ae2005c01b00020094001801301e2002c040401f8b923ad200dc0130002009400f80870017016c20c801b0a1e002a00fc09300030004754400b87ba255c0508c48800332c4009800102da002c2448ed112be02ca005c0010016004a000c01300023ccc768850d0912100c001910f0e9e1a344af8ff5033a013c00f8de11b1a00bc05680cb005e10ec38187071efe1c6c07782b900ae39ac7ae8d0080af000c73c404fa21e100c346874f087614347fa848912be06748328ed1000601f402b802f015a000c3818f7f011a280c4d840019da2004c887804f0002008c0418d8d023a1c0c7bf8d29222e02d2000c013009e3b4488780011a510286237846b0ab20302000c0031e62028438187071efe1c6c7cd8001000e3cac05e8d8d01a203ba060c55f2072033c19140bd9b1a110c776404f80263b44001910f0276013c88b8401017a106481d8a230a46406205ec0831a5202843818f7f016b3d742e58f0e809f3bb479580b50066028c38580031e621c0c7bd8f7f0ea6443c8ec8075088210f45b18d29050e105c7cd89e11242001c027804d0b42168c85e85ef182a0df4739825b054502d67da8de08017002c7da800e816705f40c78deb1f6a365a046cef501663b8203ecde91bb6339c11e8dd280af36546c28cdb047a35ea009c013007a445c0018057004a01f405a8eb90a221a344db80c108a6112c22890cf076e14fc8a090811236056c0468425003f007c01c40b5a22e000c0498039003e25d2049c0030ba2023e00a8f1880fb015c00991170006020400a911700fa008c0fd407da22e000c09d807d0bae00542e88f24803f149420091170a221a344af801f040e1f9c511408d817a0234104808e80af015c7544023880200f488b83db0e0240642a3802308b901f6200911707b61c0480c8a2300b6113c29f8f6307aa01f4048c2f30299015e009911701e9004e0098c890026015c031c003035d015e658801380ae035400980911d723a5c01281031d6600940318055017a2c2475889251ad204ec21b90748123015c00180d50026005401280630ba23c62031c055017a0f7450b80928027035400980b51d723a5c748800300c61444201868d1fea353c0bb401381aa015c0018081000625d400980f9012203fa06ac05701aa035c75c8e970006041420386c081af035402b80d7020e3bec02b8003004a035406b81071a362ce47808eff050e1fec0b68199151e3752083c003020e04262e88f4e820f0094081c5110d1a26dc8678b7f03f9035e02b80d501b2035c08141058d82102c6a041039a6a3d24080c40b0d81035e2038003021e1b042e48f4c81ab015c06b81011d663a5c0198eb11a1e) (ReplayFast.packedGroup 6 0xd3c33a87090e76025c1ce8703042a1d4c2d0806f04b60954024c4030b5607f429584ef01f60922020c48f00aa08b4825819b02d21d1c05881d1045604fa01bc35100ae02a40d680410d1a433c02d8b7f034e13bc0fe40299a421c243d3873b012e013c1ce8703042a1c2c3a18753006600f401a80170fc62a5c23e818b01ba44d40538047088210f42d087610bde2004394802903da07c403981ad03620084098805900aa05a41858301029100a61c2837f0cf50016026801500860004010806d009e104c002802300370e7404b835100ae436c69080250e161c0c383841d0ea61df4290802702b611ec5bf805b0e32433c039838100810016011804d008601b40008021002a005c86d8d2104ba00943858707083a1d0c38d800500b20714038805b006e011c13d80be800b005c027804d073a025c6908703226a168438487a70e0e1c6c10a870b0e86097423e803d006a05fc0028009008e092400d84ab00ce3ffc065853109e6133433d83a1236d00160268d210e161d4c00b804f073a025c381913500e600f401a80df04ba43ac5bd802900920012039c25d00df16cc151406d8086005402680010042008c0e7842106a2015c86d8d2104ba009438587071ede1d4c3be82830a420a8c01385cf06ee0a2c020850f00de05940ab84911fce01b42d5406f87ea24ec272869f08d611bc7f3832300db28ac868404b891e055a01cc0c30071003e007804a80bb01740514037832600da002c10d000900de01b812e80cf00bc09640458886019a018c54708ae0f32009c031002500ae015804504ba01b2031c5cb004d01862e780408013002449e405f8012034a007c009001d01760048a7c80b7002476840598012378202bc00916c9013e0048f2c809b0024776404780123632021c0091e6101060048f32807b00245af403580122d8a013c0091e5d00960048f0a80470024739402180122fca00fc0091a51005e0048f2a802b00247544011801238d2006ccb1001300440108001004e0094004801f0006011c03180150136005c019800d00460f74020836d0abe1194021803503164684381878b007a144c7a3840708fa0d6c07285d909a619d47a786930dc21b9c2c5836700b100f600180090042008c02180150079010e0088021004e005c02380250012018c00080550006044c8c887090f4e00d46cf8a97164a3d1c6f98fad017609ec02b4035804a002401a403d8136010a012c009003e008c00883dd004201042ac841d0006005404d802500fe056a00bc0170006002477f40278012022a011c009015900860048026801b0224004c5d103f20034011804d0022007c02783dd06da11940048409157a0084758839d012e468402e870280433acc008801f009e0f7402680550132010c0048011009a003455e81f90046000400b89d71d623acc00d80831b7d0036008800101ed00262e8804d009e07e4004803d083a0084019800d045a36fa027c5d101e100f62e8804d033e3aca004c5d1007a0134008801f000203a41ee836d08ca107403b80090cfa07e4204802502b6380423d848f16fe3a446d790cf04fa3ae4381869509ee2b8a01ec011009a00040cf8e40804300f40278017009a07e400a80ed003e009402d8031001a008420e85cd02b6123c5bf90cf1bb1016e00b85d11ca5013e026819f002e174474d403d807a0042021c01f002210744ab8025008501360048250803f000c00f8f4b003e000c1334027810a00260138047009a009c00480470006016c02f84f90366013c69087030e123dfc39d91d1053e2a2c76c405f802a0024039800300c23d0202dc0090111013e0048094809b402c004804e804f022c004c0090ba2011c011839d004e02ac75940238ba2008a004c0a5008e077c0fc80c3001217442e4840b004a005c0088eb5004e062c02d91a101e21c0c5848f7f1ef62a940268dbe80b707e402380270316002420585d10b92005c75a80a503be030c00a80250022394c57d8021006245cc3818f7f1ef62a946dd804d80fa275c505402780121744758401f8ba2007a004c5d103f200242e681011d7100262e885cd1d721a340fc805b08061724023840b002e00440348e531d362be457a8027006206cc74885ab013e1c540c4852b0e061c243a191231efe1cec004804d23a22a2c02f823680b7174400a805a80c7000c81f405ba0ca3a82023c003008e03f202cc01107ba016c012803b0fb644ac3d1404f802e0232021c46f0085009e0ef8017004d00f600080171c49008e74b80178006005c0478015075a008400bc011222e008c1ff83db227e14943809019089614fc0008063002e288c2918d590122013a00bc3db007a016400b917b02360b842b3804e802f356400b87ae80c70ffc49b405998f2457c1cd402380b2008c00a85c90022445c78b4021802217442e4802080b3023c011c02300220f6c01e9117153e004401c80470185008e023801107b6016c20c83d108d601e404c840100460594388401785c2005a023c0010021010e197802d83ae0a3c7b740118022011c05640118022011c057402781ce3bea008c011004e00b40408063008a175c8758e80804f00440128043004e00b41018080804f009c01680590101009e0168081142e10748778027091a122c8a080030bb2433c4ba4027883a43bc23d8003005a02042e885d71ea6))) (q (q (ReplayFast.packedGroup 4 0x74008800506a2015c0218021018a09740078029028a017c48b802d04e500a60189023204245b429f83e921021074877400f803a031400885130fc600a4007401d8046001400a8043003a018c016c543219e018200ec0010042005400b8d210e161c1c3a1871b0052011c0c8805b057201ac87540139a421c0c7bd90a903520b2c19280cb029e1c243d387070e361c2c3a9828105060a8c02d81a506ee004c19b8127003a12a2014c0150042348438386ff04ba0014021801b807e018c1488f850049001602180050036008c00a804d1a421c0c38387091ef61c6c3d38029006600b40314033833e005c008804d008e01140418058805b34840cf87030f0a021c02c8011002e062c263804d06a2015c01e81a3005a009420789210b42168c8ec85af07920f140298064805b00ec210802d12ae047c197402980220054690870b0ea6008486d825d004a28b414182a306fe016a00dc015000a004402680230086013c01480630826006c01084031a421c2c384873b0ed61d0c3a9870700660d4402b803d006a00dc02c848f00b60dfc0c480410096011c20e82b9004a1da41a780c9064a19d402a806704b6095469087070192100c384873b012e0e7438182150e1a16ac024852b0451019e15182330506044202acd210e161dac1bf81890572) (ReplayFast.packedGroup 3 0xc021801f004a003c00a401f8006010c832804f15d6005200dc0030026029400d8021003e00e4012401f803600840099117004e000c0218051003e1c0c3c2854c803f00bc06f805c803701a4001801301be0044021805f002a00ac0114013802a005c20b801300330a1c19c40178006010a009c0010041003e8998f5c800b007c0068023000a003c21080150086067c87784950026007400a8011002e01640bf8021018a006c0d0814500be2452009c42121de125402c819f002e0054000802104ba006c0238013003209e4594401b84ba05fc86c87070dfe006a007c015000a010c007801da22e018a007c0150046)) (q (ReplayFast.packedGroup 2 0x44143800b00b2008c69085cb047a1c0c01380251efe01f48b0804e801f005c00a801d009900260108017082e006400a400780260044007801b203a037c00487070e361c0c7bf80030086105c0c1802f003e3e3c00380ef00b60ae4011401f8006010c1438014801f004c008801b009a40743818f7f0306) (ReplayFast.packedGroup 0 0x8003000900060068009000e003c001804700860d4402b8001002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24948 : (runProg 6 (evenMask 217) (s24948,get4 s24948 0) p24948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h82 h85 h86 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u118 (R u86 (R u85 Z1125 85) 86) 118)
  have u94 := (R u118 (R u86 (R u85 Z1130 85) 86) 118)
  have u70 := (R u118 (R u86 (R u85 Z1131 85) 86) 118)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z5966,Z811,Z811⟩,⟨(R u118 (R u101 Z1937 101) 118),(R (R Z6865 u44 44) u108 108),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2940 121),(R (R Z7399 u82 82) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z180,Z4272,Z180,Z180⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z6189 u94 94),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z2284 37),(R (R (R Z6971 u70 70) u88 88) u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3184 u54 54),(R (R (R Z7548 u44 44) u82 82) u108 108),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z506,Z4676,Z506,Z506⟩,⟨(R u27 Z1397 27),(R Z6460 u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,(R (R Z7087 u82 82) u104 104),Z2451,Z2451⟩,⟨Z3359,(R (R Z7753 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z681,(R Z4888 u8 8),Z681,Z681⟩,⟨Z1621,(R (R Z6638 u44 44) u108 108),Z1621,Z1621⟩,⟨(R u56 Z2665 56),Z7252,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4008 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z827,(R (R Z6004 u44 44) u108 108),Z827,Z827⟩,⟨(R u101 Z1999 101),(R (R Z6893 u70 70) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2973 121),(R Z7440 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4416,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u56 Z1219 56),(R Z6250 u94 94),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2345,(R (R (R Z6994 u44 44) u70 70) u108 108),Z2345,Z2345⟩,⟨Z3241,(R (R (R Z7653 u44 44) u88 88) u108 108),Z3241,Z3241⟩⟩,⟨⟨(R u91 Z555 91),(R Z4755 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R (R Z6505 u44 44) u94 94) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2511,Z7133,Z2511,Z2511⟩,⟨Z3432,Z7787,Z3432,Z3432⟩⟩,⟨⟨(R Z719 u70 70),Z5114,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6694,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2712 37),(R (R Z7277 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4088,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u27 Z945 27),(R (R Z6053 u70 70) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2134,(R Z6913 u70 70),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7469 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4512,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R (R Z1354 u82 82) u94 94),(R Z6317 u104 104),(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2379,(R (R (R Z7020 u44 44) u70 70) u108 108),Z2379,Z2379⟩,⟨Z3276,(R Z7678 u88 88),Z3276,Z3276⟩⟩,⟨⟨Z608,(R Z4782 u8 8),Z608,Z608⟩,⟨Z1513,Z6554,Z1513,Z1513⟩,⟨(R u118 Z2578 118),Z7165,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3491,(R (R Z7821 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z749,Z5176,Z749,Z749⟩,⟨Z1763,(R (R Z6772 u44 44) u108 108),Z1763,Z1763⟩,⟨(R (R Z2854 u117 117) u120 120),(R Z7337 u88 88),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4172,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z6098 u70 70),Z1003,Z1003⟩,⟨Z2168,(R (R Z6935 u70 70) u94 94),Z2168,Z2168⟩,⟨(R u57 Z3112 57),(R Z7522 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z463,(R Z4584 u36 36),Z463,Z463⟩,⟨(R u91 Z1380 91),(R (R (R Z6374 u44 44) u82 82) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R Z7054 u82 82),Z2427,Z2427⟩,⟨(R Z3311 u120 120),(R Z7733 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z660,(R Z4840 u8 8),Z660,Z660⟩,⟨(R u27 Z1571 27),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,(R (R Z7207 u82 82) u104 104),Z2632,Z2632⟩,Z3575⟩,⟨⟨Z780,(R Z5363 u36 36),Z780,Z780⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z6832 u44 44) u94 94) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u57 Z2916 57),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z815,(R Z5981 u88 88),Z815,Z815⟩,⟨(R u37 Z1961 37),Z6870,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z187,Z4288,Z187,Z187⟩,⟨(R Z1170 u21 21),(R Z6202 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2304 101),(R (R (R (R Z6975 u44 44) u70 70) u88 88) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u118 Z3195 118),(R Z7559 u82 82),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z510,Z4700,Z510,Z510⟩,⟨(R u27 Z1401 27),(R (R (R Z6468 u44 44) u88 88) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2461 u44 44),(R Z7094 u82 82),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3376,Z7765,Z3376,Z3376⟩⟩,⟨⟨Z685,Z5071,Z685,Z685⟩,⟨Z1629,(R (R Z6647 u44 44) u108 108),Z1629,Z1629⟩,⟨Z2681,Z7260,Z2681,Z2681⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4024 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z840 1),Z6014,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u57 Z2067 57),(R Z6899 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),Z7448,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4432 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6265 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),(R (R (R Z7002 u44 44) u70 70) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3259,(R (R (R (R Z7660 u44 44) u88 88) u104 104) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z566,(R Z4761 u8 8),Z566,Z566⟩,⟨Z1457,(R Z6517 u94 94),Z1457,Z1457⟩,⟨(R Z2537 u117 117),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3439,Z7796,Z3439,Z3439⟩⟩,⟨⟨Z724,Z5132,Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6719 u70 70) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z7296 u94 94),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z970 91),(R Z6062 u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2140 u44 44),(R (R Z6920 u70 70) u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3074,Z7475,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z408 1),Z4528,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1358 u82 82) u94 94),Z6325,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2383,(R Z7027 u70 70),Z2383,Z2383⟩,⟨(R u56 Z3282 56),(R Z7693 u94 94),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4787 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1522 u22 22),Z6577,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2591 u82 82),(R Z7176 u88 88),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3510,(R (R Z7826 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z754,Z5182,Z754,Z754⟩,⟨(R Z1788 u36 36),(R (R Z6794 u82 82) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2865 56),(R Z7343 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3789⟩⟩,⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨Z1014,(R Z6126 u94 94),Z1014,Z1014⟩,⟨(R Z2193 u44 44),(R Z6940 u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7529 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z478,Z4612,Z478,Z478⟩,⟨(R u91 Z1384 91),(R Z6383 u82 82),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,(R (R Z7061 u44 44) u108 108),Z2432,Z2432⟩,⟨(R Z3315 u120 120),Z7737,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4847 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1585 91),(R Z6606 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,(R (R (R Z7231 u44 44) u88 88) u108 108),Z2644,Z2644⟩,Z3602⟩,⟨⟨Z790,Z5675,Z790,Z790⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6841 u44 44) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u57 Z2924 57),(R Z7375 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,Z5990,Z819,Z819⟩,⟨(R u37 Z1971 37),Z6880,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),(R Z7410 u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z191,Z4308,Z191,Z191⟩,⟨(R u85 Z1189 85),Z6214,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2313 101),(R (R Z6980 u70 70) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3207 u94 94),(R (R (R (R Z7636 u44 44) u88 88) u94 94) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u27 Z531 27),Z4728,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z6477 u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2477,(R Z7114 u88 88),Z2477,Z2477⟩,⟨Z3384,(R Z7774 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z689,Z5085,Z689,Z689⟩,⟨(R (R Z1653 u88 88) u94 94),Z6657,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2688,(R Z7267 u104 104),Z2688,Z2688⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4044 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z898,Z6028,Z898,Z898⟩,⟨(R u121 Z2096 121),(R (R Z6903 u70 70) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),(R (R Z7454 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z335,Z4464,Z335,Z335⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6273,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2365,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z2365,Z2365⟩,⟨Z3265,(R (R (R Z7667 u44 44) u88 88) u108 108),Z3265,Z3265⟩⟩,⟨⟨(R Z589 u44 44),(R Z4767 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1493 85),Z6536,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2561,(R Z7151 u104 104),Z2561,Z2561⟩,⟨Z3460,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z731,Z5142,Z731,Z731⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6729 u70 70),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2808 56),Z7301,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2160,(R (R (R Z6925 u44 44) u70 70) u108 108),Z2160,Z2160⟩,⟨Z3089,Z7488,Z3089,Z3089⟩⟩,⟨⟨Z429,Z4548,Z429,Z429⟩,⟨(R u27 Z1367 27),(R (R Z6355 u82 82) u88 88),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2401,(R Z7033 u70 70),Z2401,Z2401⟩,⟨Z3294,(R (R (R (R Z7705 u44 44) u94 94) u104 104) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z621,(R Z4794 u8 8),Z621,Z621⟩,⟨Z1553,Z6585,Z1553,Z1553⟩,⟨Z2615,Z7182,Z2615,Z2615⟩,⟨Z3546,Z7833,Z3546,Z3546⟩⟩,⟨⟨Z761,(R Z5198 u36 36),Z761,Z761⟩,⟨Z1813,(R Z6801 u82 82),Z1813,Z1813⟩,⟨(R u56 Z2869 56),Z7353,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4216 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1037 u82 82) u88 88),(R (R Z6141 u44 44) u108 108),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R Z2217 u108 108),(R Z6945 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3150 121),(R Z7538 u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z488,Z4632,Z488,Z488⟩,⟨(R u91 Z1389 91),(R Z6400 u82 82),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,(R Z7071 u94 94),Z2437,Z2437⟩,⟨Z3321,(R Z7743 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z673,(R Z4857 u8 8),Z673,Z673⟩,⟨(R u91 Z1596 91),(R Z6614 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2649,(R Z7238 u94 94),Z2649,Z2649⟩,Z3615⟩,⟨⟨(R Z803 u8 8),Z5829,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1889 101),Z6855,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2930 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3988 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z823,(R Z5998 u104 104),Z823,Z823⟩,⟨(R u101 Z1995 101),(R (R Z6887 u70 70) u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2953 57),(R Z7428 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4384 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1199 u88 88),Z6233,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2322 101),(R (R Z6986 u70 70) u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,(R Z7646 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4741 u8 8) u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),(R Z6494 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2488,(R Z7129 u104 104),Z2488,Z2488⟩,⟨Z3403,(R (R Z7780 u44 44) u108 108),Z3403,Z3403⟩⟩,⟨⟨Z701,Z5109,Z701,Z701⟩,⟨(R Z1657 u88 88),Z6666,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2695 u120 120),(R (R Z7272 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z908 u22 22),(R Z6035 u70 70),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2112,(R (R Z6909 u70 70) u104 104),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7463 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4480,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1324,(R Z6293 u82 82),Z1324,Z1324⟩,⟨Z2374,(R (R Z7015 u70 70) u104 104),Z2374,Z2374⟩,⟨Z3270,(R (R (R Z7672 u44 44) u88 88) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z596,(R Z4775 u8 8),Z596,Z596⟩,⟨Z1506,(R (R Z6544 u44 44) u108 108),Z1506,Z1506⟩,⟨(R Z2567 u54 54),(R (R Z7156 u44 44) u108 108),(R Z2567 u54 54),(R Z2567 u54 54)⟩,⟨Z3470,(R Z7810 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z739,Z5159,Z739,Z739⟩,⟨Z1758,Z6744,Z1758,Z1758⟩,⟨(R u56 Z2815 56),(R Z7315 u82 82),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R Z6084 u70 70),Z995,Z995⟩,⟨(R Z2164 u108 108),(R Z6930 u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z3102 u108 108),(R (R Z7506 u82 82) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4564 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1374 27),(R Z6365 u82 82),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2414,(R Z7042 u94 94),Z2414,Z2414⟩,⟨Z3302,(R (R (R Z7716 u44 44) u94 94) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z643,(R Z4827 u8 8),Z643,Z643⟩,⟨(R u27 Z1560 27),Z6596,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2623,Z7196,Z2623,Z2623⟩,⟨Z3569,Z7845,Z3569,Z3569⟩⟩,⟨⟨Z773,(R Z5342 u36 36),Z773,Z773⟩,⟨Z1847,(R (R (R Z6822 u44 44) u88 88) u108 108),Z1847,Z1847⟩,⟨(R u56 Z2879 56),Z7361,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3829⟩⟩,⟨⟨⟨Z174,Z4252,Z174,Z174⟩,⟨(R u86 (R u85 Z1069 85) 86),Z6156,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z2222,(R (R (R Z6951 u70 70) u82 82) u104 104),Z2222,Z2222⟩,⟨(R Z3179 u54 54),(R (R Z7544 u82 82) u104 104),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z499,Z4656,Z499,Z499⟩,⟨(R u91 Z1393 91),(R Z6455 u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,Z7078,Z2444,Z2444⟩,⟨Z3341,(R (R Z7748 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z677,(R Z4876 u8 8),Z677,Z677⟩,⟨Z1608,(R (R Z6629 u44 44) u108 108),Z1608,Z1608⟩,⟨Z2656,Z7248,Z2656,Z2656⟩,Z3632⟩,⟨⟨Z807,Z5958,Z807,Z807⟩,⟨(R u101 Z1895 101),(R Z6859 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2934 121),Z7384,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z812,Z5969,Z812,Z812⟩,⟨(R u118 (R u101 Z1939 101) 118),(R (R Z6867 u44 44) u108 108),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2942 121),(R (R Z7400 u82 82) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z184,(R Z4276 u36 36),Z184,Z184⟩,⟨Z1148,Z6194,Z1148,Z1148⟩,⟨(R u37 Z2285 37),(R (R Z6972 u70 70) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u118 Z3186 118),(R (R (R Z7550 u44 44) u82 82) u108 108),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z507,Z4684,Z507,Z507⟩,⟨(R u27 Z1398 27),(R (R (R Z6465 u44 44) u88 88) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,(R (R (R Z7088 u44 44) u82 82) u108 108),Z2455,Z2455⟩,⟨Z3372,Z7755,Z3372,Z3372⟩⟩,⟨⟨Z682,(R Z4903 u8 8),Z682,Z682⟩,⟨Z1622,(R (R Z6640 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2675,Z7253,Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4012 u8 8) u36 36),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z829,Z6005,Z829,Z829⟩,⟨(R u101 Z2000 101),(R (R (R Z6894 u44 44) u70 70) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2974 121),(R Z7445 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4420,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6254,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2348,(R Z6996 u70 70),Z2348,Z2348⟩,⟨Z3245,(R Z7654 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z557 91),(R Z4756 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R (R (R Z6506 u44 44) u94 94) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3433,Z7789,Z3433,Z3433⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5116,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6696,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2714 37),Z7279,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,⟨(R u27 Z954 27),(R (R Z6054 u70 70) u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2135,(R Z6915 u70 70),Z2135,Z2135⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7470 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z4516 u36 36),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z6318 u104 104),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2380,(R (R (R Z7021 u44 44) u70 70) u108 108),Z2380,Z2380⟩,⟨(R u56 Z3278 56),(R Z7680 u88 88),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z612,(R Z4783 u8 8),Z612,Z612⟩,⟨Z1516,Z6562,Z1516,Z1516⟩,⟨(R u118 Z2579 118),Z7168,(R u118 Z2579 118),(R u118 Z2579 118)⟩,⟨Z3495,(R (R Z7822 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z751,Z5177,Z751,Z751⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7338 u88 88),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z6112,Z1005,Z1005⟩,⟨(R Z2169 u108 108),(R Z6936 u70 70),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z3118 57),(R (R Z7523 u82 82) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z471,(R Z4588 u36 36),Z471,Z471⟩,⟨(R u91 Z1381 91),(R Z6377 u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z7056 u88 88),Z2429,Z2429⟩,⟨(R Z3312 u120 120),(R (R Z7734 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4842 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1572 27),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,(R Z7228 u88 88),Z2639,Z2639⟩,Z3579⟩,⟨⟨Z783,(R Z5376 u36 36),Z783,Z783⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6833 u94 94),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u57 Z2917 57),(R Z7371 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z816,(R Z5982 u88 88),Z816,Z816⟩,⟨(R u37 Z1962 37),Z6873,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,(R Z7405 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z188,Z4292,Z188,Z188⟩,⟨(R u85 Z1186 85),(R (R Z6205 u44 44) u108 108),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2307 101),(R (R Z6976 u70 70) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3196,(R Z7560 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z511,Z4704,Z511,Z511⟩,⟨(R u27 Z1402 27),(R Z6469 u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2464,(R Z7108 u88 88),Z2464,Z2464⟩,⟨Z3378,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z686,Z5074,Z686,Z686⟩,⟨Z1631,(R (R Z6648 u44 44) u108 108),Z1631,Z1631⟩,⟨Z2682,Z7264,Z2682,Z2682⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4028 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z6016,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u57 Z2076 57),(R Z6900 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2978 121),Z7449,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4436,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6266 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),(R Z7003 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3260,(R (R Z7662 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z576,(R Z4762 u8 8),Z576,Z576⟩,⟨(R Z1469 u21 21),(R Z6518 u94 94),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2541,(R Z7146 u104 104),Z2541,Z2541⟩,⟨Z3441,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z726,Z5135,Z726,Z726⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6723 u70 70) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7297,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),(R Z6066 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2148,(R (R Z6921 u70 70) u94 94),Z2148,Z2148⟩,⟨(R Z3075 u44 44),Z7477,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4532,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1362 27),Z6345,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2388,(R Z7029 u70 70),Z2388,Z2388⟩,⟨(R u56 Z3284 56),(R (R (R Z7698 u44 44) u94 94) u108 108),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4788 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1523,Z6578,Z1523,Z1523⟩,⟨Z2594,(R Z7177 u94 94),Z2594,Z2594⟩,⟨Z3512,(R (R Z7828 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z755,Z5190,Z755,Z755⟩,⟨Z1791,(R (R Z6795 u82 82) u94 94),Z1791,Z1791⟩,⟨(R u56 Z2866 56),(R (R (R Z7346 u44 44) u94 94) u108 108),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3791⟩⟩,⟨⟨⟨Z149,Z4204,Z149,Z149⟩,⟨Z1025,Z6130,Z1025,Z1025⟩,⟨Z2207,(R Z6941 u70 70),Z2207,Z2207⟩,⟨(R u121 Z3138 121),(R (R Z7531 u82 82) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z480,Z4616,Z480,Z480⟩,⟨(R u91 Z1385 91),(R Z6386 u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2433,Z7064,Z2433,Z2433⟩,⟨(R Z3316 u120 120),Z7740,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4848 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1586 91),(R Z6608 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,(R Z7232 u88 88),Z2646,Z2646⟩,Z3603⟩,⟨⟨(R Z799 u8 8),Z5677,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6844,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u57 Z2925 57),(R Z7376 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,Z5993,Z820,Z820⟩,⟨(R u37 Z1972 37),Z6883,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),(R Z7424 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z192,Z4312,Z192,Z192⟩,⟨(R u85 Z1190 85),Z6218,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2316 101),(R (R Z6982 u70 70) u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3211,(R Z7643 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z534,Z4732,Z534,Z534⟩,⟨(R u91 Z1422 91),(R Z6480 u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7116 u88 88),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3385,(R (R Z7776 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z690,Z5087,Z690,Z690⟩,⟨(R (R Z1654 u88 88) u94 94),Z6658,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2689,(R Z7268 u104 104),Z2689,Z2689⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4048 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z904 u22 22),(R Z6030 u70 70),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u121 Z2100 121),(R (R Z6905 u70 70) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),Z7460,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4468,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6277,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2367,(R (R Z7010 u70 70) u104 104),Z2367,Z2367⟩,⟨(R u56 Z3266 56),(R (R (R Z7668 u44 44) u88 88) u108 108),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4768 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1496 u94 94),(R Z6538 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2562 u54 54),(R (R Z7152 u44 44) u108 108),(R Z2562 u54 54),(R Z2562 u54 54)⟩,⟨Z3462,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z733,Z5146,Z733,Z733⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6730 u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2810 56),Z7303,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R (R (R Z6076 u44 44) u70 70) u108 108),Z989,Z989⟩,⟨Z2161,(R Z6926 u70 70),Z2161,Z2161⟩,⟨Z3096,(R (R Z7502 u82 82) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z434 65),Z4552,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1368 27),(R (R Z6357 u82 82) u94 94),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2403,(R Z7036 u70 70),Z2403,Z2403⟩,⟨Z3296,(R (R (R Z7712 u44 44) u94 94) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z639,(R Z4796 u8 8),Z639,Z639⟩,⟨(R u27 Z1554 27),Z6586,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,(R Z7191 u94 94),Z2616,Z2616⟩,⟨Z3550,Z7838,Z3550,Z3550⟩⟩,⟨⟨Z765,Z5199,Z765,Z765⟩,⟨Z1814,(R Z6805 u82 82),Z1814,Z1814⟩,⟨(R u56 Z2876 56),(R Z7354 u104 104),(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4224,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1038 u82 82) u88 88),(R (R Z6142 u44 44) u108 108),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R Z2219 u108 108),(R (R (R Z6947 u70 70) u82 82) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3155 u117 117),(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z489,Z4640,Z489,Z489⟩,⟨(R u91 Z1390 91),(R (R Z6450 u88 88) u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z7072,Z2438,Z2438⟩,⟨Z3322,(R Z7744 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z674,(R (R Z4861 u8 8) u36 36),Z674,Z674⟩,⟨(R u91 Z1597 91),(R Z6616 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,(R Z7239 u94 94),Z2651,Z2651⟩,Z3616⟩,⟨⟨Z804,Z5894,Z804,Z804⟩,⟨(R u101 Z1890 101),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3996 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z824,(R Z6000 u104 104),Z824,Z824⟩,⟨(R u101 Z1996 101),(R (R Z6889 u70 70) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2954 57),(R Z7429 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4388,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R Z6237 u82 82),Z1206,Z1206⟩,⟨Z2329,(R (R Z6988 u70 70) u94 94),Z2329,Z2329⟩,⟨Z3236,(R Z7647 u88 88),Z3236,Z3236⟩⟩,⟨⟨(R u91 Z548 91),(R Z4751 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R Z6496 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),(R (R Z7130 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3415,(R (R Z7781 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z704,Z5110,Z704,Z704⟩,⟨(R (R Z1658 u88 88) u94 94),Z6674,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R Z2696 u120 120),(R (R Z7273 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z909 u22 22),(R Z6038 u70 70),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z2117,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7464 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4496,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1325,(R Z6296 u82 82),Z1325,Z1325⟩,⟨Z2376,(R (R (R Z7016 u44 44) u70 70) u108 108),Z2376,Z2376⟩,⟨(R u56 Z3272 56),(R Z7673 u88 88),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z602,(R Z4776 u8 8),Z602,Z602⟩,⟨Z1507,Z6548,Z1507,Z1507⟩,⟨(R u118 Z2568 118),(R (R Z7157 u44 44) u108 108),(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3472,(R Z7811 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z742,Z5162,Z742,Z742⟩,⟨Z1759,Z6747,Z1759,Z1759⟩,⟨Z2824,(R Z7333 u88 88),Z2824,Z2824⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1000,(R Z6086 u70 70),Z1000,Z1000⟩,⟨(R Z2165 u108 108),(R Z6931 u70 70),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z3103 u108 108),(R (R Z7507 u82 82) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4568 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),(R Z6366 u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R Z7045 u104 104),Z2415,Z2415⟩,⟨Z3303,(R (R (R Z7717 u44 44) u94 94) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z647,(R (R Z4828 u8 8) u36 36),Z647,Z647⟩,⟨(R u27 Z1565 27),Z6597,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,(R (R Z7203 u82 82) u88 88),Z2626,Z2626⟩,⟨Z3570,Z7851,Z3570,Z3570⟩⟩,⟨⟨Z775,Z5352,Z775,Z775⟩,⟨Z1848,(R Z6823 u88 88),Z1848,Z1848⟩,⟨(R u56 (R Z2880 u54 54) 56),(R Z7362 u104 104),(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩,Z3830⟩⟩,⟨⟨⟨Z175,Z4260,Z175,Z175⟩,⟨(R u86 (R u85 Z1070 85) 86),Z6170,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z2276,(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),Z2276,Z2276⟩,⟨(R Z3180 u54 54),(R (R Z7545 u82 82) u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z500,Z4664,Z500,Z500⟩,⟨Z1394,(R Z6456 u88 88),Z1394,Z1394⟩,⟨Z2445,Z7081,Z2445,Z2445⟩,⟨Z3351,(R (R Z7749 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z678,(R Z4882 u8 8),Z678,Z678⟩,⟨Z1614,(R (R Z6630 u44 44) u108 108),Z1614,Z1614⟩,⟨(R u56 Z2658 56),(R Z7249 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3633⟩,⟨⟨Z808,Z5961,Z808,Z808⟩,⟨(R u101 Z1898 101),(R Z6862 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),Z7388,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z813,(R Z5973 u82 82),Z813,Z813⟩,⟨(R u37 Z1959 37),(R (R Z6868 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),(R Z7401 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z185,Z4280,Z185,Z185⟩,⟨Z1154,Z6196,Z1154,Z1154⟩,⟨(R u37 Z2290 37),(R (R Z6973 u70 70) u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3187,(R (R (R Z7551 u44 44) u82 82) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z508,Z4688,Z508,Z508⟩,⟨(R u27 Z1399 27),(R (R (R Z6466 u44 44) u88 88) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2456 u44 44),(R Z7089 u82 82),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3373,Z7759,Z3373,Z3373⟩⟩,⟨⟨Z683,Z5059,Z683,Z683⟩,⟨Z1626,(R (R Z6645 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2676,(R Z7257 u104 104),Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R Z4016 u8 8),Z35,Z35⟩,⟨Z830,Z6009,Z830,Z830⟩,⟨(R Z2009 u104 104),(R Z6896 u70 70),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2975 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨Z1254,Z6258,Z1254,Z1254⟩,⟨(R Z2350 u38 38),(R Z6997 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3246,(R Z7655 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z560,(R Z4757 u8 8),Z560,Z560⟩,⟨Z1447,(R Z6509 u94 94),Z1447,Z1447⟩,⟨(R u121 Z2523 121),Z7141,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3436,Z7792,Z3436,Z3436⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5127,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6698,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2722 u21 21) u54 54),Z7281,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z964 91),(R (R Z6055 u70 70) u88 88),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2137,(R Z6917 u70 70),Z2137,Z2137⟩,⟨Z3052,(R (R Z7472 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4520,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R Z1356 u94 94),(R (R Z6321 u44 44) u108 108),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2381,(R Z7022 u70 70),Z2381,Z2381⟩,⟨(R u56 Z3279 56),(R Z7683 u88 88),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4785 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1519,Z6564,Z1519,Z1519⟩,⟨Z2581,Z7169,Z2581,Z2581⟩,⟨Z3508,(R (R Z7823 u44 44) u108 108),Z3508,Z3508⟩⟩,⟨⟨Z752,Z5180,Z752,Z752⟩,⟨(R Z1786 u36 36),Z6775,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2856 u117 117) u120 120),(R Z7339 u88 88),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,(R Z6114 u82 82),Z1008,Z1008⟩,⟨Z2170,(R (R Z6938 u70 70) u104 104),Z2170,Z2170⟩,⟨(R u57 Z3123 57),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z472,Z4596,Z472,Z472⟩,⟨(R u91 Z1382 91),(R Z6381 u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2430,(R Z7057 u94 94),Z2430,Z2430⟩,⟨Z3313,Z7735,Z3313,Z3313⟩⟩,⟨⟨(R Z666 u69 69),(R Z4844 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1580 91),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2641,(R Z7229 u88 88),Z2641,Z2641⟩,Z3589⟩,⟨⟨Z784,(R Z5379 u36 36),Z784,Z784⟩,⟨(R Z1867 u104 104),(R Z6834 u94 94),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2918 57),(R Z7372 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z817,(R Z5985 u94 94),Z817,Z817⟩,⟨(R u37 Z1969 37),Z6874,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),(R Z7406 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z189,Z4296,Z189,Z189⟩,⟨(R u85 Z1187 85),(R (R Z6206 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2310 101),(R (R Z6977 u70 70) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u118 Z3198 118),(R Z7566 u82 82),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R u27 Z518 27),Z4708,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),(R Z6470 u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2465,(R (R Z7110 u88 88) u104 104),Z2465,Z2465⟩,⟨Z3380,(R Z7771 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z687,Z5077,Z687,Z687⟩,⟨Z1642,(R (R Z6650 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2683,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2683,Z2683⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4032 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z6022,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z2086,(R Z6901 u70 70),Z2086,Z2086⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z332,Z4452,Z332,Z332⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6268 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2359,(R Z7004 u70 70),Z2359,Z2359⟩,⟨Z3263,(R (R Z7663 u88 88) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z586,(R Z4765 u8 8),Z586,Z586⟩,⟨Z1470,(R Z6525 u94 94),Z1470,Z1470⟩,⟨Z2551,(R Z7147 u104 104),Z2551,Z2551⟩,⟨Z3443,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z728,Z5136,Z728,Z728⟩,⟨Z1712,(R (R (R Z6724 u44 44) u70 70) u108 108),Z1712,Z1712⟩,⟨Z2806,(R Z7299 u104 104),Z2806,Z2806⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),(R (R Z6070 u70 70) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2150,(R Z6922 u70 70),Z2150,Z2150⟩,⟨(R Z3076 u44 44),Z7478,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u1 Z417 1),Z4536,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1363 27),(R (R Z6353 u82 82) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2389,(R Z7030 u70 70),Z2389,Z2389⟩,⟨Z3291,(R Z7699 u94 94),Z3291,Z3291⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4789 u8 8) u36 36),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1525 u22 22),Z6581,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2600,(R Z7180 u104 104),Z2600,Z2600⟩,⟨Z3539,(R (R Z7829 u44 44) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z758,Z5191,Z758,Z758⟩,⟨Z1799,(R (R Z6798 u82 82) u104 104),Z1799,Z1799⟩,⟨(R u56 Z2867 56),(R Z7347 u94 94),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3792⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4208,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1035,Z6134,Z1035,Z1035⟩,⟨Z2211,(R Z6942 u70 70),Z2211,Z2211⟩,⟨(R u121 Z3143 121),(R (R (R Z7532 u44 44) u82 82) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z481,Z4620,Z481,Z481⟩,⟨(R u91 Z1387 91),(R Z6394 u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2434,(R Z7068 u82 82),Z2434,Z2434⟩,⟨Z3317,(R (R (R Z7741 u44 44) u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4852 u8 8),Z671,Z671⟩,⟨(R u91 Z1591 91),(R Z6610 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,(R Z7234 u88 88),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R Z801 u8 8),(R Z5776 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1879 37),Z6846,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2926 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3984 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,Z5994,Z821,Z821⟩,⟨(R u37 Z1973 37),(R Z6884 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),(R (R Z7426 u88 88) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z193,Z4372,Z193,Z193⟩,⟨Z1193,Z6225,Z1193,Z1193⟩,⟨(R u101 Z2317 101),(R (R Z6983 u70 70) u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3219,(R (R Z7644 u88 88) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z541 91),(R Z4733 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R Z6488 u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7122 u94 94),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3388,(R (R Z7777 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z691,Z5106,Z691,Z691⟩,⟨(R Z1655 u94 94),Z6659,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2693,(R Z7270 u104 104),Z2693,Z2693⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u22 22),(R Z6032 u70 70),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u121 Z2102 121),(R (R Z6906 u70 70) u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z348 u69 69),Z4472,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6278,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2368,(R (R Z7011 u70 70) u104 104),Z2368,Z2368⟩,⟨Z3267,(R (R (R Z7669 u44 44) u88 88) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z592,(R Z4771 u8 8),Z592,Z592⟩,⟨Z1501,(R Z6540 u104 104),Z1501,Z1501⟩,⟨(R Z2563 u54 54),(R (R Z7153 u44 44) u108 108),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3463,(R Z7804 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z734,(R Z5151 u36 36),Z734,Z734⟩,⟨(R Z1737 u38 38),(R Z6740 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2811 56),(R (R Z7309 u82 82) u94 94),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z6078 u70 70),Z990,Z990⟩,⟨Z2162,(R Z6927 u70 70),Z2162,Z2162⟩,⟨Z3100,(R (R (R Z7504 u82 82) u88 88) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z437 65),(R Z4556 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1369 27),(R Z6362 u82 82),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2404,Z7038,Z2404,Z2404⟩,⟨Z3297,(R (R (R Z7713 u44 44) u94 94) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z640,(R Z4797 u8 8),Z640,Z640⟩,⟨(R u27 Z1558 27),Z6588,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2619,(R Z7194 u104 104),Z2619,Z2619⟩,⟨Z3564,Z7839,Z3564,Z3564⟩⟩,⟨⟨Z766,Z5282,Z766,Z766⟩,⟨Z1815,(R Z6819 u88 88),Z1815,Z1815⟩,⟨(R u56 Z2877 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4228,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1040 u88 88),(R (R Z6144 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2220 u108 108),(R (R (R Z6948 u70 70) u82 82) u94 94),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3158,(R (R Z7540 u82 82) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z497,Z4644,Z497,Z497⟩,⟨(R u91 Z1391 91),(R Z6453 u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,(R Z7074 u104 104),Z2439,Z2439⟩,⟨Z3337,(R Z7746 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z675,(R Z4869 u8 8),Z675,Z675⟩,⟨(R u91 Z1598 91),(R Z6622 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2652 56),(R (R (R Z7241 u44 44) u94 94) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3619⟩,⟨⟨Z805,Z5930,Z805,Z805⟩,⟨(R u101 Z1891 101),(R Z6857 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4000 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z825,(R (R Z6001 u44 44) u108 108),Z825,Z825⟩,⟨(R u101 Z1997 101),(R (R Z6890 u70 70) u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7437 u44 44) u94 94) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4400,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u56 Z1208 56),(R Z6246 u88 88),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2341,(R Z6992 u70 70),Z2341,Z2341⟩,⟨Z3239,(R Z7648 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z550 91),(R Z4752 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R Z6497 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2493 57),Z7131,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3417,Z7782,Z3417,Z3417⟩⟩,⟨⟨Z710,Z5112,Z710,Z710⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6682,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2698 u120 120),(R (R Z7274 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z6040 u70 70),Z936,Z936⟩,⟨Z2122,(R Z6911 u70 70),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7467 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z384,Z4504,Z384,Z384⟩,⟨Z1330,(R Z6305 u94 94),Z1330,Z1330⟩,⟨Z2377,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2377,Z2377⟩,⟨(R u56 Z3273 56),(R Z7674 u88 88),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z603,(R Z4777 u8 8),Z603,Z603⟩,⟨Z1510,Z6550,Z1510,Z1510⟩,⟨Z2570,Z7159,Z2570,Z2570⟩,⟨Z3475,(R (R Z7818 u44 44) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z744,Z5172,Z744,Z744⟩,⟨Z1760,(R Z6752 u88 88),Z1760,Z1760⟩,⟨Z2850,(R Z7334 u88 88),Z2850,Z2850⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,(R Z6094 u70 70),Z1001,Z1001⟩,⟨(R Z2166 u108 108),(R (R Z6932 u70 70) u82 82),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3105,(R (R Z7510 u82 82) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z455,(R Z4572 u36 36),Z455,Z455⟩,⟨(R u91 Z1378 91),(R (R Z6369 u82 82) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,(R (R Z7046 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3306,(R Z7723 u94 94),Z3306,Z3306⟩⟩,⟨⟨Z648,(R Z4833 u8 8),Z648,Z648⟩,⟨(R u27 Z1566 27),Z6598,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2627,(R (R Z7204 u82 82) u94 94),Z2627,Z2627⟩,Z3572⟩,⟨⟨Z776,(R Z5353 u36 36),Z776,Z776⟩,⟨Z1854,(R Z6824 u88 88),Z1854,Z1854⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7363 u44 44) u108 108),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩,Z3833⟩⟩,⟨⟨⟨Z176,Z4264,Z176,Z176⟩,⟨(R u86 (R u85 Z1073 85) 86),(R Z6177 u82 82),(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u37 Z2278 37),(R (R Z6954 u70 70) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3181,(R (R (R Z7546 u44 44) u82 82) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z501,Z4668,Z501,Z501⟩,⟨(R u27 Z1395 27),(R Z6457 u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2449,(R (R Z7083 u82 82) u88 88),Z2449,Z2449⟩,⟨Z3352,(R (R Z7750 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z679,(R Z4886 u8 8),Z679,Z679⟩,⟨Z1617,(R (R Z6633 u44 44) u108 108),Z1617,Z1617⟩,⟨(R u56 Z2660 56),(R (R Z7250 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3635⟩,⟨⟨Z809,Z5962,Z809,Z809⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6863 u44 44) u108 108),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u121 Z2938 121),Z7393,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,(R Z5974 u82 82),Z814,Z814⟩,⟨(R u37 Z1960 37),Z6869,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2944 121),(R (R Z7403 u82 82) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z186,Z4284,Z186,Z186⟩,⟨Z1158,Z6198,Z1158,Z1158⟩,⟨(R u37 Z2291 37),(R (R (R Z6974 u70 70) u88 88) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u118 Z3192 118),(R Z7557 u82 82),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z509,Z4692,Z509,Z509⟩,⟨(R u27 Z1400 27),(R (R (R Z6467 u44 44) u88 88) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2458 u44 44),(R Z7090 u82 82),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3375,Z7764,Z3375,Z3375⟩⟩,⟨⟨Z684,Z5067,Z684,Z684⟩,⟨Z1628,(R (R Z6646 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2677,(R (R Z7258 u44 44) u108 108),Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z833 1),Z6010,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6897 u70 70),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2976 121),Z7447,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4428,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6262 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),(R (R Z7001 u70 70) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3247,(R Z7656 u88 88),Z3247,Z3247⟩⟩,⟨⟨Z565,(R Z4759 u8 8),Z565,Z565⟩,⟨Z1450,(R Z6514 u94 94),Z1450,Z1450⟩,⟨(R u121 Z2529 121),Z7144,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3437,Z7793,Z3437,Z3437⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5131,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6710,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z7286,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4112,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z967 91),(R (R Z6058 u70 70) u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2138 u44 44),(R (R Z6918 u70 70) u82 82),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z3073 u44 44),(R (R Z7473 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z406,Z4524,Z406,Z406⟩,⟨(R Z1357 u82 82),(R (R Z6322 u44 44) u108 108),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2382,(R Z7023 u70 70),Z2382,Z2382⟩,⟨(R u56 Z3281 56),(R (R (R Z7690 u44 44) u94 94) u108 108),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4786 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1521 u22 22),(R (R Z6574 u44 44) u108 108),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u118 Z2584 118),Z7173,(R u118 Z2584 118),(R u118 Z2584 118)⟩,⟨Z3509,(R (R Z7825 u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z753,Z5181,Z753,Z753⟩,⟨(R Z1787 u36 36),(R (R Z6786 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2858 u117 117),(R Z7341 u88 88),(R Z2858 u117 117),(R Z2858 u117 117)⟩,Z3787⟩⟩,⟨⟨⟨Z139,Z4188,Z139,Z139⟩,⟨Z1011,(R Z6122 u88 88),Z1011,Z1011⟩,⟨Z2188,(R (R (R Z6939 u44 44) u70 70) u108 108),Z2188,Z2188⟩,⟨(R u121 Z3132 121),(R Z7525 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z475,Z4604,Z475,Z475⟩,⟨(R u91 Z1383 91),(R Z6382 u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2431,(R Z7060 u104 104),Z2431,Z2431⟩,⟨(R Z3314 u120 120),Z7736,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4846 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1584 91),(R Z6605 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,(R (R Z7230 u88 88) u104 104),Z2642,Z2642⟩,Z3596⟩,⟨⟨Z789,Z5674,Z789,Z789⟩,⟨(R Z1868 u108 108),(R Z6835 u94 94),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2923 57),(R Z7373 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z818,(R Z5986 u94 94),Z818,Z818⟩,⟨(R u37 Z1970 37),Z6877,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2948 57),(R Z7409 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z190,Z4304,Z190,Z190⟩,⟨(R u85 Z1188 85),(R (R Z6208 u44 44) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2311 101),(R (R Z6978 u70 70) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u118 Z3201 118),(R (R Z7633 u88 88) u94 94),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u27 Z522 27),Z4724,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),(R Z6474 u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,(R (R (R Z7111 u44 44) u88 88) u108 108),Z2471,Z2471⟩,⟨Z3382,(R Z7772 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z688,(R Z5078 u36 36),Z688,Z688⟩,⟨Z1651,(R (R Z6652 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2687,(R Z7266 u104 104),Z2687,Z2687⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4040 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,Z6026,Z887,Z887⟩,⟨(R u121 Z2093 121),(R Z6902 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),Z7452,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z334,Z4460,Z334,Z334⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6269,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2361,(R Z7005 u70 70),Z2361,Z2361⟩,⟨Z3264,(R (R Z7665 u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z588 u44 44),(R Z4766 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u85 Z1487 85),Z6534,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2557,(R Z7148 u104 104),Z2557,Z2557⟩,⟨Z3446,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z729,Z5137,Z729,Z729⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6725 u70 70),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2807 56),(R (R Z7300 u44 44) u108 108),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4136,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R (R Z6072 u70 70) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2152,(R (R Z6924 u70 70) u104 104),Z2152,Z2152⟩,⟨(R Z3077 u44 44),Z7485,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4544,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1364 27),(R (R Z6354 u82 82) u88 88),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2392,(R Z7032 u70 70),Z2392,Z2392⟩,⟨Z3293,(R Z7700 u94 94),Z3293,Z3293⟩⟩,⟨⟨Z618,(R Z4793 u8 8),Z618,Z618⟩,⟨(R Z1526 u22 22),Z6582,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2606,(R (R Z7181 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3545,(R (R Z7832 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z759,Z5192,Z759,Z759⟩,⟨Z1812,(R (R (R Z6799 u44 44) u82 82) u108 108),Z1812,Z1812⟩,⟨(R u56 Z2868 56),(R Z7349 u94 94),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4212,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1036 u82 82) u88 88),(R Z6138 u104 104),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z2214,(R Z6944 u70 70),Z2214,Z2214⟩,⟨(R u121 Z3144 121),(R Z7534 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z484,Z4624,Z484,Z484⟩,⟨(R u91 Z1388 91),(R Z6398 u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z7070 u88 88),Z2435,Z2435⟩,⟨Z3319,(R Z7742 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z672,(R Z4853 u8 8),Z672,Z672⟩,⟨(R u91 Z1592 91),(R Z6613 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2648 56),(R Z7236 u88 88),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3614⟩,⟨⟨(R Z802 u8 8),(R Z5780 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6849 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2929 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3987 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z822,(R Z5997 u104 104),Z822,Z822⟩,⟨(R u37 Z1974 37),(R Z6886 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z7427 u44 44) u88 88) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4380,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1194,Z6229,Z1194,Z1194⟩,⟨(R u101 Z2320 101),(R (R (R (R Z6985 u44 44) u70 70) u94 94) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,(R (R (R Z7645 u44 44) u88 88) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z544 91),(R Z4735 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R Z6490 u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7128,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3390,(R (R Z7778 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z698,Z5107,Z698,Z698⟩,⟨(R (R Z1656 u88 88) u94 94),Z6665,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2694 u120 120),(R Z7271 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u22 22),(R Z6034 u70 70),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u121 Z2106 121),(R Z6907 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7462 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4476 u36 36),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1307,Z6289,Z1307,Z1307⟩,⟨Z2371,(R (R Z7012 u70 70) u104 104),Z2371,Z2371⟩,⟨(R u56 Z3269 56),(R (R (R Z7671 u44 44) u88 88) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z593,(R Z4773 u8 8),Z593,Z593⟩,⟨Z1504,(R (R Z6542 u44 44) u108 108),Z1504,Z1504⟩,⟨(R Z2564 u54 54),(R (R Z7154 u44 44) u108 108),(R Z2564 u54 54),(R Z2564 u54 54)⟩,⟨Z3469,(R Z7808 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z735,(R Z5154 u36 36),Z735,Z735⟩,⟨Z1752,(R (R Z6741 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u56 Z2813 56),(R (R Z7312 u82 82) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4152 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R Z6082 u70 70),Z992,Z992⟩,⟨Z2163,(R Z6928 u70 70),Z2163,Z2163⟩,⟨(R Z3101 u108 108),(R (R (R (R Z7505 u44 44) u82 82) u88 88) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4560 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1371 27),(R Z6364 u82 82),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2406,(R Z7039 u82 82),Z2406,Z2406⟩,⟨Z3300,(R (R (R Z7714 u44 44) u94 94) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z642,(R Z4814 u8 8),Z642,Z642⟩,⟨(R u27 Z1559 27),Z6594,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2621,(R (R Z7195 u44 44) u108 108),Z2621,Z2621⟩,⟨Z3566,Z7844,Z3566,Z3566⟩⟩,⟨⟨Z770,Z5341,Z770,Z770⟩,⟨Z1817,(R (R Z6821 u88 88) u104 104),Z1817,Z1817⟩,⟨(R u56 Z2878 56),Z7358,(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3828⟩⟩,⟨⟨⟨Z172,Z4248,Z172,Z172⟩,⟨(R (R Z1041 u82 82) u88 88),Z6154,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R Z2221 u108 108),(R (R Z6949 u70 70) u82 82),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3174,(R (R Z7541 u82 82) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z498,Z4648,Z498,Z498⟩,⟨(R u91 Z1392 91),(R Z6454 u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R (R Z7075 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3339,(R Z7747 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z676,(R Z4874 u8 8),Z676,Z676⟩,⟨Z1606,(R Z6628 u104 104),Z1606,Z1606⟩,⟨(R u56 Z2654 56),(R Z7242 u94 94),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3620⟩,⟨⟨Z806,(R Z5954 u70 70),Z806,Z806⟩,⟨(R u101 Z1894 101),(R Z6858 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2933 121),Z7383,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4004 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z826,(R (R Z6002 u44 44) u108 108),Z826,Z826⟩,⟨(R u101 Z1998 101),(R Z6891 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2956 57),(R Z7438 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4412,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u56 Z1210 56),(R Z6249 u94 94),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2342,(R (R Z6993 u70 70) u104 104),Z2342,Z2342⟩,⟨Z3240,(R Z7650 u88 88),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z554 91),(R Z4754 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z6501 u94 94) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),Z7132,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3425,Z7783,Z3425,Z3425⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5113,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6684,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2699 u120 120),(R (R Z7276 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z941 27),(R (R Z6046 u70 70) u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2126,(R Z6912 u70 70),Z2126,Z2126⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7468 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4508,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1331,Z6316,Z1331,Z1331⟩,⟨Z2378,(R (R (R Z7018 u44 44) u70 70) u108 108),Z2378,Z2378⟩,⟨(R u56 Z3275 56),(R Z7676 u88 88),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z605,(R Z4781 u8 8),Z605,Z605⟩,⟨Z1512,Z6552,Z1512,Z1512⟩,⟨(R u118 Z2573 118),Z7163,(R u118 Z2573 118),(R u118 Z2573 118)⟩,⟨Z3489,(R (R Z7819 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z747,Z5175,Z747,Z747⟩,⟨Z1761,(R Z6771 u104 104),Z1761,Z1761⟩,⟨(R (R Z2853 u117 117) u120 120),(R (R (R Z7336 u44 44) u88 88) u108 108),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R Z6096 u70 70),Z1002,Z1002⟩,⟨(R Z2167 u108 108),(R (R Z6934 u70 70) u88 88),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z3106 57),(R (R Z7512 u82 82) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z459,(R Z4580 u36 36),Z459,Z459⟩,⟨(R u91 Z1379 91),(R (R Z6370 u82 82) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2421,Z7049,Z2421,Z2421⟩,⟨Z3309,(R Z7728 u94 94),Z3309,Z3309⟩⟩,⟨⟨Z654,(R Z4838 u8 8),Z654,Z654⟩,⟨(R u27 Z1570 27),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2630,(R Z7205 u82 82),Z2630,Z2630⟩,Z3574⟩,⟨⟨Z777,Z5354,Z777,Z777⟩,⟨Z1860,(R Z6825 u88 88),Z1860,Z1860⟩,⟨(R u57 Z2915 57),Z7366,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3835⟩⟩,⟨⟨⟨Z179,Z4268,Z179,Z179⟩,⟨(R u85 Z1079 85),(R Z6186 u88 88),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z2281 37),(R (R Z6955 u70 70) u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3182 u54 54),(R (R (R Z7547 u44 44) u82 82) u108 108),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z504,Z4672,Z504,Z504⟩,⟨(R u27 Z1396 27),(R Z6458 u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2450,(R Z7085 u82 82),Z2450,Z2450⟩,⟨Z3353,(R (R Z7752 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4887 u8 8),Z680,Z680⟩,⟨Z1620,(R (R Z6636 u44 44) u108 108),Z1620,Z1620⟩,⟨Z2662,Z7251,Z2662,Z2662⟩,Z3637⟩,⟨⟨Z810,Z5965,Z810,Z810⟩,⟨(R u101 Z1936 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2939 121),Z7394,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24948 ok24948)
