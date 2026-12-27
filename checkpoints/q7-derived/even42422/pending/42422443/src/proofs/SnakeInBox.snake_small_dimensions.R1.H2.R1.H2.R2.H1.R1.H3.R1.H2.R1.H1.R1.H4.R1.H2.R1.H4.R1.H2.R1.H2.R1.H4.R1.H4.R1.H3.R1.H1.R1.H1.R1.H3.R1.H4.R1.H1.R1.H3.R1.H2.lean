import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s25118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 12013699092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 1044919782925271066) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203773452463)) (node (node (lf 1206988891270258698) (lf 16644735171) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686309) (lf 1112516664597741638) (lf 11879686309) (lf 11879686309)) (node (lf 122609976631495) (lf 655420) (lf 122609976631495) (lf 122609976631495)) (lf 16712114357)) (node (node (lf 2080563219) (lf 6862963500321660567580) (lf 2080563219) (lf 2080563219)) (node (lf 1532083) (lf 666609716033650700) (lf 1532083) (lf 1532083)) (lf 8657805345) (lf 9445881518900173848766)) (node (node (lf 121506572181645) (lf 1144050656337707052) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977645) (lf 891790796914212878) (lf 35738221977645) (lf 35738221977645)) (lf 132506789388457) (lf 3260709))) (node (node (node (lf 1597575) (lf 1080971123422527516) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 12013797408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 127554087092256) (lf 876635) (lf 876635)) (lf 62129856716849)) (node (node (lf 9597722761) (lf 138555109695612) (lf 9597722761) (lf 9597722761)) (node (lf 11142328850567594819598) (lf 130849870561360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853147) (lf 140750776959046) (lf 14832853147) (lf 14832853147)) (lf 9445854497302812360888)) (node (node (lf 101715631349897) (lf 8855301932278463594524) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 96766418878476) (lf 1515699) (lf 1515699)) (lf 13134568226422340206628) (lf 141304358969585)) (node (node (lf 122606352326807) (lf 1117019166726733924) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 87970862596116) (lf 4362592303) (lf 4362592303)) (lf 16846282987) (lf 3359031))) (node (node (node (lf 11074117765) (lf 878297596391964716) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 1466428) (lf 128104984289445) (lf 128104984289445)) (node (lf 129757137707148) (lf 11006509092) (lf 129757137707148) (lf 129757137707148)) (lf 141303419347177)) (node (node (lf 1812111379) (lf 116559776514092) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 90169080578056) (lf 35737416622121) (lf 35737416622121)) (node (lf 1135028616763703500) (lf 129757942218856) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9372081034554964132026)) (node (node (lf 981886983952629915) (lf 7084324435803647606824) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 990868890010124300) (lf 4362543157) (lf 4362543157)) (lf 61029942616135) (lf 3211529)) (node (node (lf 1297071879269629980) (lf 891811141637423112) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 17114325151) (lf 891794095449096212) (lf 17114325151) (lf 17114325151)) (lf 132507057823917) (lf 3162439))) (node (node (node (lf 13355901063) (lf 136352529547316) (lf 13355901063) (lf 13355901063)) (node (lf 102266259734690) (lf 14764703795) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966972559) (lf 1062946276330930224) (lf 14966972559) (lf 14966972559)) (lf 2023651)) (node (node (lf 99516071190675) (lf 136355549216880) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 8560181037701221892104) (lf 16174686383) (lf 16174686383)) (node (lf 1144036915261587614) (lf 1153042459476590672) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 1153060609606975708)) (node (node (lf 33537319477261) (lf 1117024660258422824) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 738668409583337486) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 7047274597) (lf 3178773)) (node (node (lf 29140078370853) (lf 98415686582284) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197630113) (lf 8560081968405024210970) (lf 141300197630113) (lf 141300197630113)) (lf 69826572574823) (lf 3260781)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 999897533499818004) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047094343) (lf 8560289133987883630618) (lf 7047094343) (lf 7047094343)) (lf 9372026984762365821102)) (node (node (lf 11611119757) (lf 16644751555) (lf 11611119757) (lf 11611119757)) (node (lf 15906218149) (lf 122052099571763) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951382) (lf 15838576700) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547861)) (node (node (lf 10671546515) (lf 8412490002516081475612) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 693631312455745548) (lf 33538661720085) (lf 33538661720085)) (lf 8657707041) (lf 8658083965)) (node (node (lf 990879889489035404) (lf 8412580087702768582708) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311917) (lf 999877188910710798) (lf 68723839311917) (lf 68723839311917)) (lf 9150666052579048063144) (lf 3522857))) (node (node (node (lf 873787397950718084) (lf 1080950779504255006) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 12013830180) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794253) (lf 990879885126402080) (lf 1794253) (lf 1794253)) (lf 70926084186193)) (node (node (lf 11879440521) (lf 774704908015599644) (lf 11879440521) (lf 11879440521)) (node (lf 16040468655) (lf 1044957171353976926) (lf 16040468655) (lf 16040468655)) (node (lf 14698569883) (lf 15838576720) (lf 14698569883) (lf 14698569883)) (lf 8523849851)) (node (node (lf 828750302635278472) (lf 9298239962830412316700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023609) (lf 9395732492) (lf 2023609) (lf 2023609)) (lf 128108474425509) (lf 141304224751809)) (node (node (lf 105014032031887) (lf 1135043461646352496) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 792714903646765076) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 3522871))) (node (node (node (lf 1006706695) (lf 1080971124496269356) (lf 1006706695) (lf 1006706695)) (node (lf 128105521225897) (lf 135804450734140) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449747535) (lf 129753378816036) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587504)) (node (node (lf 10403094675) (lf 117659825012788) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 9127297032) (lf 62126769446953) (lf 62126769446953)) (node (lf 9298154428528259072156) (lf 140753327095916) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889361469)) (node (node (lf 18143888236565) (lf 9297969753449839362088) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1071933684510752780) (lf 12416622761) (lf 12416622761)) (lf 128108608643271) (lf 3178765)) (node (node (lf 10805813401) (lf 999897532694511624) (lf 10805813401) (lf 10805813401)) (node (lf 35738222010417) (lf 1044916484390387732) (lf 35738222010417) (lf 35738222010417)) (lf 139104127590605) (lf 3342675))) (node (node (node (lf 1188972292462395396) (lf 136352529596474) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128655344124066) (lf 15570108467) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 122057602613296) (lf 14430150867) (lf 14430150867)) (lf 2056403)) (node (node (lf 117110136283283) (lf 8855148809891132719132) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 1062924286098538504) (lf 12953460909) (lf 12953460909)) (node (lf 6376103969) (lf 1153043558988234832) (lf 6376103969) (lf 6376103969)) (lf 2089087)) (node (node (lf 51129237020685) (lf 1116988376642601004) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845856923) (lf 8560081961807954444302) (lf 16845856923) (lf 16845856923)) (lf 7047274537) (lf 3293461)) (node (node (lf 55528894341157) (lf 1044933529236733964) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 1044919782925107226) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69826438291503) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 107215269855296) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 98416625942554) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047012361) (lf 96767761055776) (lf 7047012361) (lf 7047012361)) (lf 62129856946281)) (node (node (lf 1171471) (lf 1144039662764933220) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 127555362160720) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1044957166320730172) (lf 1794139) (lf 1794139)) (lf 974951)) (node (node (lf 14429642887) (lf 6862999529118679597084) (lf 14429642887) (lf 14429642887)) (node (lf 101716973625493) (lf 8559982881516640485388) (lf 101716973625493) (lf 101716973625493)) (lf 15772459235) (lf 8658083905)) (node (node (lf 52229017165839) (lf 9298023806540972556346) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 1152999578523009038) (lf 68723570810909) (lf 68723570810909)) (lf 1117024664621449384) (lf 3211569))) (node (node (node (lf 2483101701) (lf 1080971124227833896) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678582308) (lf 1071955128611618852) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925327) (lf 1153009474127659040) (lf 1925327) (lf 1925327)) (lf 70926084153393)) (node (node (lf 11879587981) (lf 1080949682677350428) (lf 11879587981) (lf 11879587981)) (node (lf 16040452263) (lf 78074452492296) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 127558113624156) (lf 6241869853) (lf 6241869853)) (lf 17114833147)) (node (node (lf 85231410240267290920763402) (lf 7084324430306089467934) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564839) (lf 9395896332) (lf 1564839) (lf 1564839)) (lf 134705812644005) (lf 1157564759124410560)) (node (node (lf 7010483411371519295630) (lf 806222407751811080) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 990873288056471572) (lf 12953575599) (lf 12953575599)) (lf 68727060930605) (lf 3178813))) (node (node (node (lf 4764852231) (lf 1035935128356700206) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 13288128563) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 990882084149657636) (lf 5302181903) (lf 5302181903)) (lf 958563)) (node (node (lf 7748434236364146507923) (lf 14363033752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678124) (lf 9127460872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825364451359) (lf 8191345269503022563398) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768221)) (node (node (lf 15944730714125) (lf 9297996775047603634216) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 666610815545278478) (lf 12953526425) (lf 12953526425)) (lf 131407143526599) (lf 3293453)) (node (node (lf 864779649745649816) (lf 806225706555179020) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 8707908119275567382548) (lf 70922862469153) (lf 70922862469153)) (lf 9298240007368016167116) (lf 3457381))) (node (node (node (lf 11342651529) (lf 1035935129564659776) (lf 11342651529) (lf 11342651529)) (node (lf 59926672416805) (lf 15839158380) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 140749300564016) (lf 121510330785941) (lf 121510330785941)) (lf 1728691)) (node (node (lf 117110136316053) (lf 6641584557038233780252) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 78074720927756) (lf 132504104607913) (lf 132504104607913)) (node (lf 8657821777) (lf 1153052355081388112) (lf 8657821777) (lf 8657821777)) (lf 141304358985951)) (node (node (lf 88521223397517) (lf 7084387488397454164012) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026781) (lf 108861181181966) (lf 35738222026781) (lf 35738222026781)) (lf 7584161833) (lf 3277083)) (node (node (lf 88255274414894044026257412) (lf 12013649934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 122056126218266) (lf 1630403) (lf 1630403)) (lf 110621361578709332567638062) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 16644595864) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1044933530176258074) (lf 15503532199) (lf 15503532199)) (node (lf 860169) (lf 108862389141536) (lf 860169) (lf 860169)) (lf 70926084202601)) (node (node (lf 11745222791) (lf 1144040762276560998) (lf 11745222791) (lf 11745222791)) (node (lf 61026184060967) (lf 129750358917200) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107586587) (lf 122059079008326) (lf 6107586587) (lf 6107586587)) (lf 2023639)) (node (node (lf 88520954929289) (lf 8855247889082935050268) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098979476296319140) (lf 90169349013516) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1876069) (lf 8657969217)) (node (node (lf 88521357615255) (lf 1135043458425126976) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 7305604288900155785236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15906726115) (lf 3375413))) (node (node (node (lf 9463472261) (lf 1134999473395925003) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 891811144321777712) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173398220994) (lf 8707655926492527198244) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 132507192107185)) (node (node (lf 96767761825932) (lf 774711505085366312) (lf 96767761825932) (lf 96767761825932)) (node (lf 131404458745999) (lf 84671522357256) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510733455517) (lf 127558247841886) (lf 121510733455517) (lf 121510733455517)) (lf 17114816747)) (node (node (lf 102815008792731) (lf 8855464062964560855070) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 129751768203276) (lf 2023591) (lf 2023591)) (lf 1099005867797004452) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 98415417982984) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 122055723565076) (lf 12819325087) (lf 12819325087)) (lf 13429788191944845590572) (lf 3350935))) (node (node (node (lf 13355786375) (lf 878307492533633076) (lf 13355786375) (lf 13355786375)) (node (lf 11745468579) (lf 655411) (lf 11745468579) (lf 11745468579)) (node (lf 14966972615) (lf 1153011673150914596) (lf 14966972615) (lf 14966972615)) (lf 2007267)) (node (node (lf 1243022086335799314) (lf 131955757875312) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 11879702697) (lf 129751499767816) (lf 11879702697) (lf 11879702697)) (node (lf 1144036915530088654) (lf 999920069864292432) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 141304224653533)) (node (node (lf 51129237069837) (lf 9371810772940340330536) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 8707556835206096961550) (lf 16711622809) (lf 16711622809)) (lf 9076843046387410583718) (lf 3244303)) (node (node (lf 15235063971) (lf 12013633548) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 7305649328194964455450) (lf 141300197744801) (lf 141300197744801)) (lf 9298226494919463764140) (lf 3457383))) (node (node (node (lf 221195) (lf 1135014321366990912) (lf 221195) (lf 221195)) (node (lf 33538124849165) (lf 17181335680) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 1062946276331094064) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852564533)) (node (node (lf 7822230220957885309074) (lf 1116985077033926684) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 6051198665889813790732) (lf 434227) (lf 434227)) (lf 1056861) (lf 140204578824415)) (node (node (lf 121506572230797) (lf 9298023798844391161900) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 127552879132686) (lf 68723570860085) (lf 68723570860085)) (lf 136905372803303) (lf 3244321)) (node (node (lf 125906229436579) (lf 1044933529370951694) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 8560181047596826542106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192058031) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 891811142442729492) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 1062934181703188506) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9372026984762366017742)) (node (node (lf 9887652997285959254020) (lf 138552693776508) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686285) (lf 1153030368271532102) (lf 11879686285) (lf 11879686285)) (node (lf 118211661586583) (lf 14764703804) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 10268893331) (lf 7084324429206577840156) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 8117234002149041668108) (lf 1466531) (lf 1466531)) (lf 1056849) (lf 9408965512754617893054)) (node (node (lf 720662262378037388) (lf 7084387492795500675124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738221977629) (lf 8560181040999756775438) (lf 35738221977629) (lf 35738221977629)) (lf 136904835899561) (lf 3309861))) (node (node (node (lf 1335443) (lf 136352529350684) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 10738393120) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063621130) (lf 129753110380576) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 70926084186217)) (node (node (lf 10805698701) (lf 139654621323390) (lf 10805698701) (lf 10805698701)) (node (lf 11879702695) (lf 135805658841168) (lf 11879702695) (lf 11879702695)) (node (lf 14967070931) (lf 14764703824) (lf 14967070931) (lf 14967070931)) (lf 1153058410315284664)) (node (node (lf 720660063086346376) (lf 9298023790048298139676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564857) (lf 792710505600253964) (lf 1564857) (lf 1564857)) (lf 13134604255219359170596) (lf 141304358969537)) (node (node (lf 122606352326799) (lf 1117024664284954724) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 720657309608706068) (lf 4362592287) (lf 4362592287)) (lf 1958123) (lf 3408183))) (node (node (node (lf 11074183301) (lf 878307491996762156) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 2023484) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 120957285662756) (lf 1695823) (lf 1695823)) (lf 132507057856689)) (node (node (lf 1812127763) (lf 1080958478770372652) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 8191093033839028895752) (lf 62125695688745) (lf 62125695688745)) (node (lf 995415378645057692) (lf 130857453863016) (lf 995415378645057692) (lf 995415378645057692)) (lf 2072701)) (node (node (lf 981886983818403986) (lf 6862999535715749363752) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 999876089399083020) (lf 3825639465) (lf 3825639465)) (lf 108203214782563847118798886) (lf 3227913)) (node (node (lf 10805829789) (lf 98415418146824) (lf 10805829789) (lf 10805829789)) (node (lf 9371810785588751483038) (lf 8560181044298291658772) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104396091597) (lf 3227975))) (node (node (node (lf 13356032135) (lf 1135014320561684532) (lf 13356032135) (lf 13356032135)) (node (lf 128654538801314) (lf 14764925020) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714383) (lf 108863462883376) (lf 16040714383) (lf 16040714383)) (lf 2023635)) (node (node (lf 117108257235091) (lf 6641539521041959993372) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 990866690986868744) (lf 106114751766697) (lf 106114751766697)) (node (lf 9371950412022486253726) (lf 1044957166320730192) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153060609606910172)) (node (node (lf 51129505521677) (lf 1135043456814514216) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 96766553096206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 57731273498665) (lf 3195157)) (node (node (lf 55528357437477) (lf 76973800554508) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194036617376) (lf 8707655920994969059354) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129856897071) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 1044933529773604884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436399625) (lf 8707908122574102265882) (lf 5436399625) (lf 5436399625)) (lf 9372026984762097385646)) (node (node (lf 13758603405) (lf 1080989267981631588) (lf 13758603405) (lf 13758603405)) (node (lf 15906218125) (lf 122057803939920) (lf 15906218125) (lf 15906218125)) (node (lf 1108003719927611542) (lf 17180917820) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547829)) (node (node (lf 14429642899) (lf 8855211860285916020764) (lf 14429642899) (lf 14429642899)) (node (lf 64325524299813) (lf 84671790792716) (lf 64325524299813) (lf 64325524299813)) (lf 1859683) (lf 70927023841345)) (node (node (lf 1302559) (lf 9298023803242437673012) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 1044913185855504398) (lf 68723839311901) (lf 68723839311901)) (lf 1080992019110461608) (lf 3359023))) (node (node (node (lf 1089541) (lf 878307491728326696) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 16577232932) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925325) (lf 999887084515360800) (lf 1925325) (lf 1925325)) (lf 70926084186161)) (node (node (lf 11879587983) (lf 810733705034629148) (lf 11879587983) (lf 11879587983)) (node (lf 105015240155279) (lf 1062971569863491678) (lf 105015240155279) (lf 105015240155279)) (node (lf 16846119067) (lf 15972810832) (lf 16846119067) (lf 16846119067)) (lf 8389615675)) (node (node (lf 828750302635262088) (lf 9372026939125384740892) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564851) (lf 990868890009960460) (lf 1564851) (lf 1564851)) (lf 130307497681061) (lf 141304224686273)) (node (node (lf 122606218076303) (lf 1144050660901109872) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 8560081965106489327636) (lf 8523341871) (lf 8523341871)) (lf 68726792478821) (lf 3359035))) (node (node (node (lf 4764803079) (lf 136352529481772) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289417) (lf 127555362160700) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465167) (lf 130852890460196) (lf 5436465167) (lf 5436465167)) (lf 1153054011731837104)) (node (node (lf 14161191059) (lf 1026922979823222842) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 74772159889416) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1135028616360984732) (lf 140753461313646) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 68726792364093)) (node (node (lf 18143888236557) (lf 9371756729744811786280) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 1152998479011381260) (lf 12416622745) (lf 12416622745)) (lf 131407277777095) (lf 3195149)) (node (node (lf 106113677893785) (lf 1044933528968298504) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221944865) (lf 1062930883168305172) (lf 35738221944865) (lf 35738221944865)) (lf 139104127590573) (lf 3277149))) (node (node (node (lf 10268778631) (lf 1144021520219095098) (lf 10268778631) (lf 10268778631)) (node (lf 1417261) (lf 15570722920) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 127555160834096) (lf 14698602707) (lf 14698602707)) (lf 2056371)) (node (node (lf 117108525703317) (lf 1116979579475705884) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 1071931485487497224) (lf 132504104607917) (lf 132504104607917)) (node (lf 778321) (lf 1062977062656868432) (lf 778321) (lf 778321)) (lf 70927023726687)) (node (node (lf 51131384569877) (lf 6862999537914772619308) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 8707655914397899292686) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7584161893) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 1071955127001006092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027619828400288) (lf 108861986488346) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 110621361578709332567834702) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362894488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 891811142845382682) (lf 3154452519) (lf 3154452519)) (node (lf 860241) (lf 792721500716531744) (lf 860241) (lf 860241)) (lf 70926084202605)) (node (node (lf 9961593097067773902854) (lf 1080990367493259366) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 135805256138832) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376104027) (lf 1062977062656868412) (lf 6376104027) (lf 6376104027)) (lf 2040055)) (node (node (lf 7895918115861830975622) (lf 7084360458003596869660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 87970325725196) (lf 134702591025317) (lf 134702591025317)) (lf 15369789603) (lf 8658067569)) (node (node (lf 52228882915343) (lf 8855464078357723643962) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570745373) (lf 8707908115977032499214) (lf 68723570745373) (lf 68723570745373)) (lf 1925227) (lf 3260721))) (node (node (node (lf 1409392645) (lf 136350716461067) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826474012186542088) (lf 135801497681968) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794243) (lf 792723698397610020) (lf 1794243) (lf 1794243)) (lf 62129454063665)) (node (node (lf 11879587977) (lf 136349912072220) (lf 11879587977) (lf 11879587977)) (node (lf 12819226767) (lf 639585919246123016) (lf 12819226767) (lf 12819226767)) (node (lf 8389369885) (lf 129757136912476) (lf 8389369885) (lf 8389369885)) (lf 16980599019)) (node (node (lf 85232590831888008332066826) (lf 8855247890182446678046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 120955675049996) (lf 1564823) (lf 1564823)) (lf 134706081079461) (lf 1157564759124345024)) (node (node (lf 8191075032088930599054) (lf 806225706286743560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 108861583835156) (lf 12953575583) (lf 12953575583)) (lf 68726792429613) (lf 3277117))) (node (node (node (lf 9597689991) (lf 1080971124630487086) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 13289021510) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449862223) (lf 999889283538616356) (lf 7449862223) (lf 7449862223)) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 131955623657584) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333661736) (lf 120955406614536) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 140202699612375) (lf 8560289158177139441734) (lf 140202699612375) (lf 140202699612375)) (lf 139105067180253)) (node (node (lf 33537051025429) (lf 9371783751342576058408) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 84671925010446) (lf 16711688377) (lf 16711688377)) (lf 131407143297191) (lf 3326221)) (node (node (lf 1335331) (lf 666609718650896396) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241696) (lf 87971265249306) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9298240007368016167084) (lf 3539301))) (node (node (node (lf 756688309476966532) (lf 1080969471201927232) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538393350157) (lf 16577822828) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206549) (lf 8707755012281399296048) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056518695862450)) (node (node (lf 117110136348821) (lf 6862945485923151052828) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174817457) (lf 639588118269378572) (lf 16174817457) (lf 16174817457)) (node (lf 6376005665) (lf 9445732885811436437596) (lf 6376005665) (lf 6376005665)) (lf 141304358887647)) (node (node (lf 121506840682651) (lf 9297996777246626889772) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311931) (lf 9530114062) (lf 68723839311931) (lf 68723839311931)) (lf 132506789404901) (lf 3440927)) (node (node (lf 88255274414894044227608580) (lf 891811142040076302) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1728707) (lf 127553684439066) (lf 1728707) (lf 1728707)) (lf 110621361578709332299202606) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 138551552573564) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 1044919783932100634) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 10738073632) (lf 745551) (lf 745551)) (lf 62129856913457)) (node (node (lf 13892837519) (lf 136355549569136) (lf 13892837519) (lf 13892837519)) (node (lf 61027123601455) (lf 135805524607056) (lf 61027123601455) (lf 61027123601455)) (node (lf 14967087323) (lf 127556637229126) (lf 14967087323) (lf 14967087323)) (lf 141303956283625)) (node (node (lf 88520954912905) (lf 7084387479601361141788) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476296319124) (lf 738667310071709708) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 59930162520101) (lf 141304359002361)) (node (node (lf 88521357615247) (lf 1144050657679884352) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714816837451367415836) (lf 693635711844433940) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16846266603) (lf 3391797))) (node (node (node (lf 10000343173) (lf 1134999473396146216) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 98418102501424) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611405) (lf 11006345252) (lf 15906611405) (lf 15906611405)) (lf 141303419363561)) (node (node (lf 96767761825928) (lf 136350717378600) (lf 96767761825928) (lf 96767761825928)) (node (lf 8781505959783715618958) (lf 693629114774667272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103053766813) (lf 129757271130206) (lf 139103053766813) (lf 139103053766813)) (lf 17114816731)) (node (node (lf 120407060603027) (lf 9298239963929923944478) (lf 120407060603027) (lf 120407060603027)) (node (lf 2023575) (lf 130851279847436) (lf 2023575) (lf 2023575)) (lf 1099008066820260004) (lf 3195139)) (node (node (lf 1318945) (lf 9127223304) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 127553281785876) (lf 17114325179) (lf 17114325179)) (lf 13429788193594314358828) (lf 3375425))) (node (node (node (lf 10134610055) (lf 116561320247348) (lf 10134610055) (lf 10134610055)) (node (lf 12550791341) (lf 1466448) (lf 12550791341) (lf 12550791341)) (node (lf 16040714439) (lf 8560289139485441769508) (lf 16040714439) (lf 16040714439)) (lf 2007251)) (node (node (lf 1243022085866012676) (lf 16644751512) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 132503030849705) (lf 130851011411976) (lf 132503030849705) (lf 132503030849705)) (node (lf 1004422578034032798) (lf 1044956066809086032) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 139104664527069)) (node (node (lf 51131384569883) (lf 8855464068462118993960) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 87970459942926) (lf 1531963) (lf 1531963)) (lf 9076870067985174806694) (lf 3260687)) (node (node (lf 1368227) (lf 16577036300) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 738675006653104154) (lf 106115288670369) (lf 106115288670369)) (lf 9298240007367613317292) (lf 3539303))) (node (node (node (lf 1155085) (lf 1144021520621748288) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 108863664291910) (lf 59927477723173) (lf 59927477723173)) (node (lf 134154714497172) (lf 8560289146082511536176) (lf 134154714497172) (lf 134154714497172)) (lf 16980582645)) (node (node (lf 7822230218758660702340) (lf 9297915703657241051164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 6493920523659648335884) (lf 483379) (lf 483379)) (lf 761889) (lf 140203773386943)) (node (node (lf 88521223348365) (lf 9298239971626505338924) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 129751902421006) (lf 33539064438813) (lf 33539064438813)) (lf 132506789404841) (lf 3277089)) (node (node (lf 95119098552453) (lf 1062947927880466446) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 8707755000186771390490) (lf 127008023044231) (lf 127008023044231)) (lf 140203907735759) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 98416223453204) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 1071941381092147226) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762366017710)) (node (node (lf 10537246853) (lf 139652205404286) (lf 10537246853) (lf 10537246853)) (node (lf 15906250925) (lf 120958292295760) (lf 15906250925) (lf 15906250925)) (node (lf 122609976533143) (lf 14898937916) (lf 122609976533143) (lf 122609976533143)) (lf 16980549845)) (node (node (lf 10268893319) (lf 954857689471877148) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 8559955859918876213260) (lf 1466515) (lf 1466515)) (lf 663585) (lf 2105473)) (node (node (lf 990879889489084564) (lf 8412553066105004310580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311925) (lf 8707754993589701623822) (lf 68723839311925) (lf 68723839311925)) (lf 136905372803241) (lf 3375401))) (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 98417028759584) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695949) (lf 130852622024736) (lf 1695949) (lf 1695949)) (lf 62129722695761)) (node (node (lf 11879440525) (lf 1144052856904466556) (lf 11879440525) (lf 11879440525)) (node (lf 12819243183) (lf 140749501890640) (lf 12819243183) (lf 12819243183)) (node (lf 16846151899) (lf 14898937936) (lf 16846151899) (lf 16846151899)) (lf 1121531563521933496)) (node (node (lf 828750302635278484) (lf 1080981568782991388) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515687) (lf 8191147079233580695564) (lf 1515687) (lf 1515687)) (lf 13134604257418583777316) (lf 141304358904001)) (node (node (lf 122608365609119) (lf 9298240002412830916708) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 90169885884436) (lf 8523358271) (lf 8523358271)) (lf 1925347) (lf 3424567))) (node (node (node (lf 738671712145571973) (lf 1026927928967725100) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128105521160357) (lf 135802974158908) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 122056797306916) (lf 5436465223) (lf 5436465223)) (lf 141303419347121)) (node (node (lf 5570256915) (lf 136350985814060) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 96766150443016) (lf 35737416605737) (lf 35737416605737)) (node (lf 1135028616763703452) (lf 140753058660456) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889492573)) (node (node (lf 981886983952621714) (lf 7084360464600666636328) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 1044912086343876620) (lf 4362543145) (lf 4362543145)) (lf 108203214755541699262988326) (lf 3260681)) (node (node (lf 10805829785) (lf 135798813491208) (lf 10805829785) (lf 10805829785)) (node (lf 1581121) (lf 990873288056635412) (lf 1581121) (lf 1581121)) (lf 139104396091565) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 1144021519816441908) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344124076) (lf 14898937907) (lf 128655344124076) (lf 128655344124076)) (node (lf 663631) (lf 11811815472) (lf 663631) (lf 663631)) (lf 2023603)) (node (node (lf 99516339626131) (lf 6862900449926877265948) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686313) (lf 999873890375827464) (lf 11879686313) (lf 11879686313)) (node (lf 778333) (lf 1062971565098647632) (lf 778333) (lf 778333)) (lf 1139548161054703836)) (node (node (lf 51131384602653) (lf 1144050656069271592) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325083) (lf 7305703364793423233038) (lf 12819325083) (lf 12819325083)) (lf 7584161895) (lf 3227925)) (node (node (lf 55528894308389) (lf 990890333708189708) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119024) (lf 10335256602) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 69826572574767) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 107213659242536) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 1062947928283119636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 860231) (lf 90170691190816) (lf 860231) (lf 860231)) (lf 9372022478413690945710)) (node (node (lf 13758734477) (lf 136354744262756) (lf 13758734477) (lf 13758734477)) (node (lf 97318390243469) (lf 122053777408080) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553853078) (lf 999907975236206652) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443416757)) (node (node (lf 10671546503) (lf 9297933718055750565916) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 693631313797922828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6913040483) (lf 8658083953)) (node (node (lf 18144022454287) (lf 8855464075059188760628) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 1062927584633421838) (lf 33538661785629) (lf 33538661785629)) (lf 1117020816129425576) (lf 3440943))) (node (node (node (lf 872488965) (lf 1026927928699289640) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 98417297195044) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695939) (lf 1062937480238071840) (lf 1695939) (lf 1695939)) (lf 62129722499121)) (node (node (lf 10805682313) (lf 116558702772252) (lf 10805682313) (lf 10805682313)) (node (lf 131404458762415) (lf 76974940848136) (lf 131404458762415) (lf 131404458762415)) (node (lf 9224371956933029675162) (lf 17180917840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523833435)) (node (node (lf 32437673631771) (lf 1135043456009207836) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466535) (lf 1044912086343712780) (lf 1466535) (lf 1466535)) (lf 134706081112293) (lf 141303956250817)) (node (node (lf 122606218043535) (lf 1144052860461236348) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8707655917696434176020) (lf 8523341855) (lf 8523341855)) (lf 68727060930661) (lf 3391803))) (node (node (node (lf 1543626759) (lf 1135014320024813612) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 129754385449020) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 140748495257636) (lf 6375989319) (lf 6375989319)) (lf 1153054011731804336)) (node (node (lf 10403111059) (lf 136351925338170) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191848) (lf 999873890375663624) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1826911) (lf 990900775847329862) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700)) (node (node (lf 33537319477275) (lf 7084387486198430908456) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 8560289126291302236172) (lf 16711622837) (lf 16711622837)) (lf 131407277777063) (lf 3244301)) (node (node (lf 12953329821) (lf 1071955126732570632) (lf 12953329821) (lf 12953329821)) (node (lf 70922862567473) (lf 1071938082557263892) (lf 70922862567473) (lf 70922862567473)) (lf 130307497500845) (lf 3318163))) (node (node (node (lf 11342520455) (lf 116561320345664) (lf 11342520455) (lf 11342520455)) (node (lf 33538393350181) (lf 15570231400) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 129754184122416) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 99516071190661) (lf 9297870667660967264284) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 1152996279988125704) (lf 16174686381) (lf 16174686381)) (node (lf 1056863) (lf 1071986461069115472) (lf 1056863) (lf 1056863)) (lf 115457138711704186634616894)) (node (node (lf 51131384569869) (lf 7084360466799689891884) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 9529950222) (lf 35738222026805) (lf 35738222026805)) (lf 62129454227497) (lf 3195163)) (node (node (lf 88255274414894044227608610) (lf 806225706689396750) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 10335420442) (lf 581699) (lf 581699)) (lf 110621361578709332567834670) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 125357413040228) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 1112497969947000858) (lf 6912548903) (lf 6912548903)) (node (lf 663561) (lf 10737909792) (lf 663561) (lf 663561)) (lf 62129856946257)) (node (node (lf 9961593105863866925062) (lf 136354878480486) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062946280693858444) (lf 129749620490291) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241869851) (lf 13288210502) (lf 6241869851) (lf 6241869851)) (lf 2089207)) (node (node (lf 88520954929301) (lf 954862087518453788) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702322458773) (lf 720652911562194956) (lf 134702322458773) (lf 134702322458773)) (lf 15504007331) (lf 70926889525313)) (node (node (lf 52228882882575) (lf 1117024661869035584) (lf 52228882882575) (lf 52228882882575)) (node (lf 95507501207548606221221916) (lf 693635710502256660) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7449976939) (lf 3309873))) (node (node (node (lf 2483134469) (lf 136350716682280) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824421) (lf 12013928496) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 96768029491236) (lf 1925315) (lf 1925315)) (lf 132507192107241)) (node (node (lf 87970460827784) (lf 1026907586660433950) (lf 87970460827784) (lf 87970460827784)) (node (lf 16040583343) (lf 81372987424776) (lf 16040583343) (lf 16040583343)) (node (lf 1567320846287716380) (lf 130856648556636) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 16980599003)) (node (node (lf 85232590957989897477251082) (lf 8855274911780210950174) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 122055186694156) (lf 2023615) (lf 2023615)) (lf 1099008067021611234) (lf 1157564758855909568)) (node (node (lf 8191210140627843104910) (lf 806229004821676040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 9932767252) (lf 17114341567) (lf 17114341567)) (lf 13429734148749317144620) (lf 3309885))) (node (node (node (lf 10134560903) (lf 136352529498158) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 13288529990) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989263) (lf 1062939679261327396) (lf 6375989263) (lf 6375989263)) (lf 2023669)) (node (node (lf 10182836931262867980292) (lf 16644735128) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 122054918258696) (lf 11879702701) (lf 11879702701)) (node (lf 122610245099679) (lf 8707863110767084290118) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719085)) (node (node (lf 51129237069845) (lf 1116998271978962984) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 693632413309550606) (lf 12416524441) (lf 12416524441)) (lf 9076870068535266394310) (lf 3162383)) (node (node (lf 11208532131) (lf 806229005090111500) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 720660608143589402) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8855504637150434525356) (lf 3359079))) (node (node (node (lf 106507) (lf 1080971125838446656) (lf 106507) (lf 106507)) (node (lf 59927477755949) (lf 15973376110) (lf 59927477755949) (lf 59927477755949)) (node (lf 134155184283858) (lf 999895880608383024) (lf 134155184283858) (lf 134155184283858)) (lf 8389566565)) (node (node (lf 6641530511650192507012) (lf 7084306414808068325404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320616) (lf 8559928838321111941132) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8657821729) (lf 8707908159957497610334) (lf 8657821729) (lf 8657821729)) (lf 141304358887615)) (node (node (lf 86322065875085) (lf 8855301941074556616748) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504365) (lf 120955809267726) (lf 33539064504365) (lf 33539064504365)) (lf 136904835916005) (lf 3178785)) (node (node (lf 95119098552483) (lf 98415820800014) (lf 95119098552483) (lf 95119098552483)) (node (lf 1859779) (lf 129752707727386) (lf 1859779) (lf 1859779)) (lf 140203907735787) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 878307490923020316) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1062947928685772826) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 120957017227296) (lf 876623) (lf 876623)) (lf 70926084202577)) (node (node (lf 13892968591) (lf 1135039060579942512) (lf 13892968591) (lf 13892968591)) (node (lf 61026184060943) (lf 130849266335795) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832853203) (lf 129755660517446) (lf 14832853203) (lf 14832853203)) (lf 141303956185273)) (node (node (lf 101715631349909) (lf 8855274910680699322396) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098977826827436180) (lf 8707601870102859120652) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 59930430971941) (lf 141304359002353)) (node (node (lf 105014166282395) (lf 131955758366832) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 8117261028144852451348) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1941739) (lf 3473717))) (node (node (node (lf 11074084997) (lf 1135014319756378152) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 1112511165563125808) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738445) (lf 1062939679261163556) (lf 14832738445) (lf 14832738445)) (lf 132507192074417)) (node (node (lf 96767761809544) (lf 810742501127651372) (lf 96767761809544) (lf 96767761809544)) (node (lf 1450033) (lf 8559982879317617229832) (lf 1450033) (lf 1450033)) (node (lf 139103053717709) (lf 130856782774366) (lf 139103053717709) (lf 139103053717709)) (lf 17114816699)) (node (node (lf 120409073901723) (lf 6641602578033813061672) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 140746884644876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1099008067021611172) (lf 3547567)) (node (node (lf 2214846493) (lf 12013600776) (lf 2214846493) (lf 2214846493)) (node (lf 12819226783) (lf 129752305074196) (lf 12819226783) (lf 12819226783)) (lf 139104396091621) (lf 3408193))) (node (node (node (lf 11208351879) (lf 1035935128759353396) (lf 11208351879) (lf 11208351879)) (node (lf 12550774947) (lf 974928) (lf 12550774947) (lf 12550774947)) (node (lf 13893165199) (lf 11811651632) (lf 13893165199) (lf 13893165199)) (lf 2007219)) (node (node (lf 10182836931262867980292) (lf 1080989265095950436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 140746616209416) (lf 12953460911) (lf 12953460911)) (node (lf 1144036915530088606) (lf 1062970465587003472) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445872513900345131228)) (node (node (lf 18143888187405) (lf 1117018063188557864) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638710399003) (lf 720654011073822734) (lf 34638710399003) (lf 34638710399003)) (lf 1908841) (lf 3293455)) (node (node (lf 1859747) (lf 891811141905858572) (lf 1859747) (lf 1859747)) (node (lf 141300197695665) (lf 96767358402586) (lf 141300197695665) (lf 141300197695665)) (lf 1957999) (lf 3178861))) (node (node (node (lf 1206980094170578948) (lf 14363033795) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 135802974240838) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 8707863098672456384560) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114405)) (node (node (lf 7822230220957683957892) (lf 6420241642551826022428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 666609714691473420) (lf 417811) (lf 417811)) (lf 8657805393) (lf 9445881521099734106302)) (node (node (lf 121506840682645) (lf 9372026947921477763116) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 130851414065166) (lf 68723570860077) (lf 68723570860077)) (lf 136904835915945) (lf 3195173)) (node (node (lf 125905692598437) (lf 806234503185203220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442498) (lf 990876586591518746) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 140203907735727) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 990890334245060628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 663623) (lf 1153006175592775706) (lf 663623) (lf 663623)) (lf 8855513644349823500462)) (node (node (lf 11610988677) (lf 131955758227568) (lf 11610988677) (lf 11610988677)) (node (lf 11611185293) (lf 135804450734160) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951430) (lf 15570108476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549813)) (node (node (lf 14429659287) (lf 963864888726618140) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 6493947545257412608012) (lf 1482805) (lf 1482805)) (lf 1056801) (lf 70927023841393)) (node (node (lf 990878240020267148) (lf 9297996781644673400884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738221912093) (lf 990869989521752078) (lf 35738221912093) (lf 35738221912093)) (lf 1117024664621465828) (lf 3457321))) (node (node (node (lf 1597603) (lf 1144021518205829148) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 135800424103968) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 140748226822176) (lf 1679555) (lf 1679555)) (lf 62129722695729)) (node (node (lf 10805698697) (lf 756690509506084892) (lf 10805698697) (lf 10805698697)) (node (lf 11879702671) (lf 1071977669606621276) (lf 11879702671) (lf 11879702671)) (node (lf 14967070875) (lf 15570108496) (lf 14967070875) (lf 14967070875)) (lf 1153058410315186360)) (node (node (lf 828746454143238280) (lf 1144031963566293020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515671) (lf 8707655913298387664908) (lf 1515671) (lf 1515671)) (lf 130307766132963) (lf 141304224751857)) (node (node (lf 87421577519247) (lf 1117024664419172454) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 96766955749396) (lf 4228341807) (lf 4228341807)) (lf 2056427) (lf 3473719))) (node (node (node (lf 1105927) (lf 1035935128222482476) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 120958292295740) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 127554355527716) (lf 6376005711) (lf 6376005711)) (lf 141303419314353)) (node (node (lf 10134659219) (lf 1080959578282000430) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 792708306576998408) (lf 62125695672361) (lf 62125695672361)) (node (lf 1135028616763637916) (lf 130857722298476) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 70926889492541)) (node (node (lf 1286173) (lf 1116991674909098024) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1062926485121794060) (lf 12953526453) (lf 12953526453)) (lf 131407277777123) (lf 3293449)) (node (node (lf 12953329823) (lf 990890333439754248) (lf 12953329823) (lf 12953329823)) (node (lf 35738356260913) (lf 999880487445594132) (lf 35738356260913) (lf 35738356260913)) (lf 132507057627309) (lf 3195211))) (node (node (node (lf 1122313) (lf 878307492936286266) (lf 1122313) (lf 1122313)) (node (lf 128655344107682) (lf 16577708126) (lf 128655344107682) (lf 128655344107682)) (node (lf 1522266157645053970) (lf 120958090969136) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 2056419)) (node (node (lf 117108525670547) (lf 963857192145109020) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 1044909887320621064) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376104017) (lf 1071978764487606352) (lf 6376104017) (lf 6376104017)) (lf 1153060609204256988)) (node (node (lf 33537050976269) (lf 9372080988917983051816) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610971) (lf 792711605111881742) (lf 138001528610971) (lf 138001528610971)) (lf 62129454243881) (lf 3277077)) (node (node (lf 55528088969221) (lf 999897532962947084) (lf 55528088969221) (lf 55528088969221)) (node (lf 1153027620231053472) (lf 990876586591354906) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 69826438324271) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 107214061895726) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1112485875318915098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581641) (lf 738678305187987488) (lf 581641) (lf 581641)) (lf 1974385)) (node (node (lf 918828892453707908) (lf 1135032463510175844) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 135804584968272) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798001593970114710) (lf 1044943972181000252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 14429708439) (lf 9371720694350722990108) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 8117261023746805940236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 15504023779) (lf 70927023743041)) (node (node (lf 52229017165851) (lf 9298185932829023305780) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 1071934784022380558) (lf 68723570810925) (lf 68723570810925)) (lf 1117024664621465768) (lf 3178801))) (node (node (node (lf 1409359877) (lf 1035935127954047016) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 990890335318802468) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794255) (lf 1071944679627030560) (lf 1794255) (lf 1794255)) (lf 70926084153425)) (node (node (lf 11879424137) (lf 1026906487148806172) (lf 11879424137) (lf 11879424137)) (node (lf 11745419407) (lf 630578719991365640) (lf 11745419407) (lf 11745419407)) (node (lf 1810525) (lf 122060555403356) (lf 1810525) (lf 1810525)) (lf 8523833403)) (node (node (lf 50031738724379) (lf 6346436652957855711262) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466519) (lf 108861046964236) (lf 1466519) (lf 1466519)) (lf 130307766132901) (lf 1157564759124410608)) (node (node (lf 122608365592719) (lf 806221308240166920) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 9932603412) (lf 12953575611) (lf 12953575611)) (lf 62129722662957) (lf 3522875))) (node (node (node (lf 2617368583) (lf 878307492130979886) (lf 2617368583) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 130853897093180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731143) (lf 8191246171619522560036) (lf 7449731143) (lf 7449731143)) (lf 1153054011597586608)) (node (node (lf 14161240211) (lf 1135009370880311354) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126824) (lf 108860778528776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8523603999) (lf 999907975236288582) (lf 8523603999) (lf 8523603999)) (lf 141304224768237)) (node (node (lf 51129505521691) (lf 1116994973444030504) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 81373390077966) (lf 12953526441) (lf 12953526441)) (lf 128108608413863) (lf 3260685)) (node (node (lf 12953329817) (lf 806222408020246540) (lf 12953329817) (lf 12953329817)) (node (lf 70922862567457) (lf 1153002877057892372) (lf 70922862567457) (lf 70922862567457)) (lf 139104127393965) (lf 3391845))) (node (node (node (lf 92919001325703) (lf 1026927930309902400) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 16577790056) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 130853695766576) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 117108257235077) (lf 6346436651858344083484) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460905) (lf 6493893502061884063756) (lf 12953460905) (lf 12953460905)) (node (lf 778273) (lf 1153051255569743952) (lf 778273) (lf 778273)) (lf 141304358985967)) (node (node (lf 88521223397525) (lf 9297969755648862617644) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026797) (lf 78070694772750) (lf 35738222026797) (lf 35738222026797)) (lf 7047258153) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 1112485874513608718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 120956614574106) (lf 680003) (lf 680003)) (lf 110620845065368920025317422) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 131954482806896) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 98416626106394) (lf 11745435815) (lf 11745435815)) (node (lf 7047094281) (lf 999887084515196960) (lf 7047094281) (lf 7047094281)) (lf 62129856946225)) (node (node (lf 9961593105864873598986) (lf 1135033563021803622) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 129754385449040) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 120959567364166) (lf 6376087579) (lf 6376087579)) (lf 2023655)) (node (node (lf 84122774184073) (lf 963869286773194780) (lf 84122774184073) (lf 84122774184073)) (node (lf 828761849185206420) (lf 738667308729532428) (lf 828761849185206420) (lf 828761849185206420)) (lf 8634112179769926238370) (lf 8658067521)) (node (node (lf 86441664369572614550765582) (lf 9298239982621621616704) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899919687724) (lf 84672327663636) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16040960235) (lf 3326257))) (node (node (node (lf 2483200005) (lf 136352529449000) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 16577331248) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 792723699739787300) (lf 1925339) (lf 1925339)) (lf 141303419363565)) (node (node (lf 96766553849992) (lf 1134993977717522462) (lf 96766553849992) (lf 96766553849992)) (node (lf 16040452239) (lf 666607517010395144) (lf 16040452239) (lf 16040452239)) (node (lf 139103053766869) (lf 140752253354076) (lf 139103053766869) (lf 139103053766869)) (lf 16980598971)) (node (node (lf 85232590957988797898440714) (lf 8855301933377975222302) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 127552744914956) (lf 1368215) (lf 1368215)) (lf 1062977070778040484) (lf 1157563659344281792)) (node (node (lf 8191210140627843072142) (lf 806241099449761800) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 120956211920916) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314407980) (lf 3326269))) (node (node (node (lf 11208302727) (lf 1144021519413788718) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 16577511494) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449731087) (lf 1071946878650286116) (lf 7449731087) (lf 7449731087)) (lf 2056437)) (node (node (lf 1243008891726479364) (lf 125358688108644) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106114751783081) (lf 127552476479496) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202699612319) (lf 8781650087062056714310) (lf 140202699612319) (lf 140202699612319)) (lf 141304224719069)) (node (node (lf 33537051025421) (lf 9298023796645367906344) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 8559982882616152113166) (lf 16711622825) (lf 16711622825)) (lf 9076870068535266394278) (lf 3211535)) (node (node (lf 1351843) (lf 1112485874379390988) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 90170288537626) (lf 141300197744817) (lf 141300197744817)) (lf 9298240007368015970476) (lf 3408231))) (node (node (node (lf 122891) (lf 136352529645632) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 16577839214) (lf 59926672416781) (lf 59926672416781)) (node (lf 120960574963860) (lf 1044931877553176624) (lf 120960574963860) (lf 120960574963860)) (lf 8389566517)) (node (node (lf 7822122132367603810436) (lf 963862689703329820) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 5682263784414951669772) (lf 1466419) (lf 1466419)) (lf 761937) (lf 141304358756543)) (node (node (lf 121506572230805) (lf 1116998272247398444) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 122055320911886) (lf 33539064504349) (lf 33539064504349)) (lf 128108608659625) (lf 3211553)) (node (node (lf 125905424130211) (lf 135799216144398) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 891797393983979546) (lf 1630279) (lf 1630279)) (lf 140203907735783) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 1080949679992627228) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 10737836064) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 122056528871456) (lf 647179) (lf 647179)) (lf 70926084202545)) (node (node (lf 927837191354310790) (lf 1144046259834699888) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11142112670088899641358) (lf 130853897093200) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16846135515) (lf 130855172161606) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284712)) (node (node (lf 101715094446217) (lf 963875883843059740) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 792710504258076684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 107598678076773038304280612) (lf 141304359002305)) (node (node (lf 122606352326811) (lf 136355549724784) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 8559982885914686996500) (lf 4362592315) (lf 4362592315)) (lf 16040943843) (lf 3522869))) (node (node (node (lf 10000375941) (lf 1144021519011135528) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 1044933531652653104) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480269) (lf 108862657576996) (lf 15906480269) (lf 15906480269)) (lf 141303419363505)) (node (node (lf 1204243) (lf 864785696656195628) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 87970057289736) (lf 26941189365801) (lf 26941189365801)) (node (lf 139103053717661) (lf 140752387571806) (lf 139103053717661) (lf 139103053717661)) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 6862963506918730334248) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 891789697402585100) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3178761)) (node (node (lf 4362346527) (lf 16577003528) (lf 4362346527) (lf 4362346527)) (node (lf 17114325167) (lf 140747421515796) (lf 17114325167) (lf 17114325167)) (lf 132507057823949) (lf 3547567))) (node (node (node (lf 13355835527) (lf 1080971125033140276) (lf 13355835527) (lf 13355835527)) (node (lf 15772115117) (lf 2023504) (lf 15772115117) (lf 15772115117)) (node (lf 16040845519) (lf 1044931877553012784) (lf 16040845519) (lf 16040845519)) (lf 2056439)) (node (node (lf 1243022086335799300) (lf 136354878128230) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 132504104607919) (lf 891787498379329544) (lf 132504104607919) (lf 132504104607919)) (node (lf 1144036915530023070) (lf 1071977664975962192) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 1153060609606975724)) (node (node (lf 33537319477269) (lf 1117019162700202024) (lf 33537319477269) (lf 33537319477269)) (node (lf 67624059232283) (lf 90169483231246) (lf 67624059232283) (lf 67624059232283)) (lf 62129454243941) (lf 3326223)) (node (node (lf 1351717) (lf 1112497969007476748) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 792718202181648410) (lf 141300197695649) (lf 141300197695649)) (lf 62129856929839) (lf 3195245))) (node (node (node (lf 1206988890263601156) (lf 131955624009840) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 999907980940656710) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184283796) (lf 13288128572) (lf 134155184283796) (lf 134155184283796)) (lf 16712114389)) (node (node (lf 7822230220957885309060) (lf 6641602571436743295004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 81373255860236) (lf 1482931) (lf 1482931)) (lf 6241787937) (lf 9445881521099733975230)) (node (node (lf 121506840682637) (lf 1135043457082949676) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 140747018862606) (lf 68723570860061) (lf 68723570860061)) (lf 136905372803301) (lf 3227941)) (node (node (lf 125905424130181) (lf 98416223289364) (lf 125905424130181) (lf 125905424130181)) (node (lf 963883583311200390) (lf 999883785980477466) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507191861423) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p25118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ac6f68e5d031606ac31d8275088a107460d8bed194e0f2c6ee8d7d0ea216d43e687950ade0b4a72ec6f31cb9397e0d58dda9cbb1ccc397835307c606bc15c84df086e1822709c7331c26182272dc29705a135ce6f681ad1ae539664ba8295056e168c0eb82691bde18240d58d009caf1d043b1c7fb0ec5395619983e29ca70d6c1ca4d758d3235d2728c7f50ec9393e0198b2e9c9b075c1064e4b87ea169421c4e498b4e16943394e47856e37f2722c49b098d390e72084389ae7126c37984c109b21a646b94e418b42167c33947758ed61fe43ba81c09c7f068c6e14e3d84d2007c04f4e3b9b660cf434e87369c7310ac1068307072a0d6c1344e379bda1bcc2608d7509b138d6188833c9c6718ec3044e3181820352717c49b1bda2ec426f4e2d894a168421c4e2b894e0502714c1dd04d11bee37d84de88cb119464a4e278de61822712c67b0dc9381e0208e069c470fd43394e218b460a1c6a74e1f83ae098270ec1d7040d386e4a8836d129138661a883e29c2f0d3c1f24e15883e106c3ee87e30ff21f343b587510266000c0414d7f883e106c6bf4e13852e38461e282d09c1f01040eb8df09c1b0a1c1304e0b83563792704c7eb0f651d4e3dc87529bbb107c6ee4d7d883e106c0a58d7c9bf71bcc24d843d0302130c6fd84d89c0f0a1c0474e058c761bbc304477b8fd61dea701c79105a138063fc876b026a0adc1ad87738b4609a43b982649bff18ec6fec5a30c1137ee238848a9bf30d6c6fbc5a304d2009c21c4df5803e37826f9c5a3087137c614382069bdf027c02980bc9bdb126c6e14deb8936137a6f4c2b70b46353a37cc43d02fe126c26f84c3098e1be46f3c6850dbd379606486e69ba300b46e84de3857a02f26f0c39906b6377e2d182689bbb05840404ddb81923766253813e9baf02244bc4dd58bea192a6e9c02d00fd374620e8db889c71a6434a84e29b9f1a6434a84d89b9b075c0144dcb865a19bc2ab4dc9848601ca6d4c1a31b511dc63f587708ee7075c14a41978c7e1822080c135026e04043b981969b8f075c1344b138a0a2c4a6e2c4f7183b141460e4dc38de6137a6e0c059080136fe1158d349b7b10ac212863b0a96180a6ddc1d7041535f63ee87e30ff21f343b587511af936e66d6807e9b6f1b2c13f816d1b6b16dc68380809b670f641ef833c9b63109c6d7c305060600a26d6cd070b6d34ce016822f1a6536ae2a584009b530adc04f4da7844601ca6d2c7370bfa1cc26d1c7cd0f2936860d184da99e736846d184eb09ee33ca6d1cda119c213946744da189da140c27c8cd89b3f005c6cec43f011d0936126811f00e534a621d8d289b3701d4019815d00f9150e10a85429b3300cc0418d979a0e16d2270c7cd0fc51376270842f09b93656218843709b517d62fd85f50871364e08584889ab71a541dd8d5a8dff1a5437f4d918d6e1b7a3aac35704a91cfe3aa87f90e7d363e1da83e48e871fd43a146a78d261a9a6c6c7fb0fbd34663498d189b170d6468c4d858b0a36121b1c2fb06c5362619383230361361e3dd8805900e20126c2c69306ae1a826c1c497032604ca6c0c1cd07cd35fe06081329afb01f400181329af701cc05b4d79826635de68587489aeb043c6b9c46909151eae40387aa9ae30c8c1284d6f8af635b610c85589ad7149c3394d598d260d5c6ac4d698d26160c3504d678d2635626a0c69306ae19ec2c286a0961f0efc30342f1869e0ed417883e48ee70c7c6a087728f3f05ac587473d8e7a1e7a3c3c7f10f0d359634186e0863b0bfc18e4bb18d621b7a5cac2ff068e0c6a0dac5c1041906ce0d98333036905665ca81591761358e34386e09ac31a1c35886e08fb31fc43ec4d5f8d261a041a686a09abb143c2ac479b90021e6a6adc6bd0dfd1f5640387d49ab319ec3504d5786021a5435e867286330bfc18c4d558d560d8617d83609aa71ac437e4d518b3a353e0eb82629a77040c09349ab83aa08823b3c7eb0ecd26a6234847a8dcf128409f431785fe0c5a371c6e70cae1b8a3d0c8f5128a0ddc4a6453d8d32041c234848887ab1a4c33e8d3c87430e841ea831f0f421eea29bc6931a750fae34b821d0a2a155a095c5370cb214f2091c12b064e048a1f3c3eb06460f9a4cac99513521c2c4d54d4d833e352e064813e9a930d5412a4d4787ba0f5c19e4d4586620f926a1c3530d4d1e363c68d418fee1e92200c3f1080134fe34983570d4d11fe34c85f5087211ac26986bb09120ccc37f447788ee196c23f4d038cae19a423a4257860a0424681425384a60c9412b4d3d86ae1a9269dc3590d4934e610f850f0aad34de33e869e9a6b00d41378d3380fe34c61678d2f8e961fec3c84d2d8552181a695c7eb0f9534a62ce84389a4f165c21c4d2583ba19ca691c28b0ba9348608d80f48f071f343c14d1f894619ca68ec29d0129346e25384389a0b00d4682807f80ea01fa68cc67b0d45025603b809487d30d441f44d1790021fca3e0c7f90f81345630b85b48f43201c3d04d1380a20252688c7491a1f1fe43aa4d0d82320cf2685c7f90ed534263b687fb0ead341e3f187cd0ea134160f7877f8e9a1fd43bf4d038d2e086419e4d0187761af41b54cff88c6027a0ffc1f703fe00a267ec6950c0233ee10f855a99f3041c244423b849208ec19e4cf780c210122a1c50d0a8507d60fa81fb0051) (q (ReplayFast.packedGroup 6 0x1144222841d083609d41d387cb170e1b2c0b28df8972300fc0ba80c901f91f2e5c8844503561f2c0a6816517f91f2e5c881ab03160f2c13a8445083a106c6fd8e030b6e1f7c3f087fb0fd61e443d987cb073212d41ad83cb056e168c13280a1050e2b8c628822905a5380e1e58275057a110c20f841b0d861b1c3658ce117fa1bcc70581350ed61fe43c78e0319b618ec72e4e0b950e37be1ad82b70b4637ba701c2d3045e02845714dfb84ea113c222841d0836337c3658df98b6e37763f08bd58fd61f2c25a4b91879609d42278451088a110c20e8ddd17aa27dc5c38b8f0d9616dc3ef87e10ff61fac3c887b307320d6c2808b910de6137c21b8e5b1bdf183430482690c7607740ed85589bbb051c0a6815f02ca37565fe8ddb17892f5622183cb04ea113c222841d17aa110c05083cb04ea107466f8aeb0d9616dc3ef87e10ff61fac3c887b305a20b4c1cc829704520d6c04f8c57003e38325eacdd50b6e1f843f587b317a9375622280a10d96103c5714d7d803e082a6b9c63b0822336a5eac399162b0d6c49bc2b70b4638f21d3c3a708c90bee0d68465089a111420f841d05f61dde66c8b431b6e339217dc1ad08ca1144222841f083a0bec5798b871b6e2e3217dc465088a06b449b83cb057a110c17d8465088a06b449b83cb083a09d458a818b03562f5436585b70fbe1f8c3fd87cd0eee1d447354bd5968235f45fe4b1588ca111422781ad162a0af422182b71bdd2c5620f841d19be36dc5a44937883e10746168c291b6e2c52150cbcf1bca301a0decc051bca2f320d6c465089e11442268445057a110c20e81ad07ce0a8421e81bd17122e3c5c68b5d1722126c13a83cb0d8e16dc3ee87e10ff21fac3b587b3126e062c5ea8147029a057c26384c316aa2d4434280c90dbe1adc0a14bd5889a11142288b890936113c5c789f513ee10f4221839906b635cc5ea8b549ae7113422284511712126c2278b8f087a110c6bf8b510b46060440e8438926f126c21e84df126e0e640a384c709861a147174937887a0d6c2d18df7087217f443a41bd854210f415e83e7089a1114221841d037a33a46728c2b0d8e0f3413a85b70fba1f7c3f087f90ff61fac3b587910f6624dc0c58d73028e05340af8e6717fe2f1c25080c90986050c3428d909ae71134227844519ce110c20f841b07320e741838d7309422ffc6bf8133178e02fc01f818101fa12dc4914d7386b610f47304bd582f2248c40e8143098610e406786851c8124de1688297013e007449b8147029a1b9c5ff4937873a0c1c49b41bd837a2f52617c26b04da37a462a47b1873204d468587b097ab111465441bd89360a8421e82bd07ce1114221841d04ea0e9c1e589e30b6e1f7c3f087fb0fd61e443d981bd03562f540a68bec97ab11141e5843d057a110c5ea864b1bf20604491881d098610e434285a10dbd06f615e8e5b09be027c0108dd503792f56617897493c711143638cac874f111460d42a188a2111420e83a705422bcc5c68b5d172209dc3638dad1bb90e9e2268445083a2d0c6748ce504ee1b1c6d68e148543111415e844309362f541e582a105f72d1c1398ddd0ea21f343ca82d1052e37bc0c581ab1afa300a150c3cb088a107413a8d73031606ac6fd86c70b6e1f743ef87e10fc61fe43fd87eb0f9a1dac3c887b30ea2377416982d113c62c340a68213089e114420f841b07320e7417d8343074e04cc06182a09bf72d2c6be8c069ae709d41e582bd089e1114221841d1bde137c14b8d730d8e16dc6f8c7df0ff6380a6b9c3e719e22a942fe8e5897ab10746168c31162a09d436385b70fc61f343a88d73028e055c0b38bd51c162e8a6b9c41f010106b6232844f08a211342228443035a2a5c6728b8d19da30b424d8ded031606bc0d58c031afa2d1c21e8d730da20dac7304d7d829a0f2c1398ddd0f1b1d2c3fd877703810a8618f878d054106b6232844f08a211342228443083a09d471b85b70fba1f843fc87eb0ed61ecc6be843d035a27dc4fa8b89171e2d7424d86f31bda0f2c26c818b021e37ec5a8815f1afe0e645aa835b02f2050c2638025019e1b5c72141ad835a398a513ce4b0ce524de1e580a115ca0b441698297044608a404f8c53002a007c6f841ad887a107413a85b70fc21fac3d987df0ff61e443bb87dd0ff21dac22784450886126c7328a27126e1bcc6f684d9035606b434c8dfb1bf1398615b8df69bf339841e582d1052e37e2730c14d02be2e6a6fcc4431bf20e6249bc3cb088624dc0c581ab1cd2301249bcdeb0e3a1c7c0dec93712ea06f4617c0891241289e22784450886289c6178ded031606ac0d68bd51bf62e8c0a98d7e9afb107413a8e370b6e1f8c3e6875108ca11442228e151afa2bcc6ee8b5c9c2b11342228b431bba30aa6bec46504ea107471b85b70fc61f343a88e610fbe1fec3c88445057a110c6be8ded0da2062c0d781ab1c2a0f2c6ee82d113c20a5c1b587729cd737745868e69829a070270acb1517aa055c70a4e61889e11146178ddd169135f66be84649c6f11942278451089a111422186c31cc210f471b8e610d8611947328e629ccf051c0a684c709422ffa732c43d088635cc2278445195538de4fb8b89171e126c71b4e619cc21192731c44d088a3292730c451088a2dcc361844d088a32946bec4451662113c22282bd0886) (ReplayFast.packedGroup 6 0x100a1ffc3f107fd145e1fa851699071a6467c44878d32121a247c699091d122634c8488891b1a6424646658cca372a62bc7271a8131561448d5087ab160c1ea4c2f80ea05440608d79010530b6011825d02852f1e1408d4e970f0cf408e831101e92dbe140820a9697116c21c4a9f893e2a7a5a4c03d1b992d1e1b486728ecb1fd43b280d6968b109421784c28fdb1f343f64b438502082258ac46109363682575c04304152ba635b826695c7015402b833c959716542f84aa382e61b9a3d1c5a30552098a329c31f0ca6345c3d14211848a0cf2104c21100320822550c1a706792a7e24e86729537340472347a9863e1efc3d44a998e66389439a476d8ff61db254ac2871bd12a3e01180fa951b0d3c1f14a898b4a38a2542c33d00ba0abc04f4a498d361cda3a5c7fb0e95291e5238a490679278e1f984388fe7320c3628c8a8fd70f4464547e384d21f7e1808d008f97066c6f247b38d761bfa3cbc6cb0b6d1e5669782d28eef0c8c093476b9a5e0b4237cc2b30679122e37a82b90c110dae18083b906d5119615b8cfe889b0c041b54445856e168c13144438d32122a20fc6731c820fd421c441d8ef6070220dc76b01ae1fe43b043c987960b420d6c5a70ce5016e232805b035a11142288b6f014e1f2a02dc46500b611142288b7286270a1c150c1d704cd06f66f686f880b706b405181ad08ca113422281bd00b6062c0d1819b17fe1f8c5a18157057a107c20d80811c021d22080c5a304c9016e23281ad037a113422280a70202051c150805b155e055c0b38abb1bca2ada150c2a119b205b45a142a1828e0a845a0815b02d62c346ed8b008543051c0ab816702da375202dc313028e016c5a1815702ce2ffc6f28bc680b70f24221849b1bda137c27186fb00b60a821e4c147168e055c0b38c031bca2f2a02dc7e30886107436385b71ba21f9402d83c78f721e5a02dc9e1028e1f8c15e82d105a60a5c1118229013e2c6c00e8015003e017402d813f067a340458687b102a6081c1888b008543051c5a5815702ce0a82189c443014e0f341898aaf15ca2bb40b68ded15c50c4e1c583cd0fc6110c1e38313079237440b68cdc87932d045a5815b1c7e129c58643c7968637446724313888637b45a58dd119dd04060d680a708ca11140de87e3089a107c20e8101155e2b9457483131b6e2b8a189c443014e107c20e8ded15da1b1c6da41018202119422281ad037a1f8c22683c7062633645a18ce50d963742189c465035a04041e38445037a1f8c221841f06262a5c54d8cdd168e02043a887cd0f2a1ed41688297013e007c02e805b1bc21b246778db30fe50c4e23281ad02020f1c22281bd0fc6110c20e8313088a110c36386cb0fe62a1467083d91c7e129c252836b126d0f1e22281bd0fc61134221841f078e2d0c5458a8f19ca374404086c30d8e1d4467487cd0f2a0b441698297045e027c671805d00b618ec6d987330dea38ea1e3c445037a110c6f68ca9088a1f8c221841d13c60c4e2db87df0fc21fec3f587910f660b4414b8df5013d04060d680a708ca11140de87e3083e10741898101155e2b8c6db8ae8820311940d681bd088a1f8c0538313089a107c20e877708ca06b40de84450fc6110c0538313078e0f241e683c503761144226841f08361fcc5448a9515322d1c67786f31c7e020421b84a70ea21d2460187cd0ff22c543ca876b0202089c1678411052e38cc6754a89835a119422284431ba22d2c3798e3f094a2a34372867b15121cd2546c733151318ec47ac41116891fce22286c30fe61b2c67786f30e6618ec2088cea8fe7111467086f31ae61cca189c3cd089a1114221831315ca37b457647e384ea30ba189c3c707921134222841f06262d0c6728dd1005a02041b987490e961d343fc87fb0fea1dac3a087650fc62ffc0b986e7017e032406b8bc68fc711142268a8d1512012c0dd8451083e106c47a4313879a11142218ded195906f6227844d088a107c20e8ced1692339c0d18db719be0c4c0a3815702ce06f2189c41d088a113c67682751692110c2268ce70346029c575802d00fe1d443e687e30b6a14643a687f50eca1d2c3fd87410e921fe43b587b50f2a37443638cf1083e36dc66f8deb0de21bdc24d84db0d862a8c54f87f305a20b4c14b82230452027c62b8015003e017402d820d1c720cf418984c11c962a7623486728fe71134227844500962a7455081bb08a2107c20d83c906e60f1c1c287f311eb040411380688fe730140b986e7037a02fc06a47cb881e2b2a0d6c465088a06b464047b1852a0adc1d3c5a31b8d0bee3f98652835b11942268445083a106c0d682fb19b2339461586cb02ca09d46fc42fb85f606b4232844f08a2111415e8443074e2a6c66e8b8d19da30b40b283cb185e2e1c0c581ab18061f2c3d8835b056e168c132826901420a1c0ee8ae918aa08a4044808d1cc2135c6eb860d0c120f9c6b788f48f63107c20d87b08f97119422283a7035a0bec3e58cdc9baf2a6c6f74b87888a11445c6844f19da30bc5c38cdc9247375c4914b87888611142288b8d089e33b458a8c2d01422ba41e58165056e2e1c1cc87b30fd61e4c1698501045e33bc6758c518de637fa5c3c4450f971b246778445089e33b43798451171a0284574844508a22e342278ced056e110c2088dff19d50e9e17d81ad08ca))) (q (q (ReplayFast.packedGroup 6 0xffa265c78b0f091316262842909953ca61b283690df936b66d680829c0712547014f2785163c962ce82669e47008c1334f21806605a403e4d7f8292030406b87611a1e342c6bf45db840e082c2bf8d5e8ba7174c21585da8d6b087c2ab421b805236bc10d833c8d671acc35a84389e3f0d640944f1d80b21efa78dc43d02fe130a78cc7350e6619ec6764eeb806a14747754f178b462f1a1b1c6af06c53c561d7844c9e271c741df85fd19f53c4634386b7089a0c8c1db8c5506313c3e1d283d28e0317dc380413982720daa786c5970bad3c2e35886fe9e1302c45944f078936117c21c4f05806a09f403f4f038502075c21b84a1093e353c13382a508993c063d287dd0b6d3bfe2188d9509b20f0437e4ec98f0e1e726a5cec91a953bb624d8eec9dfb05cc25084c29df71b6439b4ef9886e130a77bc03f0302023a77ac16300f9381622f8e049a9b05bc6a64ef38d261622778c6d9098e10dc2e84eef89c216d2776c46109b53bae2da8d0700fd3ba6019807e9dcf0b3c04b8ee59a1e1e3a771c3f10a26143c0148403080211646804dc9823e3722770c54f06793b7e22c84009dbb343c7694edb8b2e182273ec5a31cf93b66121823703ea3b5e063833c9dab1adc2264ec78a1e19ca2d5c4a51d8d108e2d584229da7014422880929da30a7404b4ecf848e083268ec4571a393b3626384c30d0a1acc3394ecb81823ada1ddc6bd07761bf2764c3b902853b1e2d384389d8b0a0c05d4d7f809235fa761c43b0ba934562ca8d149d83126c6944ebf86960c6a739c1d71ce51be615786f89d7b11b42214ebb82ee03240a14eb983f200a275bc18f1d6b125c0994eb3878a0bd2550c1a9154137e624a818d1bf204ca758c1db06793abe00f820c95d70fc45754ead807a01cc11f80b89d57045c19e4ea980c60cf2752c4551d4935fe0c68d7f01253a9e06080d69d4b06440494ea380a211440c6814b1a23024c688807c96df075c5b74ea188761b6c23984c89a37165c68d4e9f8b46346a74ec26304ce085c1db82ba9d3310fc74c4e9b887e0a4c020808e9d330a2c0474e978ece1d3a3b7ce510edd3a56137807e9d27077428b4e758d0239d23f3c1930fcd3a4615182629d1f11540c980969d1b03d434680f69cf710ec73d4e8b81ea03dc34683189d131a2c18e4e87818205443764e85840e082c299831a9d071914740c6d90bad036e3fb8023017e081c18380da9cff2a7c339859b087139f615b82689cf717542ec86d90c9939e622a8d5c9cef0a142ea4d838b2e116c31a8d828e7f376c39f80689cc711547314e75869a1a8a575c597169503fe575831a81f303fc00b80f89ce70a241054e71893e12842264e6f8b3a0a141314e6d8336027a735c4a90ce5399e15b8c549ccb10ec2e889e38db61b4c54f89e30ce5398e0c980929cbb34446894e5b8e96020a72cc6d50ce5391e21d8e438db2174271fc7570e96020271ec3490d1a0c6a71cc1c3013d38de1dd86bd0e0535ae2968d6a9c67186c6994e2f8a1e155a3ecc4250862175218fc7d9063d38a623484889bb7115c6ed4e258b2e18d42ea4e15854e3152686c495026d04860908d0c9c1b0a5c62a4e0b876e11326dec6f31b79381637984d89c0703040aa81329c031afc1b54dff867a37ee084810d005137e63b8875b012537d62a583fc9a37117c68d4def80b200a26f6c51903dd37861a58318837b117c0de4ddb809234726b4c1d91ad1375e0b78d4a9bab18346e8c53f0619372e22e805f052e027a6e1c1d5005136d60b48033010535460b78d509b57129c3e74da18de61cca5c3c043170d36666858495026e00443d24d93892a362e06081369b07152c3034d79892e1f9a6b9c049012535be13b8dd29adb045408e833c9ad314a42a385169abb012404a4d5388ba017c04f4d51819203da6a1c45b07fd350603f8001012934f612380729a730a74689480783261bb4400c00901251ffe2ca829d0be11fee02f87be8ff301243a48d0f01291fde02c83f116911fd61ad8463126d11fe2fd847e8fe301d46cc47e7806630ba245c46309151f462d08e04849b00ec12647cf88be370a37dc45f0df51bb603c8d828a871a442a145458d2215121fcc68f0dd90c361f683f8826301e4098413780f204da09ac079026904ce03c8132812f01dc04b42f985f20c32187c2f9061d024e03b809280fb01d403e408180ea0202041c07501051f2e0b787ca8f9b118c72347bf88b636aa3dcc45f1bd91ebe3df87ae8f131efc3c4473b8fee1cea3dbc7b90f6d1d7e3dc875e88471fec21140138ff6004a3bec7fb0ef91f263f887d085f7200417d47c790021ffa3e2c8010f9d1eb640087ac8f17201c3c547b58f9a1ed23e1c7f50f851e963fc87a48e731fe439c47a78ff21f9a233c7c908cd108e3e384228f4b1f14211431f8f4e0c7a39dc7a5063d004e39d80128e731ce40094d1388a201dc6894d378d26362a68bc6971ad934062368d9299f71a546a94cf986ae35a267bc6971ab90bc639282f099e31a4c69b4cef8d26350a676c6931a7933a634b8d38880b0fc420243fd87e20ff2673c3f119ed1c0e34a87028dfb1a5437e46a58d261a92350c6930d411a7e349869e8e031a5438040d1860a0342351c6930d450c6e17f831a8ab31a5c2ac4cdd8d2e33ea2adc6970ab5155634b85548aaf1a5c2ab440387e2) (ReplayFast.packedGroup 6 0x86e250849b19722fcc10d83d909d632021ecc1531775086e475819309d62e2a096ced7098a016c34485710cfe197432a81d10942127c78a83e107b20f7c24e849b0e5e086c3008ddf0ee6008c00f81d703b602b419e824f0226121c2a5856b11c233042b589a5084616b449688cf025a22da211c8af119604b445a421b9dae131402d86890ae21a3433f84730cba19540e884a1093e3c541f083d907be0f1424e849b086e10a42178607052e0ac419e821b1c0e02b4499824f04d6162424788e5090e108a10dced7098a016c34485710d1a19fc239865d0caa0744250849f1e2a0f841ec83df078a20a410d48e5886e10bc30382970942123c4728abd11d920a621b842f0c0e0ac419e82970ae2128424d8587091e02dc50788e51052263248ecba717ba030448e4a0f886e075c133826b085e181c158833d052e10cc571803d0052042c6738422843710dc217860703a2128424f8f15093a126c14a8267003e086c200848692732f7449c80c1174d27be1388275162d26364c68c0a8ae310dc21486370ba1016e76b81d10942127c78a83e107b20f7c214805b0c6e3c34145828913ae3cc415889ee8acb15942b8895e92332c1c5778afb018224623f3cbf316f22cdc65c87e7177527ee5828b11165a2bd45cc8b4c93df02dc31b89d7085210dc2e884c5093a27bc2938a9f060a11ec01d8e8a93df02dc24e825113dd20a64fd8b7119322fac4148c7e94172fdc59f8bc1199e1f9c5c049fb881232045f68ca510522dca4fbc40d082629ea4f7c47b0a7200ec3378cd493af10dc217830d8d2e1a54301405b9dae0744250849f1e2a0f841ef849d093610dc219842f061a016c307863b0e4a183414b82b113f6282c056803b1432075c133826b13ae00a43fb80f500aa0bfc6d989df943a10342098a7c93af0f841e2801d017e0c140638db30912101450e89df141e275c5198a3d13de055c37649df85a21e443a589f7142a277c3e18a4493ef0b443c78d0f1a2610244fb4a1d9502101c5494a19852a3c8c7454a0b87c20f7c214842f016e381c01f8e8b003a0c1406384011b66282656f8a6e926710dc214808f0032099a3e1c1570101123e030840080b7074418687c31dae1314250849f1e2a0f641ef849d086e10bc39786070d2a0a5c158848f0436099c499831300b6145c54f830505fe27fc23d4a05949628644fc8aa917c2282a4ffc04301e9016e0e887c3086e10bc303829707be0f643978695126609ac250849f1e2a0f841e2849b040608040fe805b067a27ec06380f493f7131424e847a93db2d645fa491d974e054449c4919964a2bec5cc8b1e80b710dc2178607052e10cc1828daf01ea011c4fd83fd0b1e2874509805b1232281202dc62d00b627b4504882913fd016e060891d00b60b443c8878f0e96343c7748095139d287651f840d147124ce135872f0d2a07441f083d907be10bc14a80ad010e0ff4499491999022a444fa8919142d27ee4fd8a1c926724cc55dc433065e01946d74933849e0c640e884a1093e3c541e2849b067a2d8c745858f15762b7c4998bc90182101c5e14b63817e031c2c7893296b32ef46448cbb17322dea49ccc690dda2d8a499c49b15762af4499891d96b23ccc312891d12721bb40a98c8096b32f243168b6918f6317c5cc8baa92672b7c5e4840712662e0a56fc40d0826106456f4abd8942126c4728b5913192aee2508abb157a2fe42058c009577104c20c8aba891f1f0c39786950942127c78a83e1093a126c21b843316d6123c197811102162a7c0ee82670a2e00a41018aaa96d7127424d842f091204442004aab810e0a523e1c437085e1c8c3968602861b07441ef8ed70942127c78a86971e623cbc14b853f16d62a7c352854b149a29ec4fa8d1308a201443ac87c3061929362038a529427285c2038a12941b030437649fb85fe27ec5268aab141a064c0a988e296d71a5c7988f2f0a8e1a925accb590eba368c1688c73081231e25accb850812344c5c648ed97c62d644c98bfa91cb128424d88e518162f8c3198c0291cb263447280c111da2e4c0a986ed16d618cc5c64b9398c218cc64048ed98fa18cc67248e5975a18cc5e548e391da238c1bc88e4931b2f4467a8c9317c22e4a211c4a10936108c4c689a5179218b46354bc999022e2c5e48ce317c303045ccc1530dd926965f0862d180126365bc898d17c22fe44c9c2d11dca344a4c6cc6b05a21e3c4998d0f1a2524ce6698c8f1053064c4144423894210dc499842312772dcc2048b70927318943138b66926724cc312862717bd24ce4998be5126a14745eb8313124a059c5854935934a264c1bc898c92672e642048b9a8847126c2118919123a20a40c98bb8923b18943138ba8905324ec49983791269108e03b849b09223204312844b123a3a3c0c98757127624e44148422923b102464649198182054c3768f33125224641bc891c9e6718943138c748ddb3a3c68486ec9e63377c5448303153d3cbe30085f90e5d3b5e0e884b70e522352501cd13140629fc7438a12843710cc011801f0032044c10d49a3808603e407b82ff1dad15ae4d185710ad625724d1c9610ade268a66acae300e52e1666a8bfb1d1e2e12796c49f094210bc15b80ab126e38040518772926f074478a89369e57165422487a4832f1bcc0cb478b84ee185c2db478580b2)) (q (ReplayFast.packedGroup 6 0x189449a48d59e0605fc25d8f091632201c184898513120dcc4c748078a3a2cda3f3c1470942126c403841302fe05f4250849b09221f9a414c41316f1201e5b980810e922fb465287bf9a16343c22a88068ca7142c6408b2316ce2ea463a8bdf18f200cc0c9827f185d142e2098c6a86bf089421784370942127c02d817d02fe017425d814709360bf41858773052e24e21aec4a1093e016c0bf84bb026a19f417e82250616279c3b9430b8fbe3c5439842fd87c218fc39b4225826a016c25d86370ae219f40e6873683f718dc7864135885e10dc250849f00b605f40bf805d0972238447182a9105226340fd8267051209ac25d84b902fa05fc0a3857110520a5c3df8af101871284585849b0942246428c8b3509223a3c0c986ed0eae003c00182fd01820314061876d0efa2bf44e889d315f204d454f81f103de0d741af850b06860c2c11286528f7f0a5c3df84a1093624723dfc571052e1efc46a852713e22a7a46ac51911aa32045b08b8b16a200d4115830901061dfc0f948d596f202043a88da30c660b3c1158b5e8f7f15c428c84a111aa1efc6408bdb142e2e6c01a8a9f0612020c293875118021e0c11581f28f7f15c446a88e508aa18dc14b84a1086e10bc04087510e92368c6878d0b1a260254023893b0f7e128424d8a0311da26962938a9e8f7f128424d842f08021efc2a88a05153d24ee14b86331c260b3c300822b08022f62472c4a109362fc246ac297116e23540198571052e22dc46a85190c6e126c21b842f01061d443a48da30f06343c4728c8118a62a2c1848a9f03e6149c1158bc891cb0a5c689844b1aba0254005804711ca18cc70982cf0c0208ac2008c4e91cb23940f88309159a324478e8c8c91cb2b0c62d8f1d189d235624d8bb8916f3a3c37687570006396a414c69311a9080e4f68bbd01822fd20fdc8e111c60aa402d817f086e2634133829503f607f4101826b056a0a5c21784330942127c0be805d0976051c24e849b039a02dc6d28829125a22dc66a832701a200a4023893b11ca1034597493b8942126c24880810e92343c49d80951a26112c505493b92761f9a496c4a1093610dc6b48a9f142626943aac75500662802475c10b005107ee47088e30552016c0bf8437131a099c14a826b097605f4496842f0942127c02e88eb03f6083400a802b13aa3a4c30085f9039a1cca4eac29702fe05f425d8147153e27544f3c1cd1b492756190849d0942126c352832f0912279c2a589d493cf10bc20289d58eaa27544d2c9d113ce28344e7475581061d246878d0b140627c20fdc2a90562127424d8437085e07ec3aa8a9f065e0c8455d82550a9612241fe475585520ac46b48e930eaa3cba475c8e111c60aa402d817f086e26341338295097605f449688eb126d263618181dd153d24de0eb803d041924b65ca831b069a3692414c03d093a1284219842f00b21fdc6d780d1021620a454f48eb848e10dc02d803d11c2238c25d88eb1d2633b479748ed96ae344c5fc48eb88662a7c0368dae91c7097479848e18942127c02d84bb0fbe113478a87330e620c8c31d86a480bb0adc71c80ab002a007c02f805300ba098c6ef83010fbe113454d860d064618dc31d8cf7052a156412a820d0cb20c6a02dc49f094210bc02d82b704ba3cb449b86d90ae238044708f3091b72b9c2038ae0919710dc217863b0a8e181a45acadf0ee3326c2038ca687731dc43a7808284bb10dc21786970d2a18320dcc27f04fa30ca096c10d18c209e461c410d84e609bc61e410984da2c7202dc05b0942126c219812d119604241dc825d1bf606e2084c8cb025a016c08486d711b61312084c4a1093610cc45a81b9067604340848f3104b200a246dc05b096e071c250849b0cfe1cc437a81b9021e236a465c05b0942126c21b8e0104ce099418181dd056a06e419d810f11d504b6250805b086e00640968e0104cd04b609688cb00b6126c250801911c606e4087833b065e10dc7008ddf0c023a4c475ca9f0dae131433f88da825b016c24d84a10032238c0dc833b065e10dc217820311c22a7c287812d0c76149c30382a9155504b624d805b0942006447181b906760cbc4708a9f0a1e10bc135812d086e23ac30382a911da0a2c24888cf0fcd23b6101812a91d7080c31b812a9197126c02d84a10032238c0dc833b065e10dc21788cb0406238454f850f0c0618dc31d812a91c31b5c34484c4919710dc214842f11c2182477882a91195239658889fb01822c12471c3bd0772377a470c63f0c6e232a096c49b0942016c21b8433025a131436c86d71c0222d40dc832f067604340848a9f1e620774154802904ce232e0438295007a02da45ac335077a3cc2096c05b0942126c09688b503720cd41de83b91e6122d602d855d025a22d425b849b0942238446543a18582084c1d048e188660424086833b065e2a7c0ee8029093a18fc23d88cf807600fc05b48cb8e6e1ccc35286f5064e06e245bc3210d4922d60e3805a9053154467343d988223252096c4b700b61a2433f81c70259086e21780ad07fe2b7a096c4a11c0215c424d842f0e621cdc37a85f70bfa18fc0dc8773021e02b46738ade80b73b5c262805b08e619fc346812d0c76086c1ec841317690f660e8821b07b2128424f8f150936104c640815311c6108e652819316e50f66250841317d9) (ReplayFast.packedGroup 6 0x2b642038c9d1e3a256a06dcca91312331c324898f01b613dc659491d859e0d141684761991209cc59c40db931231b429e8ad900b2141461180ad167224743a4876113da312401e824700e6046c5de80331dd209ac06d491d931231b429e8ad913722dec14e80590892183c68787a7012e062c4c284591bd6247420049fb82f2023a4c7c98f195127b601a8e9493cf09ac6f449ab8a9e26aa4efc22904de0b4a4eac05f0051274e6ed829d13a10bf622a82fc93a33b9416749cf8ce639041fa8f0692730f3449c49c98da219ca18bc34b062d26e665480a7136b141461149b3807a37224c4cca90826140c4c48cc0931f101c64e49898c8e33224c2c4eb197525ce0648dd709521b9c746847501ed005600a8d7c92e3007c1f5840092d700f45b7495b8826330249dc29d1a62020249cc6c9073106660668199027d24d61a48316926708dc0ea8206925b14cc2958672923b14fc37485f2923311242238cbc92030854476c50d0a890a8614482a09017202c1fc48e58a5e10fc1498e2491c712540a7813291c309dc03f48db88d223560878488919f14bc2e944798d0a11e2465cd7700f922ae0308ea8900f1efc3a447e7861209b447f477785de385a3aac1570f7d1cc6011801901f5194e0218a8f041d18960eb820e8ae30b74131454d95b214f620a8ca889770fc45a544b7861222aa1dcc05f08ba0ffa1bdc10708850d560f181e507390cce00a8eae86530ba41f3430b8046083217ec1931ae5097613c808284b3110c76f848884370e1c1c6837b130504d609a820311fe0db44814203826a0dc41bb896c83eb0a3c7864115818200cc1dc813681df0bfc077811512de0dfc47f4135920225ac1c18970822b03bc1bc8377121903be18082ff12e625ac1c88900810f04b4593406f8dae2922035c06b12f225bc1b6897280d701ac4b8837912d901ae1b9838512d5017620a840f1929016e21b805d01de1b5c08a805b0c7635a4101405b80b603bc36b8115026a01bc02e849d094201ac05b82b704ba2a7c043857080d7046c08c806b01a2194a08ac0ef0dae04d403786d9093e128421b842f052a045400f898d0d321a5c4eb84050c76277a09ac4a1086e10bc154863f11c6049e3ef8608822b07d4131406f81de1b5c25d805b0852381c6f080ef097602b436b84b700ba016c24e849b085e01bc08a811d007e320c07e801d024e0d7434b89d7080a18ec504412784ba15c454f88cb010f154445a406f815a016c24f84a100de1134199877680df10a407784bb1c0e02c405686d700ba01bc47180870d2e17e454f85470a1e1544129856b0c49021e02d80ef0dae238c25d893304b210a40378e070db202b402e8437024e2a7c749812b0c76021c2a6835d06aa163a093c33b0652049a077c05b039e016c037813501de128424f830b015a126c29e842f0e6e1cc46d2863b0bee377c00f821b080a1892077c05b00de0bf4250849f0616073c077462591b6103c64d4135898a05fc09a4571894210dc2178f310fbe18322a6c433020b041408180288407275c54f41f585520ad414a844d04cd072e14a8266826b01bc02d849f0942131417e830b039603be39b8da50c6e1dca061cae30051017602e8065882a296a02ec65d060610dc18082670cde017409a826b11c60adc14b805b0942126c03280c3015a3c7452089d91402059c3aa40c3939226c44da89b301821bb40a989b880cb046c4de405d8cba0c0447182b705520c0c21b8267065a0c8419782ff060a01bc02d84330406030c02e8d49049e18ec0fa80650a96161a02ec05d01dd122e225809481870c8419782ff00b6030c49b8e4d0086049a061c2030cba0c0447182a9060610dc133806f01de296c06183fd94d6105c4de40ef815a0a52061c63b0b2101be02d849d093610cc217869306b201bc4c680c302fa046c08a86a5190618ec1fe84c501de038c014854d091637d4032448b886e0adc2458f3106020cf22a6c437085e1534158860687fb18ec3498437085e1c6c3e686090c060ac4154835d0a96233c55d435d85620ad419e42258456256a09ac535051214e2061c06f00b60d64349898d093e128421980c302fe02b40938d3b066604142268029010e24ca061c3590d4a18ec24e849b19061a4c4c684a1086e10bc09a85750c0e0ff430182a90fbe099c11282b701862a7a112cd690a4e0a52061c26b0c7610dc21785750c061c6c30382970d2612740618295125a11ec0a384c481871274250849b0a5e11ec26281470eaa030c4e741358636263421b8135153e0c14180832f11c6099c09382a900ba0a54101c6d90ae104d62a38e9280df016c36b867f0392131202ec65300de24da02dc1350cb210bc21b84a1093e016c0be817f00ba12ec24e849b044a0d7415e880700b6128424f862506ba080c13b8135085e10dc0be817f00ba12ec4f3869b0fcd080e250842f086e127c02d817d02fe017411288d5052e126c10148d586ba0af411281350cb210bc21b84a1093e016c0be817f00ba12ec24e849b100f1dcc3ef844d061618341998331016e1a6c2ac84890f09189602d817f09361892329c43316911896598835f89d62cd21aec225026a10bc21b84a1093e016c0be817f00ba12ec24d849106ba0d7c34d86810ca60f84154863f1e061ccc3ef826504d61f9c59c88d516022be457e8b05100e)))) (q (q (ReplayFast.packedGroup 6 0xcfc14f43ab9746057c580429f91de23f4487821307560a7c265823085572a8419e82ab013d269629689a49de31cac2604a39869628e2777c1ab013d3bae37886729dc711847604ee19582102c6204edf81523b5e2078ecb880e2b42761c40f15a13afe2038caa97230a145c84ebb82ae097601a825c9d0710c42128e829d7314647774eaf806e057c18480d49c032ed46408db719591ede3db8e009d5309fc13e8c3a83e30c240f84e95880e30625f3cba515fe00dc58c4ba5806a00cc5d2477f82ce0c243bf808296d70fd421384350bae2dac2ea4b9d82a22f9a0acc15902ae05b45ce47318a721a2c34487309d270e144864a3f885e10945a28de7098d238e23880cb01ed08f60be8a3e846b08f411a833c9003063440088e28e73074c39c4e8f819e11ea574cae9170539fe33d86e0982f03240b781428a13322c28484f1182d39de14285d69cd7126c0be84c29cd310dc2644663819205bc07a46618cc611d2288c6430fb1030e140823f007a38e44b581d7040e300434585350cc20fd433385111706098c06482a5018539861da86089cbf1b443994e5b974632021eec3dd05e9390634b86930b1d38e617f8303040d38d668c86a30cfe1322718c2a91bbd388e13f8c809c2f1bcc6fec2a91bf91e8e3d1801f19fd384e1538d529c031b1c1e7839c9bf30c04181826897fb05b40ab8bfc98f31b1c63c4df58662156a362c6c518f137a62708d989bcb1a2c75f4de180b2100a2d2c5490b4925ae11f896a9b9322ac24284049b871a543024dbb8502099a6dbc6130b2a1b1c0b38dac98f3184c63c4dab82ce020a51fc4a1033205f402184a11bae032451f4da98d8e055c6d647358d261a5439a4da58dd21cca6ccc5950c2a16da6c9c5950c2a16d26c7cb85028935fe21284da8a1f16442c7850f0a7535f614b828105e929f622d854b14f91a4602f83fe8d1f1a3c34885ea835b09a454481ac9aef091c01e87f701c201ca6b4c1771cbd35360be84c49197052c4658d4c9aa30fd40ec80289a9b052c75b4d498d0614ea698cd3111c12cb62248b2c9a83169c1314d3b8af61922697c3010606377a5ccc453173134b60aa80d69a03032c23a4cf989361bea67ac17b01e933b623081a3013d18062fe86010b112cb62ca85ee8feb380c3fa8b2c99cf0c4407c4ce58d321a5426e4ce38fbe1dca669c4611b51333e0cd8aa2992708447264a3994720c6c34384c49923085c1284c8f87620f92646c14d061238c2618c3cd1861320e0c78e688eeb063c3ba8aa898fb1a2423a47f583161fd255ec0431579273e36886d7139d31ee24d84c298f316542db4c738a32318602082871b7527fe08f89fe819b03340144c5f85fe0c0c1064c5b8076045c06380f6989f014c2324237848608dc19e49ff862227fa1e4c275079130f601480c70df1044e08b80c7022530e61268ee10801300601e8243180130ce011820685730ae46a94abd82ee2bd406480fd034e06a455e4bc388ba2f0a617c6f30f991e5e13a87969853165430b8f008f6f1edc3f24c2397f616ea605c1811c0d300e18380dc93f7003c06e4239887a27ea108c239042117c62ca87e90be21ba426f4c018622081a20dcaa90292030420d4bfb85a636343c84bf982f22f8e2508140973301e45cc4be187a20b4a588c43d16212f763d387dc97b3128475d4ba382c2059c5d14bd180a600f46d74205840a3ae25e5c16102da30a25e4c429086e175a5e1c6970d32017c2024bc1833605025dec59d1ced2eb634b8404975710ec73f4b17884a2c5a223c4471733125c3d24b938c86233a5c8c59d054e09925c6c3050602050a5c5c1d717052e162558e6a9707099c7058262947f067451f8b869703118404f4b7b8d2e3bca5b5c6830a7125ce0b7897287430d141d04b698cc23b8a0a7c14f1bf12d8e03c8d988437112c6a042038436080a08ac15102292d6621d8ef096af09f477547ff8c2e1ffa5a6c0751b6d1f0e0178d7e88cf09fc3e141b984ee06e21ecc41707b10fbe1f784669697118c7304aef85122bba499c03d1265285e1d28a16942b0ea450a49018ac624025a4c1071e3d0d8e1d48362967f067c6d54b2d82aa364a2a1c5630a852c9e21e8ef68543167415045a58b4a3a4a592c59f1ad12c7e34c8d00963b19f467c4b178862175a07fc0ff04112c4625084ba961f11641f88ec0960f12840b984c6960b1a2c29a4afb8076046c6a84af9961e180a57ac1771bc92bbe01e824703ae2b9e297820a95c30a7469a435986b21a8a376c29d0dd92b7e0138262959b03840144ac38b3a3b0a55eca3f1c692aee1f98e22955710f477b8181007e03242508b9101ee1324343834b050e0c62554c1491d952a6e14985d8952705d472f4a8f82923a9a545c069001607ba540c5191a2929f62d1863d1a59292e2538d4c94931674131413d827a3802522c4550125182e13780828c0b182c2188604947f0fc40318dc2947b0aa478b46cd8d561b3251cc68d01e23afa519c213046128762c28d3e94331a1c18c4a178e160fe635483f88eff1dfc0f84a158d5e0fe20fac63903e9283e3408a0e8e770134027873a94270d3418d4a0f869a1a92506c34d0d020c62505c3530e46363a504c2d11a5e020a502c2d31a5e0202501c21f057526e637b81a509bd262604b89859dca0b4229ec1630101036e06d8ca90a7a) (q (ReplayFast.packedGroup 6 0x1adc55d8673095210e234fc69f19e219ec2e84e879ab6181239cc73904d1040615481009a4f1adc78886de9a13085c15d4c0988c6349a4c1c6d909890c6618c808092f310ac77c41f38b3a09920f6c03100d100160f9800503d925be35f8b8292db195c333853a8afb06440c68c08872715f468b438f963e00a41fd811109190e362b781e5188d093e1988323049d0e1e1458b2685fb3a1c68482fc87070e0c1c38393071a262a1c3c38312f20e444b64383870e0e2c1c1896e86fb0e3c1be8982835b0da40d6498786de0e241c089869e9305fc05d4f4785062c9a7a2c05f19da02f27a1c05900e508be114822f188d1c1e37487069d8f10ec763450f86f2143a3d1c2b70f45106e017841a8fff115c3ff41d98a560762330c3530cc1352e0648d4a8d5f0ea43574ecf807a3b3a6ddc1d71b7533e60d28cf8822701540894b93851e2e4a75ec10b1d7928965108a24952f2af454b4dd588be3752766c4371d993d0635c84389e7f1e3c1674f1b89363c6a79ec4eb19092cb630a8b2c9873016461c419788be065a796c2b7035614521ddc527077507660ec85511e593cee21e817f1c0d07be13881ee9e73180c57c87b28f1716543c54dbf853a36fa5f0c63117c13b460eb8ae88eb7115c768441d883a1d6a79bcf37198233243188c6c9e6f3cdc635862318e13cde315862719893cd60b6825c9b6b39746da41b98bfa0efc37e412d837204b2799ce5d13d926660dc80da8e0f26543878707133126b638a89ac85af0b5c1a78c8e93df036c4f78b209e6311444e8c9d10129324616d8c909e5f064c7018d091da53b1e36c84c69c2f00fc74c4dcd807e05ec74c4c3d894e067c0b8813f002e3a625c0cda305a12cae2ca86170f2d2c5e0cf8aa2961306ac26f4afd88be385a4ffc4a3094a10dc22f86f30c6e07ec2ea86030daa3b1a48dc08911f514560298b80843b087428a855892230634769467183ae30f2330c72d0afe1a8232ac65504e609bc61d465598ba09e461a4203962e18220eac477019227fc32a82031a0600f4571866101e2045c19e823703aa083401486891575198623b80c90caa080c6818e8d1576373232ac6550cc1080e338865d08e904d609a8203123624441b7891292370e041ba891a82ab2cac57e815516113cb62cc85169e570adc6c14e8f95462bd47474d75893638146ba87b88d5f1abc1b04f2788761b640fd4f2582f602ea791c15704e6020a78fc46d02160342522c04914893c5e2078ad89e13288452d4e37957a27c478489bd005a38dc3ab874b00fe09fc5204e379e1226f42258e371ab93c260598a209c6f0a5c181830105020982697c05f08ba100255eca71157a0c041508bab1a5e28a44ec86cd13da1d2468782971c6e29ac15e832d06563c244f882bb1a263c745294f09814e2882042c32d06423bcc042852f04a93c0e32e867105fe0c1423a80fc9a4300ec6904f01851e09042978208810b0c0c17f82931d3602141074cf585fe0c1401f8cf49def0c0c17f804304193bce18182ff00820a4c10349d586060c141f889d49dd705cc2654ee58b2e10ec7834ecf86060bfc2978ece93fb3ba404089fd028e348276ec301054134be2ce8df893d30a5c6974417882e27a273ec303060239f272fc7030e5d38de3198dbe9c6309ac711c30306023c92700c383128537be1438dad865a0cac181830104c2099c2d182ba946327341148a309b533b941e44bab86060c047934ba38516099a210c421096928862828a2092e30a34020897083e300dc0f849dd880e27725c6c0390d212d2618183011c612af64878a3493573b743a44971848238e2487c30306020a1479248ef852e377a37bc40b14a51b3620a89bc8d3b10ec575469186060c141f88dee8a1f19dc366414f8182053a265c4a1171903de07b834b01f90eee2968baa86d709f478283199a0e364a155c05d159d0a7e20a829e808b14140224007800e003479541a78c8e121424085490a9e069a094c27f1591011676f8c95008a02a4568404596620114094823b89f6328a094c129027106a639b87330d3a1bdc19e4129805a04a46b48bed0296017c22e8bc30b2a1a4420084850902153c2a481a90476191c2838cac8477320452d827f099636b465686c31a8e0daa0d4c60f0c26296c65681a79a8e01bc33986f11cbd04a6016812917da052c03e87490b2a32944778bec8253017c22e83f10bba02a4064817715ea069c0d48691080225c424480290cb619b423880430aae0c94094831901f106a62ca81a902c232020d4caf5034e00b422e85a90d2206a4244860f08e20eea0d4caf5034e2f6418081a9178608ec0bb805f08ba02a434884010912153c32d847105562af42878b49069a03e2477cd0b11de2e6247ec27f18f123be0088eb717d9132e13f8da8877705dc26286c31c4636b21d5c3bb09bd0a7e2098ad6808b14140548ad1008a04e620c8ca6808b3b7c64a80a915a22cc40548139008a0a7a1b5c73300de3baa14fc02d07e2017c6d7845d1786320472d827f00fa1d443a687831ca22ed46208e01191a0c243238eaf17da02fc00780290efe07ac200821d0a32088c15385911aa61a74550413981522b44640813904fe2cc209cc24119020eac2ee82bd054e075c5e3828104c2169c02e8d5306d60c040ef855d01222f0c02f8d53135604e40d58aa11c6e) (ReplayFast.packedGroup 6 0x2af42ca80970c1e191c19589d914f200d46dc86c714810d8e4ee8097065627741668abd0b2a025c30789d916ae29ac323850314f10cae4ec8e3714510bde3328d2e859b00ac53a40ef853a115c4e8409794b6025c111802b0c1e2af42d486491a7603bc1668d2f0c790b361668a3514ea27c4224829d00922742166c32d06560aec4e689b713620a741668f3e81df088c1238a75144227740538a3513e228a457089d8812f00ac3078a3501de296c55e85a90c961c1437b8a751442029c55e82f706c627c4003c4490b2a1f743d3868f0fca0f1c687829d0ffe347404b82d1123a0e9400384d10e761ab44054363957a0bdc6cc89dd13b23ba43a887491b461fb44f88361889216543478d0f053a1ffc68e809705a2247435483a5000e134439d880a859b0a7455e83030602343c3d38d1d1a722cb402389c10a7e09a4218840084a314343eb87c50a4504be1e682d081df296c51a812f0056183c51080ef04a205f45004251944228040da86cc81df2804196832b06420cbc07784f7148d06d617f83051a4103be510825101de05ec67a81b5023628c2077cabd154e1b2c2d48a210cd60c0c4f580ef02da2d340b780810b261d442708b830b760a5428c8ef684a319ac32e8abd0b521b94510830105fe094416689e501de051c18c85191dee0a540e6806a81df19ac32e86e5036a0a5407742cd82f633d40da811b145e08a44e34251957a1654335865d0b521b945a68251036a03bc14a803f1e050946510817b13b106d60218f02825f28d40da802b0c1e19ac32e82ff14b6288455e85a9025e290412881df059a0a540bf817b0dca105c1b0848b0d961cb45038309128d0d8620b89af124e255a166c30105fe24fc49e836d06f225044d7892684a329d40a38abd14421654128836113b216a4335865d02fe1b9420b82cd0f2236343cb85b5145e1464477436186060c0414b826101122762128cabd01021d442708da30b6e0944169412f957a00ac1b0812f0b2a293a1b0c30105fe0dc43d0872d124e0d841bc837f11e10d8618082ff12860e44479412f860204bc1b0894d0e5a253a1b0c12f06c20f4c1b1839f07522554392896487a71cac3938954873f04bc1b0839f07a635544ab43d38e4a1abc6aa896686c71c14396872112b20f4c1b187fc873f1ebc40183d312aa1cac1cf43d38e0a26bc27b850e873f1c1447c89630966143a1b0c2ff128a1cb44a3412f86020bfc0978943073e0f4c4a486ab06c21eb440489470e42252c2758a1687a71c9c4a34363900a13ac50a412f944206ec55e87050c1e0d044a8839f07a61eec3de87ab100a1f1c09786c30e3a1c9c2db8833106a25943ee8363088e2852097cabd0e0a00ac196832b06420cbc52784490962291c28784cb107220ec47d8a11025e30a2258cd55107220ec47d84b1185125461808a210376272c4a883410e0a27a4390895309d6285c6c38f0e93d30c044a749cb8e4e253a1b8c30105fe272c1b88e0093970c0417f88f106da23ca4d7c72d0e4e255a493c72b12c5122e18082ff128a0de44a6441786020bfc70d825186020bfc1b98385128506d6015864b0b522af45528a3b06560c8418082ff1c460f9464085c5079a25144a6837912ad00ae0da802b07fa296a0dac9fd082e2e34015860f091609442d48abd152229ec4f481b500a23cc2128c66f0cba14d404882bd065a0c844938def04a1249e337832d171a156432e83210d4a249c535448b9cfa27c220bc02b14d6105c18183011bbe17e42ff8dc113ed105e015848b13c2105c4d7448b93fa00ac307848b157a27cc54889e91a65122e4fe802b0c1e122c54889e91a66270a245c02b1cfa27f418183010826272c4fc8d6f0092122c3a449fd969228d20dac5a9157a0c0c17f8223045628b401e81b5040d27d673e8dac93e72af44e148ef8082317a015c02b0def1b3452d448b9a1e23bc245463d937a1bdc52d402b8c6a2a5c31d863d0c1e00ac01e824718be14641818301146a23bc53c8a410d8e0f346f885ba805718ec31e860f005602844f989dd147527ce78e83030602377c14b89dd14f62a944fa89859902344c1e6898493bb02b4510402b8c7a18d431d802b1e3a2a5c18183011bbe39f414b85ff0bfa39744ee89fd0e92343c18183051e662a0c4f9844b0916025c023818b09e23d3426f8a7e93fb288417f83051e0a27f2799c7491a1e344c4f84e5d9476278453d8a2d1e6627d2015cf1d152e0c0c180802b1bbe39f414b8a4d1476278453d89f51cba238223ec3f3084e131c23e4f518d822aea101c59704053d3e35d8d1e9e9b10cc0144f4b880e326a734c0391b392e7621384350bb1257601182688f3f109421484de82b3322c64284f1190103861a580e112b905563cf815502b205a45ce41558f3e0552581c42b1cd12bde14f8ca6934f0a0470f49a197e6321c0ab8b3692c31a4c34a872e92bf14bc2c846c98d921fcc64446c98d921b1c65945658aca269c2b489608adb14642b6479f92be1e7c57b815b16051e7e0a9879e92bf059c0ac495d8636196c0684927924e15842b7895e924f26842b4895c8adb20dc44d856d1119239e47384cf124d3c5635b8f149e232b34637861518c92b36316861719551d863b0827504ee2ca2076c0ed159934b60178d2c9df305e474c4cf18b3a0a2415081d70baa175c299852b15d2))) (q (q (ReplayFast.packedGroup 6 0x158e318862f18c9094e12985630ace226a30cc7d51135159e2ae86a10c320d4c43a85671055158e129855d086a109c34f87088abf157c2b188308e13094c2fe855f113517f61e285410bfa1f5a30cc3570d4117f62ae83f31136219444686311016172c51a8a370ff1102634a86b115750e461a0839084a7094c20485618ac22232204ca1d04a618621c0c3811875094e2e082530aba1e5c2b4883684a7094c4028b1d0b7a10243eb842f91421c2445144098bfa3152129c805163a17042ae85410fae10d401383f104a61024631842f07e230fc111860f0a7e157421a842d0c1a0a5c6488d35069e2cbc0568c1907a221da416c65516522c841368b18885f17f413144098a82201458e87d70aba16f42e08435004e098c2fe8c91069e10bc2048c64885f10bc2ae8253105a02b4204887707a2306a416c82d08122cc2416c26f08123102402c55d0a8219323cbc3f5004e006c2ed85398cfa14e22a0c541004e0b8473746198ac215a44164541857a0c0c21387d7100a1e5c1428b6b0a8210b4678454187e20fd42aa8a5714de29dc2a0861911251e5e4028797086a18e4213869e8d4310d42138d670d4219f42e8479787e2201415e8303085a10d431c830d1176232445987969193109c31c8bbc91771f5c31c8435084e175c1748864916710d421383f5085a278c3588d64900b190c3eb8435085a20143498a5f061a29dc30e889a90cb1ff444d48058c8610d421388051ced20ee4508713113520e602e8ecb159d201615e8303100920d6405889a90671c444324805900a10d4013828504cd202e43b870f11452016321842707e61adc6b58bbc9007200c38787151149200e44f870b11391ff643b871511411fe65b586b112591f5e1f88ca1080e32b23eac567106d1f1e10c855a8f8b1a1c10647bd880e32823ddc41319891ebe2308e2c8f5b117c62847ab91fe3a4c48147a782ce097234ec4a10d391e861b482a081e7130407984c68f3703e468080f4860b0c14067892c8f330c9418d89328f2f087c67b86028e7714bc39d8797194d1ca639483a48f2f14bc01e829e8e7700f429787008e4b128c4964701853e1064568414392ba050a37ec61704ee03bc14e80011a611a8e358867b0e361b7a33bc3b105ba19860e78e18819b015406645fb894e118458445458cee078417c8ec90a890b8e1a782e307c9151615f8a328a8719f4330451f868a143410a81e50cf20be43cc879d0faa1f243c385430a8a147c11882130b2a113c1628acb17ba16da2fac1cd038e239a2e3c8ab0809134e0118dde87d30d4c3514377839e0fa2178c2f3076a1c9417883e5064a0ddc33386bb0d72134c6c08329039e071c2fa8a0b0b8e192c32685c10b19171e35d85fd0bf61e5c6fb44d38bee1c042ad83f108b210e42e3864a86ef0bcc1da87250652073c505873b05e60ed439282f11b020ca40e781c70bea282c46682f30e4a0ed450582f11b020ca40e781b90dfa1bfc0e385f511761e5c2ee845f076a1c941f2833f14161cb434a802b151237dc2698f4f06ee235c34488d086ef0ddc4644797811a171c3b943778a861f5c3cd81e50cf20be41bb88b28e771bf42fb88de8beb1af46ad87df03721bf46ec84a7002e007401285f5011a33fc6bd472d868e0f9210fc603043e1822395c5ab144d1c762cb86350c05107e2388473083d19460fe8d4e8a4b0f2c0b08a048a4314843288524885f10bc4c046f787763022375cec70c8226945ac415182a2059c5f2400d9a1e16543d2800d1a391b963168abc8d9b18e4786442f92ee1c2c4bf43bb893a10bc1dd46af875e0ec46ef42658516167423182b71492099400f8027013e04f42874349851610fc2ce85d900823a6c62a82a103ae31841598ed5041e05d41a486ad8d0e0c6a355c6b31bcd135621e808e8583135446a421384260b04118468f879a09b416843fd8b2a0ff2338c2771a2a1f743f28d0f0ea6347400088e08cdf0a147418d288ccb09c462e465d84e208a4092463d88d6134c256455395d2175a287c59d087e10e2089c1110225132e2408404896701ec6f1445588aa0a7437585f28963018c2a9840089170a4c593444798e63452218c6411d01049630b89d2800f0a7431687dd0fca001c3d383c70ffe1c441684105820a049220bc27d1ba50ff63088b5687b3117c31b8e2687a7010c33843a98e363c2a1d2c3530d410e7e1de8dfe872319dc1c282f881ff0d3434080ff14190dfe33f8358865b1a045094111822223aa195c67f13510966234825886071bdc17bca3501663c2216dc6f315310b360e68996812f0304696402b812e28d4015826b1c460b340158a9704e228a2166c02b04d6388c01582cd04ee036a166c2db059a00ac135830305fe0cac2c082f7041d0cae015826b06060bfc10382f780822762166c097005609ac196832104aa0b3216dc02b04d600f471c824705b600ac04b826b13ea192216dce3100550b36337865d05fe14d41044097921e2a5c04b802b145209ec5204097812e25c452d89d9144202ac71b4097921e00ac135866f0cba0c0c18082ff0a6a0b6c104402b812e0cac05482cd157a270c54b864315220f641668a97012e0cac015864305ed0dc623081a31bd50b3604b82cd06560294055804514490d8e3fc8dd285b70b6c130432b94b6025c19580b114410cae1b183fd059a) (ReplayFast.packedGroup 6 0x34f405b42c98fae0bc421742c7933227ba129c2eb086a009c119c2df04c503ee1fa83f10aa9023e1f8808f065203ec1fa83f1011e0ba4129855901a63cdc11988931b02208401284330652071c09f8435004e268416382d70ada1dda163c55f0c32222c33e83a484670ba4327408f81a6023c179864e811f10d4013857101a6109c00d8f371b0221240478761164231b413f8c5c845f20f4447838d10c5078644585b3113903ee05688b481a70784069854101f608bc1d883770866006c01283e7190e323c6c081c706a60d1c07a813f17762fcc0a98822845f03ec2a083e703c2034c07d82c906ae088c2a0801b00421a840e681cf00e62b5c05b8e9b045d034e07d8541086a009c06983470d4d034e2a080fb04a60b1c0698635005610d4013830f0b8208cc19f843508660fcc19a83b5075e1b046b5433f8576098a119c30f01a617041ab82230c5e150407d83e704660b240538797067e09b4425433f87e23b8461f430f81a618d41fa83f10a8203ec129855b04660d5c111858c858f08cc069863501f60d5c111854107ea0fc42de82530ab61632119c72901f5034e07d8435084e034c2e8852d07d2034c41d87d681a703ec1ab82230a82109c00d80d306f208cc42583e7105a0afe0e6808e8467034c11980fb06a60b241ab854110920afc6478852846703ec1a982c906ae150416382c3191e2102069c0fb0a8210d401380d306a61a9a069c54101f6094c1ab82230b962dec0f085a9086a109c1fa842d07e21624119855b1db60ec4647872d06420cfc4f18861111a0fcc0f286790a421f4c39e830f01a611e4440423386ae03ec164854107ea0fc41da8cfd07ca0d4440782c3102d03ee213823301f6210c1ab834305920b1c43a802b086a009c133840b0bb222cc43b440b8afe21da1bcc02700362b9a1a1c0fb06ae0b241198843058e21d411181e1004e006c643826d188e176c43b429987ea0fc42fc8cdc846708cc07d851e84670a2c13582c901f60d5c11181e10b521f5c21a8433084e0fd4013801b085a0fc442c83430466172c2e2886f041a21d40f286790a420b0c30f8a29187e28ac58c87d3109e312c732873d04b62d2c621830f1b6a2d7a119c0fb10b20d5c11187d7086a109c013801b0466083431785c10d3e2192119c0fb10f20d5c1a182c903c216a421a842707e2202c43785d103ca311c61f8c3b0a4218d41bc87d318963104433840b0f12096c1198299109d202e07d87d70b822016432867d06b2204228fce7510ed0f4663183bf880e3192164c541059103ee2a080fb059331941f882c5880e318a07dc0fb0fae0b1438b871111490b161ab82c901f61f5c162871711390b1637482c506ae0b243eb83cd01f607841df85790afe1c5c44b888f0a3e39d443143bf8fae0dbe38b88a0858b078416287d681f707842a087d701f631ac162c3cd190d03ee1ab85410fae03ec1df82ff0d0e0f4455d86b10d6e20141628c5d06de21a2402c3c51016212c2e2889a87a328dc1e68a42877f0d5c111862f01f615043eb8435084e0fd421683bf100a290c3cb8c5d13c60f4460a880d023611dc440480d8036008403948058a821f5c21a842707ea10b41e68a3713c613e463340fb86ae088c2a087d7086a109c1fa801b07e610b401286930cf6346473a8d37064218bc4f1847501f620141e68ba7186a0c2442d48058446006c01080730f2f31745648229187518be013801b0a5e08321dfca35079a29021c0c7190e2220c4789883e86af0efc1c08d191a6e0d5c4064381877e0e0431783f507e21e5c4028f1319fa161a402c7d7100a20d638888a28f2f0efc3cb87d70b7a20d41df85cb0c5e14b421a83f5004e0fcc6ab8266900b1e5c1df882b10ee1ff61ab8d18877f1e5c3178871108e21dc3eb862f10e2211c1df87f991461c2c45043bf8a820e0443882170c5e1fe43eb8797108e219431a825b0ffa0a5c1df82bb05420a2c464880518762ca469a8c5c900b20141e680a718ca102c56248c987e2318c45dc3cd18fd21c63cb87d710561c5c41e43818f2e18bc438882b086a009c6fc8269070222cc41b43818fae20f41c087150fbe20c431a8f2891671a4c21a842707ea10b435b89e31cfd21c6317843507ea009c2168df904d221c434985850b06211c73286b71cfd21c63cb88770c5e1e5c21a802704c61f5c438880b1146226c38585c5114121c621a802704d21f5c3ef8f290c6a217638c889a908f10d421385850b061742417c80518ba0f4460a4805879a0f3c60847978a8210d40138797069e1a9a3fcc435084e175c2c08b9c8fab2af452d4797906e1ca62a083530e1310d401386a7991e15b41f246a1804210b40e3809e8c5f07842fecca707e23d2a2b6c3af04d115562fb855484a70c946a241e183c215b412985638ade2232129c435004e0fc42ae83f504a6158c0f088950aaa17e42e082628adb0784129855d112a0fd41f885439a2e20da0f0c55d07ea0fc40f08559064a1a9a1c0c83d0e1620fa0f0c55d1abe158c1298027003621742a185c50b7a356433d820b108e20bc39481e1070221c22a1c55d04a61f5c44b854311321c2c67788708a87094c44b8563086a109c2b388710a860bc42ec45678e2e1f5a2b1c5410fae158c2ae82530a820fd41f888931a2e156419283310d4215b42fe83e510e9094e3eb854104a6)) (q (ReplayFast.packedGroup 6 0x8be775823c842709fc6db41c780b235da0aac031191905260a4877481ff0fd41f8839281f7064c5e940f5875e1cb2069c43508660cd41d78f50811f03ec0a380ff045e03d40698233011e11dc442408f8fae034c047870b103603fc06982d6811f03fc047881106fe21b2069c213045e03fc34980fb028e023c06987d7086a10cc2138027003619ec0aa84c306fe071c55d86b7057e315c16f820d04d22044187823107010afe15f887b0e1a21d20e3c02b057e071a0a9c2c902a22ca40a98b0a85932ebc5cb815715fd03d610980ff01f6051c00d802501e908be10980ff01f6051c00d8025045e03d607e837f01e908be04782c9045e21e407f80fb028e034c3eb82330d910b2607f80fb028e034c21984270cf61ac420486dd064238d2117c0ff01f6051c06987d70866109c164837f09920b7438a822f01b621fa16ec0ff05ae0b2640d80fb028e03fc109801b004a03d411980d30fae1c5411780db102d08ce219842707e6132433f847a845f03ec1c587f2842739d407fc08f10ee1f5c07f836e83d31a141f98474838f00ac53888750c560c0a07fc08f0fae03fc43b41b98d0e364207fc8350d2a1ac442e802b15761a1444040fb8fae10d4213802701fe0b7417581c703d203ec1b784bf106a1a54358885d00563c4c55d82c904820bb207dc22f03d2071c0ef82eb011e034c3eb843507ea08cc29a86570d06219443088a10ff20d041c880fb03721e7444a88550f0e084c3288836842715a41094233845e071c013801b041e08340f482eb05ba03fc3eb8435084e08cc25f88350d6221740dc82e705db20bc77e87e284670fd41f881c7003608bc013820d1a2e07a444a888d0a1a218433c81df05d622841c8879d0f921584291422f8fae0bac0f480d3045e0dba0f4c1c701a6009c00d81e904660d0c16fc3f50cfa15fc29a423385d6034c3eb82330d460afe38c82f0846707a40e382eb0fae009c00d8233041a0afc33e871506b2205a119c7d705d6200c0e382dd01fe10d41fa83f30d020cb46ab817d1b7620ba0f4c7d7143a0bac11182ed038e1c5c15f41c7838e28340f4422f845e1f5a0f4c1c705d6034c3eb81e9045f1a1c5d8883483d31f5c1b782ea838f03fc04780d30fae071c11781e910ca036c45085b305bd07a611782eb0fae21743eb82eb045e03fc16e84bf038e034c430823303ca07a441b884b05ce0a540bf882e846720d42138c3b079e0db460688691dfa1f7a117c2eb01a61f5c117867b04661a8c1768d850e2220fa176c2eb0fae1ff417642f18e22227a176c719106108ce117867b038e0bac06987d7046219ac36f42318cf61a4c55d86a30d6e20cc0f28c3b06da1c44435422f838e146417580d30fae0bb443183410cf208cc41e822f03ca15bc62482f10af2225c10a850d0a461f4c39e878905f20f3411842f1907a079444e8629188108ce11982ea85db159c17541c785d6023c06987d706520bb419f81c705e10cfe4328837111a1604095432987ea0c3c6a4888c861f071c38886a311210bb617587d705da0bc638b888e85db0bac1a280ff011e034c3eb896d0256071c2ae886501b622843fc88610d8e06e442a854505bf0b7c42542eb811e034c1fa82eb05da0bc429d42ed85ba03fc047886f05da0ca443c42ed811e21dc04780d305da036c3eb86c705d60c3c50e882a861f0cfc61d42ed85d6023c06987d710ea0c3c43c88650b5a3124176882b067f0794506885885db023c3eb82ed1a7d0c3e386887b0d4621da175c08f10ee0cfc175830f05ba10cc21380270036130433f8e751b0a08321a1ce7504190bae047887905d61f5a19fc2dd01fe023c194c4bf10d90c3e04780d30fae0fd418786830dbe14d4358887b0e1a102c43a430f811e1f5c402808f01a6102c1fa853505e319f443b42ed8b0a0bae389887485bb1f5c06986c902aa0b7445042df81120bb414a42dd82aa206c16bc37f1105071e1fa81c6857f0afc33e835910350afe013801b1cea0834119c7d70e32287444e41c78cfa14ea0aac0d30dc503fe07f80d302aa1b8c412415581fe034c36487d681ff208c047881d01fe034c3eb87110d46209a07fc433084e006c1f980250992208c1bf8e750cfe03d423d408f85ae07340aa82d70466006c01281cf01ea023c73a889a811f10d416b8155003600940e780f5068e3a3417f8233011e034c3eb8027085a071c34a83b515761ddc1f286b105d20b7441d825b01fe15d430341c7868e034c3eb825b04660afc0e383e482ab034c219842707e6055437184c30d0a11ea0e3c42d1bf905563eb823310760b7c43f802508660b5c0e3813f0fae08cc41d835301a610d421681550162282c647860904b50b7e219867f08f905562198427098e0554389882485af10d4013832904c60b741f342c9804e006c34187c4857f10d421682998762398212dc25b0c52184c655425b9952187466342538b5a2112119c23304a60f9a119c23304b60d4c1758708846710d4013823304b6009c1a98435191e098a12dc25b086a009c119825b0532034c00d82bf05ae323c1a38e1d058e212a15fc25b086a2b7a14cc42700360afa12dc0d305d6192c14c86a10146096c3d8429985d6034c325808f05921b8c21a8433084e0fd401381cd039e130c3428d9105be0a1c29d86af04d20b8c14c858c85bf0bac00d8021052a) (ReplayFast.packedGroup 6 0x2b7216dc39105b511d622f83590b46099a21cc1d705dd0e5e36c89610dd507960f28396886b0aa408087df0c0910ce6b68ce7134510be2528328885b1184777442788820d5a19dc6411ce90cd619d83350362138a20fc46306b10ba623185970c6a0c34174440b934a0cfa204c45f0936373c21e83490b42060420f897887eb165c72143f3887a0fc62d18348873f0e7c63883cf18b90fa621e849b08c20ca21f2c7410ec6000a0a2ced31a26062c14b84d302890f8e0c5851487a7003c0f843bb88be275c6e743b19a720a746d4439388be0d3c1c943af8612000a1d2c43f0b3a348a1cfc3cb0fd5098e15b82628727117c1868d1f06510e4622f8342871f0a1479340cd852e375200dc01b01990e3600d87ae8713006c395438580361aaa1c0c01b073d044600d8110820b006c082437f8036143a076c01b01d90df600d8c0886f7006c1c743798036346a1bbc01b1dc50dbe00d83d2840b006c102436d80362f421aec01b1d810d6600d8df286af006c74f4353803636ba1a7c01b0d650d2600d8f068687006c2d5434180363b6219fc01b1a510cbe00d847e83ff006c0ff4329803610e2014c01b0051078600d859700a6118c60482b708ca04f46ef821d0c0e183431b83c109ae0782190c01b00a6075c1448c5518020f4a174c01b0c6a165c21d8c0905d20eec32c8547131a145a17cc01b1dc90bce31f8afc85e3128c6b54113803631540eb8c0105620d741cf811284cf25bc13340058a3a08ac00240998036010462a82a103ae0d2404e80990a1e00a435f846f12590bbe2ce855285db1a5c6e142eb89363812174c01b0b2e118c21d86f71cc900162dd8005070a0b4a172c65b09590b563678e588587103c5574219843215dc67b427b803619ba0dbce5113f5037e3448a9c81b3060459384a10036032401f813f1a9606dc6168dfa8007037c00180d884a7121461c41fd8e3633ea0f4c56519d215aa0f0c01b0f663d0437f412d829638fc48840ff8586344a075c027186a023e13a8c3a804f09ec33240218512176200dc0eb07e2008400d8c99080e329200dc4ef003500962ca80070b6900861a08025011e1c841f983f111120dec40c401b8036101c0f0401b804e0be405380ad0166023c096802500360fcc01083f11936318c5b88b2f0c8218ec06d8c9f0dfa088c039834106f603fa0f0c12d004e329c219842d011e373c012802b06821c84378888115761a240f0835909b50786012808f0e4218ec655864101b6191c63283f507e60fc422183370ab60be42c680ad014e088c59886fd16e504b6013812d194a0fcc1f88487004a023c219842709ca2224651872710260724263412d89d60fc4084c407193103fe3908888804f0fc460c840718350096012808f004e220443e871b0641009e012888101d617f4047869b004d03ae1f880d38826094a013c693004a009c04783f307e22aec06986f1090e21f2069c42d004e1a4c55d808f0e660d4c06986a501fe0424075812d0cee1f42084c2f30cc103ae047873306a61a9407f81cf021203ac2ba81e105d20d0a075c67701d504b61f88ebf193d03fe190881281d70bc442982f105da215a012c3f1004e009452b840714bd009e1f88a4d14b500960478025025a2aec368802707e611ec17c8433084e006c01084c701d605f403981fd0e6e034c1778a8c804f04b4012802703d2101c52d8a5f01fd07a61f88a5714a603fe55d82eb110d009e012808f086a391c084812d085a0fc401380ff14ae325455d84130c5a185436885fd18c6327c16a81e081ff0094013808f086a391c08483f3025a11ec17c843300360084216840d080e17f452f824d15761b440f482e51e221bbc3e886c10c06087c1db80ff1d563352172c2f9025a023c01286d100420fcc23d81e10866109c00d82e500e603ac26342d585aa1f42175c08f07e610b41f884870886043c3788dea83d3023c19486ef0e5d04b617c8025011e10d434286890cfe391c17585fd0b2201c40848357103504261f8898e804f296c3728302804b10d421383f307e207a419f84750ba219fc01280271e2e3272013c32f114100961f984750cfe109c21a81e9067e1744096802700360094106856b0b22311c6608109111900961f984750cfe07a423b808f003600940388e8d0e6e1cbc177834f039a0ed41f14359838a20621abc8170b5a2052179c435084e0bcc17485d686a30c9c72a434785e636021a2cabd14590d0e21a83f5085a0fc433b8e190c1237d2175c3f507e215742b1854305d50d06219842d06421362194c5910652161a19fc3f318f90bc619f82f1113d0cfe2f285e9112504b61f9868d08e9042608481e510be16b44314109907a16b44184087991204b40848086865f226c2d6888c83fb160c0fe432987ea0fc43e3432188660fcc21683f1090e110c08784de861f0edc15042eb8ac22252129c40d192907f621a842707ea0bac33e81fd0bae14d20f0c1e1109a094c42441e183c216c42d7888e85f30fc441c42f18bc62262176c5e110a10bae1fa853884d300dc13442e7886e3bfa11ec32f0479034e1da80d285bf10fc54d42dd87120df2109c70f1359040e019821281c3040c07042c188d60b0216bc45b09610b2630a85f083531cd40d442bf885227fa134c2790efd08f61938dc8846710ac766404583760112118c5130e61))))) (q (q (q (ReplayFast.packedGroup 6 0x9a60db8f1d09ee09262098cb0820318e414281011ab637f210ecf1d0433104c59b41b7802632540db801305f213ac64c42038026325400981d58826326a0dbc013192a004c27b8c96833b104c62341698b2e117c15f8328828b0c243d38269036e1d320a1c34f1ac5036621d84a106f9021601e811b15f605bc4b9819d03a9004e0428013015e3b5a042c013147a158c20380d90a3e021400982bd06062dcc0a181ab050a1e8a0a1c63905520a1473782ed0202007c0ed87cd08ca356c550824907b903660a184071902080c5e5851f188209e412e80d90a721d2206cc40701b21d2468781688287101c5988013057a0c0c1fb821d010a050c21d84a106fa138a0a1c143080e32040a28161183505162038c81028a09e46204145810a101c6408013057a0c0c06c87510e921ed46878d13052e128421d863907ee165c1428ac304f60514366852d0a4e0d6c36184a507320864759414380260af418183f7043a021400982bd06060fdc25081731d8e066421d86390b2e0aa41428ac31cde050c366852d0a4e076c1b284a50d2e086419e83db05e9021600983f7010a147a174c74901b1080e009840701663b0a042c63905520a1421a81010fbe37f410180850a21036604180351881021678a821905e901b60208ef3010a01b41a9401381b2004c472851e84c7075c1448ae90ba507860ad8b0c81b3004c21f851f0b2e036422f83290946078206cc0d90096101c0a741e18c6a165c22f830d087e2eac14581e08027004c2b141e1872235ac71240d98026101c21d826303c212841be82e9087612841be8af302f20de45b08b6707ee151c06c8b5d0a8a320418483cb02be0bbc4898351091a245a177c43b063a1a3436d84c883c3098c009840703c22c8c1328b6685d3101c2b041e18026098c0f082e9080e09942b042e9880e2bcc55789e105d223d20f0c2630026101c0f082c39902165c21d8349015a02841458b5d16c22d540d98b891e4e063c13684d683c3101c1fb8af313c20ba421d81e084c7004c20382c316460bbc29e826285df101c16185970876004c591834918ea01440488bdf1cc61d5c3b683870a4618d47a482ee870f02b46098aa9070e2ea2161c01305863b5c29e8562858702442a080bb00261504161817f05de18d428f4541812210ec00984070b2e158c05683490366150407d84f48a83101c00985631902165c21d8349012202b40d98c5317fe30ac136818d077d13d664080ad05160efc79384f48a7b00e477c44f584da303c27a8c58877f00e41df8e9885df10ec1458e9900320bba26bc4d707ce24c414580b8877f0a2c7938d8109ae24c207dc19101f50d160a881571735004e76b8013077e150429e83450a86147a2a9c0331b55150e20385a90faa329452f80790a862ed40be86eb0aa5150e652854317da12840b98ec70aa713b46564543994a108c6bc454180f602e429ec4071dae004c28b85a90faa0ba21a2ced705f2004a08ac111091901e61398c808027101c632851f00f20d14009840714be04521a2c5a91d9e0d1229dc53d183501e603c80130076147c4f687491a1e138c769818b07da046c4b98539080e150229ccd0f1a260a5c02884510f8218d42cb845f1ba2181a1f6c07b017105a6028840718363a9465241158962310203cc0a70096101c60d82b709de140465283d91959012e2038ca28027101c651840718ca101c03c801300963c843a48d0f1a2602440b482970ea21ed4019805100f601d42cb83ed18aa3104137811517da320405c814f080e129c59f8145195a0d6c49c407980f23b5a0a7c4e5194901e6009804b1e421d24685840716e601e43fa8bec80f3101c0538c1b1e5a14e2009c4071946004c20380790586053c131c40f158d053e2aa8407029e098c6528f2f17d9098e21f851f0c6a165c203845f07220c3419484a30ab5053e28f8555087e239431a840706f23b8429d817105160e942968c81063a05ac3f340798026158c02580ad080e01e4028845117da053c60d4079887e101c05683790a75012e2038bb48027101c2a1855f0aa6159c2aa8561080e0fb4770803715a22fb4632804b00f2030411480130e8201a2009c0370b2e004c0e9828b04c5159e2a982c28ac7101c598455f8aa60b0c203855f0ac3103c559455f887e147c31a8597080e118c1be830d095212ac2adca5b0ab335ac1d242c3880e0b0a2aac407081e2ada2a9c40716e6101c0508b308a8f029c0568af28a8b2d440508b008a87147c20388e51661148e203852318ed15062118bec8a77306c29cc4e9194914d67928e9a8a47104456345218bfe099c194451f880e145e2068ca68a270c1c1ce450f9abe3872286c0c900510b961a782e50dc1138e2038b7289b31dbc70144d799020e7c6188c12871b0df41c6872489a709fc13b8c5c898714bc56144c1886e033225fc5970c6e180a1fac43b0c6e0fd2258c03d02270a24089430b802e0c2a217c59b085d12b615b83d8843b10ec2cb863905520a145de8a490d9a3c9c341821d03ba1296154810107263a1a243c49f065111fe6928ae88817102c561447d8612059c00144218d9610845a643d98b2e0f6208ac495022a03041ad8738819b014468787c1019a0252191c2b11b65023e0eb82870072091c1058e0f0a620c6c3cc8323057635042268e1e804f009c04744798de6) (q (ReplayFast.packedGroup 6 0x36401e811300e20a2470e411386ea0f6c080805901b200f4063853303b2044c0c381c3077e1a4421485cd1c3a07fc6a181110df62c7a089c0d908b6016412a8597055a388c089824303fe37046a1811108da095c58f8f1f125a129c1b381408227036401e8e1c8223116c02c8255007a01cc6a181f7022208da080c37501b209a422d837500b2095406c83c10226116c1ba80d9018e14cc08085970532198417f81cd07b10bfe01e879a8227044c1ba80d904d3016422d825505fd05be79e8c808227116c1ba805904aa03641e0826907b605bc06c82ad018e044c2e4843882270dd4156845b00b2095408943db81b204041ecce67017109a622d837500b2095406c8269078300ac258426981b2031c1ba845b00b209541e0828904d2044e06c803d1e1a36c40894135826a32021e0c0d906ea00f4063853303b21e6c29b87370b96172421c83bf88b6016412a869106a10ef635f8b8a873f073405e40e581ca08121c7c01718650cbe02c845b0bee0cbc2024291852232021bec2890411095e16e8256818f0e3c1be80c701b20dd401e82430d5a0ae20a1c5c50b86050c104437d86fa116c1ba80d905870b0c6e0438f86ea036401e8e7286fb036414485d286eb03640808e67016d0b0e2fc8c54842f104c64340c781b2031c015821708b6016425882558d322eb210bc0d905860c44080837504aa085c62a437581b2010c73942ff85fe12c217cc7370dde396215cc1d70512083a063c45b0b2e0c3406c82c305fe12c4063859708b60b7415c8101016d07860f08c80818f0364161831105fe116c2cb830d05f2031c16b833c85f30b0c17f80d90622116c2cb830d1156010c01481d701b10b761e083bd0c110b0e06c80430c4a0ab614480d885230a445a0816b16010a460b68167178907865fe81e1168109a62e4834f1ac9099631c82ad1db61bd46b0406b84ca01ac16e898b06ea2642109c707132a084c4cd4265878a261c0354101947a03660098269192a036408082c30522165c588843f15d6099417c4291857a0c0c14842c382020df45d582c286fb03641348ad101b2106457b426981b209a40098acf00ba09a62cb81010b522af4134829104ca036421f8aeb16220be61458267003202ec0bf8e9884cb09940804291887e2bac22d82f90b2e18e414886cd061a3c9c4f185511e710b0e1be843f15d6116c2cb854b05861c7400f87df17450b9631b82e486fb10fc57584a90956116c2cb8635061a156218ec50318e10bb62358d428587116c2a5871d080a1aec31e41758baa35945e4403f807e05d46ce410182020bb406c831d058602da1a8cb8515d50b0e53e82c2863b3cac16142e980be39b405e413982722b42161c10101b22b44080813885830b041dc410181b2004c20a8acf01b2040405b826908760b0a080c10104d10b0e1dc837d00be0b06160846482030be4080426981b209a420a8ad284d3104c20a826901b2139c22d8ad70a962b5438e84fd08f109a606c8013036f105456740d9836e028418e8351058606dc17c80d905d23c7413480a917da32946328c41194e052c0c7803504de08ac04187510e92368c3c18d0b17c23ad4656800f1bda0fd21a8c26918820c74174835103760b0c78e8269036e09bc6518ca70a7613a41158751194a368c5f084ad19590d4613481b70152319218ec26916610ba60db8269014e306a161c2ed04d30b0c1348f1d082613cc65c82f906a10b0e13481b708263c740538c2084d306dc161801304d20be464b8e95056e004c1ec8501194109a600982c304d23a52161c0a7036d0afe59984e7166909ee2798c6884d313cc64c423b878a36920dbc1b7057e09ec11d869d063a0ba405782f9036609a45ed8b6118a630dc0c684f484d30afc13d823b0d3a0ba4057826905862d9a134c1b7057e09ec11d869d063a0ba417c82690366063464082f9015e0a2c1df8f27164e09b41cf8c7502922ea2134c2f9036632040578b5517be2ffc13682688203116c1c7810085d308ec1ed82f905d10f6e18e82bf04761a7413d8bed02962cc2174c27b188209ec5b982bf04761a7413d8c8117da2cc465282790f7e0ba211dc31d04f608ea18ec27b036e306a13dc2bf04f60afc2cb831d087e12ec0578f1d036e0f6c34e82f9093e06cc21a841309e632e221ac44b181a30846088c15183e08ac319826d01f63b9c14b828b170607cc49781db1ae211321a8c4ff19610c7615f845b07b60d7418e81b716b613cc5bb431d87b60be41a8831d08960afc1ed869d1e3a104c623857d006a32e45f988cb02960fde0048d1087bb00ec28643db857e3c7412484ff06390e4e78e8248870f104c65c4351843a0afa18ec1b7057e3c74177c41318410afe15f82ed8026325215fc1b70553141474a426983220efa0dbc0ad036e0aa434e82691e3a116c05982bf190231045988ca717da32b4632882d006a055c31883cd04561e5404142a984d22dcc13482a9194613e465642a9836e3c741348c8101662cc422d85970c6e0c346208ca718ca328c52d882d13da08ac0b687510e92368c1548bed0f7e32941ec86f3052e12fc10f82cb0aa20f1415a8da11e32048436a83930b9e22e2154cb3f029d09a6134827b036d09a60db826901661a7478e82a8857f016c19f42a984320be42098c4718d62fcc4d08cb9100e27b213dcf1d1051) (ReplayFast.packedGroup 6 0x36411d8b730366329414e843b0db22c1c4b085a90faa2fb4375814700f222da06cc013047632ac5b98ca508761b645838ca701b2186c14e845718822fb413781938456064c773423b84763292122c40d018d08f612b8e5e83f3319469c8b72821326ac040401d803a04242758c6482df10545624125839223fa00ec109003a13ac65440ff8c4218cc6638f1d19810076092801d01fe042420a84f3157d0496084816f003b091411e801d01fe32b40518ad116e6320413a817f087a381c6208229024a32ac0fc805c855714fc697401d848a007203acda30fda343c0fd401d81fe042411e80bd016e00745f68c8105562cc40ab849715a209dc6e987491a161d44270807519562b3422985950f161e94008881f026e0e7c1b98872803b02dc0b987cb0942066c5e08ccf176a00745988c8102ce0da41b284650e062b3449584cf11d10aae15b8ce30f990a4e5e18a56846f09dc7744061846e018207fc245021203fc5b980a702dd03fe08480ff02dd066604880b882df13bc60d40ff821232b411e8293055603fc78e87f7159a066207fc24703ae00f464a811502de3c44592805b190202b4598827714b6297c14c8bed02e609a45da8ee902ce1d2447b8d0f01fd05be01e81d7022a02b4598816f053223644cf899d17da071434d8e8e8557329c313840d192a1fdc0cccc81015a2cc414c819917d90a663aa874908cd06660568b3114be05cc250822f0332033c5da848902ce2492149c109047a02b45988a5914ba31044f687510e92368c3f68d0f03f632ac0ff8f1d192a01447698e6303162fb4551817315ea0a4c5da41ff9882329c09586270a3a07fc03888dc852709bc640829502ce2c7c483428f848e3d0a002c627000909a60b9803d0236238c60b8663062a2d1a133c0011a39099620380c684c7071c70742578e6e0ed4397424589d6042211ec10909d608f2121c005190108f6084823b89ca328a002c275000908d619282ba83df08ac28e81ee844b1e2c3618076842b1b0c11d421189b2025a0ffc51d044907d60af84b6828b059c0a24109994a0e1c6348cbb194a07fc1088ca5042a07d40848f1d166a2ddc1028cbc842b32940ff80a703e9084605681f4840b1bf4111829d04ee19c428c858b0a7e2cb43f487ef0e961d7c10d420387a63aba100c29d165907fe0ff8ca482871d443f68da30e9229945bb8143197907fe2828c1e83f709dc30b8595053a115c33886fd1a3a1ffc69c875b123a17bc10a8901009a0eb418f41f988b6016c1ac41f797aa1d3a0fac41515a907a61458179094239a46cf80bb0dce026c1bf41399b1e008c09c41d9988227b43a88da30d1e32020d9c0131955063e74b847c82e30a1420541698a0613b465240e581ca10fc74d8171036503960728013031e076401e82a1051231541db8d0905763874739832500ae1a2c102816901920c6a0ecc0b7031f063c0ec828f0985063e07281d9051e2b0c39d81e918aa004c05982d9031e2bda0f4cd590a1d076607282a10d6e31546b18d6505b22d0a072ccf3087603662ce82890bad007e1878d088027039406c8013003e2bbc15541d58b3a098a013c2bd004d06ce1448438835b0d5c23a418f8aba07a20c3c36d064102665d58098827319a409c40d1860203420c2c43b0861037e34c80de82eb10dc13341698d0e349a0a1c61706c1050622482c880ef258471d400d80ee003209dc2730a4904e632f81ac8227039473d41118c3e1152080c24315c60d0207dc32d069a046c66a40e5803e080a068c6bf08de19ca063c1d51929007e06c801f018e3b7422d854b0e3a1ac431a859715f20c3429781d901a208f437982110b1239d433d8333099619ca068c63508b6165c2a58af90e3a0c342978d8303b23c2c1d4871f0c020be412282110906171a063c01f0c6a036414488ce803f036401f803d0d22007a010c1cd098d007e22d803f00b2095406c801f087607642cb89e30976127c24e892d004101b60368b77183e06345f8406d81f62d6c0c78b5280c3116c02c825505ae0484039403f853e04e200fc0d903b2116c2cb80c7087e3a6c1498aeb003e01645c680ad04aa00fc1bc816909460e440c28175125a19cc16f83150d0a050c0388652807f031c06c801f015a3a6c21f8aeb007e061409d87f6807f036405080ad171a10fc57582931d36116c2cb803f077a06cc030806d1e1a07ec197834708b6016412a8dc105ae26cc2fc83c31d560442036c45b00b20954575834f05da24b2030c293087e165c16f82e50ba9007e06c8597018e0a4c21f8aeb1d36007c0b883bd0625007e06c80d10a66031c21f8aeb05263a6c0ec8597003e01b405d805f17860e341a88185077a018431b85bd068e039403585091901018621f80d917862bac149845b0b2e175c1a7892d08d60ee200fc0d901a214cc0638e9b087e076422d8597057a18e40fa8303061a0d3c1a886731aca0614065801f0622081413288aa803f0364299843f08b607d41a782bd060607642cb8639061a19cc575846b07fe116c2cb8639061a0104149801f00c2081c11a82d90dea3b6a068c0c7087e0364020829308b6165c16f85d5069e18dc6b182b8818f04041ba80c70226036402c853306360c9c10081f90b2e0814068845b00b2095406c87a10609034606886691705044e1ba80d90226116c161411386ea))) (q (q (ReplayFast.packedGroup 6 0x20a063c0550a06029c5b9805500ee32041e680ad0366187c64a829d1a721d746d182d104e62cc204ac3cd0d1e0b441398b1a810b320426981f680ef01dc281805480ef31940568ca900ee2cc203cc4a102e6067c5f180791e3a11641d5407982e6067c5f18b1709420b0c75e86b7147e136a03bc05519021b1c13a83cd0c5601dc03c8085068a02043a884e11b461ed42dd82d3073a14641118355060e24dc62040859902015431586c7079a09d403b807902e62ed40b38921039e22c203cc0550c5600ec08d817d00f22fb40ab88b080f31c145258bd90cc6356c73a81b901ea084a03bc0550e0a1b8c03c897b052a01dc04281e080f31b8c1488077859a24a202bc40716c90156056809500f2015402b87bd08b20d7427b8cb680af015c04a80550b522af403c82c5018e142a02bc05700aa025403b8078818f016422c825501b901de02c845904aa16a455e8dc107fe121424082d5082613dc1ae8cb080e7104c6614057812a101c597809500aa015c13284071766393c27b859d15de325c61f8e4701b231fa02bc09500aa029c01d811b00ae101c0098c9f16e2101c0a28047853a18844f68d350e92088c6878073008e347202bc2650129015602b8c6d00ae015404a8079164231c403b82c500b2116412a8a35174e142c3c28dc1090a153c6d981a90d86134c77487511bd231ba03bc2c51e3a142a037c033167e1f3c0a8818b07ee035a02bc09500f2068402b8a97080e32cc64e8cc900b2116424d89b914e6104c1ff840119821214240806e80af0254053805700f2025431681a1014e101c03b8b33165e27644ed8af10936016422c89b908262cdc78e84011676280c2a7829d0242231a03bc095080e01e40d08055014e03ec24d80c700b211644dc8101169e27c411b875109c2104c5bc87851e3a1004242807716f9040624d84591372016412a81010f0a3c741028401090a120453a806f8a9e15240374101820203fc11b87510e92104c6d187ed1a1e330c5348a6d03f504062258b3f0f72062c07f8033046e0544688874d00121d9207fc4131775031e31680a714a62dc452b80c7040a327c22f86f319f235d42d1821f0242234a07dc407176e325c5318a6116ea08dc3a887490826368c3f68d0f196207ec78e8cb480ef153c112406f9b6601dc03789c880ab068403c8055012a31c4162805908b2095451a8c67093626e4209825318d5015e59e840719422dfc3dd82051e3a332a02ac055199201546458275012a18b408d803b0f7a1eec461828f0529015608d809500aa2ca4644862d080e00ec13b8c7f036a015a02ac1a1012a01e402a8b39080e327408d803b01f60a3c4ad40fb84e6101c64e8a4b052a2fd465980ff02ae05f44854055834201e404a805500b2116412a82750c5a046c01d88c3052a0a3c3488249093626e4080807280af0a544614055812a101c5978079012a292c203862d04ea2fac08d803b08ce055c3a884e10f6a293406388c3052a075c12380731c82015c02a8db303521b0c2db85bb0b26146410685910b160c1c07d871b0736069426e835b03a21e7c2218dc702fa049c3368cdc836b0a3c10b41279496117c1dd81cd024e0b6c0da8322834313dc04ac0ad012a319206ec78505b2370204acb31012a01e406e814703f2126c6408ec7034107e606e82c900f1037604a807901ba32b4053843b0db22c1c24d8ec702fa2c3c6408bed176a00cc791801303f1037604a81ff1902029c16b80dd16e50b66242848105ab152416a40dd802632ac13980810e921d346878e511a3a00040048013014e2ed406e8307061231041448c550fee007c1c742d58a9e36cc16a81a885af32041398013176a07e42a941ff80f2320404a8a4b023600ec1398013014e07fc6518b7319562fb424a80810ea21d243a78da31a1e342c69584b505ae0a7468e82cb00120dcc68641ff84e607fa04acc65012a2cc2164c1e114960a420d0c15702ce301c5258bce812b32b465482c900f2068404a42158076046c7a1409584ee320410a815702ce0b6430b8595053a115c15f8095000223846dc875107162e0216ccc0514962f3210ac27701021d442708da30fda32ac30b829d0f161ffc10a82d084a7094c3c242d784463d0a164c0a716e50b0e24d819f162e2c1c75e8d7e83ff029c04081f98e92343c65581f9192907de0b680810e9e34ac21041a1995207dc03c82c31e3a01e41dd8ca314b607fc3dc8cf90342018601e80608587029c5b98c8104ee2cfc64a8bed02ae0b0a0fbcca9190209cc2578079167e078404087511b4607dc78e845f024e0a5c2208ca705b6189c70841f7995209dc2578b3f1902078436582c917ee020424a81f6859332042578b3f03c209dc05382c316aa125436581f701010b0e3798451021202040c5874909821f3a15fc29d0c2e09cc3ab875d1b1a368c3c5838b05a107360e682da824f168c093877280f302b403c423b806a182a03cc07916420b0c03c801d002616a411d8abd057e2cf44ed8b3b166a1bac0a3817d02e62bfc58580c1014e1bb457842bf80f20afc11d42c380f2086411dc079166105165778c3e80f308ec03c801d0b522af4161814514ce32fc375817d0b3a2bbc5dc8c851c8e2e9406c8c44858701e4156c4eb070d08ee03c814509ee32ba0a2c4eb00f1036628c814480f3029c00e8cad18ca) (ReplayFast.packedGroup 6 0x31e4df8ad9018e2b04120804316de2b2428c827f063205840ab8abf045e2ae2063c5950c2a00d413e8f051b721d4436184e11b2614642d280c70217141455f40c7937e353423984710ce613ac2818ad5018e2b72080c27f0aa503fe0a88ea681f711747098b91027a0cfa079c64302e101fe36c864500fd03865b78b051c39037632186eb07c21cd206dc18f1ba503563238d47035103363a887ed05562cb2063c3e10c8e1bc439940958c1e18a400e407f8b3a39da03cc28503e501be02280ab157d016e321805a80c30f846be405b8482257c1968f0080ab185c595829d0fca0f1c1e4404f8e0a18ec00e404d8c2e0ec2023c22b0a3a308a015c4590685007e03a8236800b001402a801f00561904638850318c900ae056800518da007c62e802b1e3a31bc2ca80550c1e2c842698b4d18ce011c5d3803302ce154c3a68e5101ae11f405f87f71869011e01d811b051e01ba015c00507a1007e002850b18c90016053801f015a00ac2038005008e091c01e8055009a01e4597404d80aa007c00280470056101c123803d009a013c03c8b70809f2bbc06d8247007a01e413b840714a2295464f8c7f053a01d404082bf043501360158407008e3c7402d80548057011c056800500aa2dcc0158cab14ba29645988aef01b609dc03a88e10102000468e82bf190100ae0568b3116e6011c78e8c9500aa004c06d85a308a209dc31d8cad000a183c64083cd13260a5c1d3802b17da1f7c14c8467194a03343a4402b803e02b45988b73008e3c7464a80550026036c002860f04ee18ec6568c81079a264c14b83a703ae2c9452f803d005612840b9804f04d2329408a8d5b176a059c2fa891e808f007c02a8005007a013402a801f000a0184132801f00aa001401e804d008e015400f8061000901e63fb828f042a04640e48a3900f215cc185407980b237046f08259168901de1398277191101863fb80590056350c085806119f22c7a030c05908b60954030404d83ae00ac03b804d0c91013e02a863b00f1013621d859d0512315436c81131d3a0c3c15d85330a56387419c8325153e03cc7424005814e0012023c5171929001600f80ad00aa00140708095008e01340278b0f0c822cd42788b3c809f001400f80ad009a2cec578829d01c2015404a80470c9602b4163829509d62cd424d8459137237042bc8a0312d1013600280e1003e01540568095009e2c3c02386410c1e20b40378159009a01fc2818b7e80ff02b45f3807f0e9a39443a48d0f0ea2368c68e829d00120b441e68bbf189a01ce184816701a9013e02a801f015a00140708095008e192c05682c701b60a540278b5f16da27b43a68e5100de11f45a7404f8e0a0164056802b00de2f9c03f804f093611644dc82551b8215e42a781211189013e3a48d0f0ea21fb4270844b009a00346cc87ff0eb613440a1404d89d632f2023c055003e02b400280e1012a016430780770c921b6421d8b0f160e2464416804716322bc459d8b0b166e2cd414e8192808f195402384eb16ed011e48c8407015a01cc10b829d008e2f9c0a9807f0ea21d246d187830fda343c168891d0eb60e8c0ce8d0f1a3a0134027800b0eb624ec14e8dbf14d203ec65c40478076046c02380c702ae2f5a04ac4070c1e2cbc5b88c9f187e294452a89ed053a03741378dbf0ea2326c6d1864105a222ec650406f842a01bc2bd809481f71efc2678a1b17d22e7c2f987a903e21f6c48040e1803e01540568c4114b229745988b73000a32ac06e860f04de03843208cad01f62c3c14e8c81079a03640378bb481f72dcc655829d130a3252070c43b16e60a7422b860f00ee329c36c822b160e03bc7738bed00a2108c5878c9481bb036c03a89ec80df016401d811b02fa093410a8e8b0af62c7c6f0400580aa037420380051e3a016e31d85031941001605680dd043203744148013015a0a5402a82c7033a112c00f805500ee016c00980db015a27b43a8874d042e13846d187831ca200142758cb900de03fc59f811b02fa268445440dd815a004c02a82c701b6183c6208b31006a23843a884e11b461e0c06e8c951e3a090c65340dd966200d400980db11c21d2468787510f6a368c2708b730c1e344c14b85170c7632b40098c810ee61b1c1e6835b0b760794169408581c20c2a00fc0ad014e007c02a808516662dd406e80fb082632c43208503196d03ee65a8a6114c6007c2038c9700aa036c03a86fd046e088c10a8bb681bb007c04284070726325a068c407043a2cba063cda71275021627b801f815a029c5988055003e1c1403b860f16e602140098cab053a2bbc0ec40859662328c02a860f010a32a204ac4591b8101de32780130c99007e02a860f195a328c00f86410c7632a4655859516622d3464040758ea201d43a4401f814e329c5988ca314be01543078b7300ee004c655840d1b7e325462081d718aa0a84144859d0fee00f400f820b0a6614ac2df80d1065211640a74077966201546548c8104ee328c30781f680ab01dc02a8705063a319403bc0550a06031c03b805502d211641ae80ad00aa05a406e8095166201dc70680550c3e320416483cd01eb09cc3b58080812b029c5b98b3101ba01540b4861f012903760d98076818f031c16280c718c90366139803302ce282204ac29d19020b2413980950f221e3c3a58d0f04ce)) (q (ReplayFast.packedGroup 6 0x1e42070c0071661031622c849b065102e60038ca2812b001c0568ad0811f075c0768e1c80df162c19d858c800f1414003406d83b606b2012c3d7054a0bd2003c1711d2a001c6e284eb161e307a00ac23904be2fe2003c007002a009415e80051369009600380251369015e22c8401034e0ffa012c007011e31b2003c007004a015c0368505002a00f4203829300a60af40028a211d2a11740b78f1d051e1e146128d2f020e075c3fb837b00de30e460a8ba11e3e040421681ab094e1d2c14b814080db001c01280570a0a005402982bd000a18b46068e9505de288c50f89ed08ba3c743a887530802309427087ed0a7e11242ca878b06d62cb42f5850309d619d4354851b05361ba41fc8c1f101217ec17d8bd3093203141f7405780ae0052012c505004a05c400a8c1101522d6a012c007004a0054048805780f60af405c4025804a001c00a800501220fb2012c01500ae009409e801500ae08fc01e802500b20a044b58b6901c1015e00a8057000a067a02bc0570a0a005427580b3183d015e2828057004a005417b800700da005402c84590802153c3c284851e3a09540478c0d184a00d428185950c2a309c06a8db880db005405982ee80af3aa40034025880e318c04782a8800f00540c281a5028a0014012813f000e009400a8145000a06940c2813f00da05140d280150142015a003c007033901b600a8185004a05140028007034a01b40ba84f302ea025400a4175802a04fc74a4095812a04fe01c828f048e075c70781c7020b0d2c0824095880e13fc668406d80da00940038145012a06940c2813f036213cc0d88407012200541238039190a09d41e581af19ae0a1c6308e0f02ea2c9c2988b9512e906c60488015000a06bc74a413f834a00940368015030a091c0038145012a0a7409f84f3190a09d41e487911b1a111a09fc5dd034a00940488145002a00140c2813f1d2906be78e813f848e098c0d0406d80da001c0a2827a804b001c0d28145004a04fc279801501422dda09fc015000a02845ad402589d60092036c015028a00146084025800e05140c281a5012a32142258091002a00146348c1f01d613fc1e58407195e326402c8f1d197a0a7401289890a7e062c0368403094205e458f813e828b05140d241ad8a9e0a8c11041a5800e0d7a09ec03d027a0a3a0cec4071932005415e800509e63a520c2c007055905d621e828703ae38842d182390a4105be00a82bd02dd03463be81ee800f034400384f702e902e600280b882eb00540028c1c82df001417740d181a205160578014827b061409e40d1800e13dc599408f81660052003c49b000e117c0a2800701a20052003c171033a05d40038505184900ae143803904722c9c22c8059087a126c0eb802b011e05bc72584050d6a155c13083310899068601c82870472023a003c007002a0aa422c805902de1e12003c015055211640508dc10a7e067c2828006804b185414e82010fde0f1c3af82d1037e1d6a003c0270c2a10f46068a1f16b60a740128007040236643f487ef0d861d8c1e3875f1c8a0b3c68e81470302079c00480d71741067e2828c10833b0054057817481ab1b0c06a4185847e00f414081c71c3905d65898171802a050e0598004827b08fc01e896b0502379470e410b83ae0a1c0d640cd87d63a44717406f835e0acc6a94015882a01bc20a8171082a00540c285a30692140c56e8dbd053d005620a8171082a2b6c2248185002a05d422c80cd15620a7409e810b02862ab413b808104360afc5644143882a00540ba843d02fe3914361814304d609c426a80411581050e20a8ab1002a26ec0a181748217105408540cd830a126c22c841515b611244de89bf02ea005431682bd033a2ab47a28277052e033415782b3028e02f41b88b1503461ba42428141150a2b2c3a58d8d0fde3c147748d93078e2b0455a8519059e0c445c382230615067620a80a3021504f600a829d02ea1d243a58d0f001a1d6c248813c819b00540ba8277019a02020b7c041050e075c0b741938452064a0b7c16f0051064e113825111d9063e03a8d6e82eb101c0ba81b6830b105427b8ad282eb105456c84f715a62c3c0b8c4eb15a905be59382391e3d056611a8e8482a702fc601414f879a277a08dc45f0235051621e83588287001c6cc411998aa050c08c40ff8876116424d83290b3210bc0bf8ec705ce373c07f41438a5e33a469741218936117c19a82eb0f7218fc3798485090206c44e78120827b062c0a040e58c862e4c36c80e4825305f46a689791da1049e2ce843b093605f47358ea11c8a11c4369847e82430ecc399411b8de618ec30141198086315415c831106dd044e21e817f1c8a3c6c24d845f1b9e0e140898d7480ff10ec03f4115887e10bc1d282f106fd005600a816e822710f41a4859f08b605fc78d8e4504660e1424082ea81ff120411940c783ae0a24150833f02ea0d947384015882a0054058810a802b105400a806f880e2b3a00ac29f082a0c0c27b8ad314fa0a7c00a811315b1005656d806f02262ab40638ad9022a2b0405a812904820a042ca8615156a00cc7748db90ea21d3436184e11ca2364c07f851902e62c1c1048015098a109434689a907fd04565568ad9018e2ad4782874d1ca211f456440ff806603fc55c40c7955a031c089cb0f050a16740b4818515b9) (ReplayFast.packedGroup 6 0x4fa02dc091016900c60fb8189061222b418b8914801b00c40f4802d0376024403d807900b6003422b8e0d1aba1d5c3a5807d02da07da018c097001a0244002803101c2010429a800d0122177404940318166025c01881ee816705e404bc0b101c101be07080af01d9016e0a181bb012203fc006805b017206e40d681af01da025c0f78419036a01bc0d8817d0dd613b40db406f8376024403d8079001a00b420c81b50a5e016c0dc8e0d1cf21d643a1875d0fda01240d781ad05fa01a40c2822302e61bac0db81110a7e01bc1be40978376024403d805b001a01e4072803e8127167414482a118aa075c74e83b702b1018620c8cb8801b02440dd806100f603fc02d80970372071c0f78493001a1f7404940978162018603082bd000a071c07081cd039e063c076406183de02cc07681f703760244070802d0092071c0e781cd00b606e403c845704fe0a646e98363030a1d443a4874d052e1384687874311fa29141408bc7036e062c0ca843707c2375c0d884e502ce02e403481730742240a018c0310281016e078805b1b9a01840f480f1012206ec02d807b01fe076c6ed87570ec6025a0f4c14301d9076e61e818483ab02c40f7412796561b2c6ee40f180c202440dd805b00f603fc0a180ed038e376c3ab8d8d01272cac0fb406183de02c402dc14300b6024415e80b680b70c0c0dd809100f2050c01f81ef00c2190c297805b14960752030c1bb012203840a180ed00f209040e38093017201840fb4097812e06c2030c1c70b2a115c2ee8b4d04fe183c12d836300c206da049c0ed009209040d6845703ee09fc6e983630ea21d2414b84e11a1e20e463c809308b203c44d38bc7036e062c6f5842b1b2a191c02b87df1dfa0fec195858e808f09c402340d7805e035a047c043011d04961c187aa81e7243c079406d8026013a031c06300d904760ed8e9081bb19041cb400d88ae0032056c20b1c7a083a03cc13f0282038403c800503de27b43a48d0f1bb603b203cc14101c202b415e8303024a047406e80b3036a190c01a845703ee05b413c8f350e92343c07680491aba34440d6829703160a1473780790032076c09383651ada25ca093c35b030a1f7c5b185e70bbe25f206ec0b301da071c0fb8595039a073c024803508ae05b413c8f350ea21d243a6874f09c21ed468787431a56357468886cb0d8a037409385b9030a0d541d08a4b032a06e2056c0ad0361049e024806881bb1b2c24a84b4815b0384056814101de1d3472880dc824b02b405c411d88320762077c20504ba07da06ec205075e07da056c13f02fe0494056817d01ba05e4024814103de19741378229038e1f540d680ef0dd6187c0db40dd82fe04940568457057a0c0c0ec8141035a03740e3827d082e1d443a4805d09c2343c6b9818b15ea06140ff811d036e31e40fb411d88b2126c0be83e11372015c0e8811d115503760be80dd024e078e0b481b683b302cc0764127835a0a14525812682f300140764125824a05e40a080ed006207ba092c17902fe06c4056813f0282076421d8643050a2ef40fb8e8904f2059c18481251179076622b80ed038e105c3a4874d1a1e39446b9818b031a01cc0fb418d817e0304551818482ff05e401f4073806a01ca0bcc179000a04fa0bcc0b3027d05d607f80e1002a05d2018c031009208a439f4175837605d40bc8ec5164d05e60dd80bb0376048c0a081f702f20a0c0d881f502be24d474488a9114e078c4574175837602ec7a381b101da03163e18184802b02bc01c8015005501363da8e52805707dc0e381ef1d3205e40ba8184802b00e405781f708ae10f42ee8f1103de03ac14e83cb009a26240df818b032206340dc8185002a0312000c001005606ca0bac3cb031a05340ec402b807e06d405781ef048a05fc74d8179028e07dc1e580af0bba07640c8818d005605d20ecc41d0eb505fe05781ef048a07dc1e5861b053a115c2ee81c704ea26240c8802b037100060d9817f000206d40fb8457037607bc14e861b028208ac1368ee7031a07a40c2400182fe06d40a081ef0002071a0bfc0af007d051619b8557091d034650783d51c390006115861b04e2034400080ee81a308ac14e861b04e20342080c36517b103fe05680b88097012c0b740ad827e04040708207036602b441c80b101fe01240f78ddb0eb21d0c0bf8e9b028200c4114806881ff05fc05685dd03f626f437580ff028a13b40ec4207815a15340d9809502fe10f405881ef0cba381c0a04135881e2cba003c0070269081600382908403001c72d41ff800e108a0fdc007138907e60038a8683ef001c64041f3800e2c320f8c00719d507be0038c6483cf001c66d41e5800e33820f0c00719b107660038ae4839f001c52c41cd800e29720e3c007195106fe0038c948373001c65241b7800e32b20dac007194d06ce0038b728363001c5da41af800e296a0d6c00714bd069e0038bc4834b001c580419f800e32aa0cec00719bd06160038bec82eb001c5ff4171800e31da0b7c007199905160038aec8283001c6204129800e2e3a078c0430482292c0be828103ae03c45b7820711c614c429483111c9219cc6dd8d4f1da23a4435e8e4507021e7a078c04314960a040eb812901e2081a080c101027f001c60d410181c202b457b80ad0e0103b60038ad081a303bc167800b01a2)))) (q (q (ReplayFast.packedGroup 6 0x106c0c2409584ee0252058c001009502be00085dd0095025e0dd80fe812b0204683878a8123119c0e3408f8c920072045c6570cce0da409c4065800a024c09f40559ca2035a025c1b3017200fe01f84fb015604fa01fc0b9007e012a013c1f7004e05940e3819f04ea0192013c1f7038e03b40138141033e08a402a407d8142038203cc099028101de0e38b2b033d012e27d813e807f00fc02580b880eb055c09b813306e6062c6e580f4809701b40cf81ef03ee00140258ad90b2a185c5a6404b83ee01dc6e9875109c22cac0e3403f807e01b405c81f7009611dc0f7828902da09cc46081c91209012e025804313aa2f0c02f8118807f00fc036c0a301c100fe01f804b800a20e201fc14100f607dc01f80ef0e9a394423e81b0807f00fc05c8185149613940dc403f800a00fc0fb8ebb0ea2368c13c859d1786117402f81af03de02e40bc822909f206dc32084e50372068c6768297055e0b2c1e2804a80cb2cac36583cb00aa1f841118e090a26383a02ac61716560f2c5fd40518c3e053a025c05106860ca42518d6b00961742028c4290f3e136c3788481090a35ac0d4804b8b4a3962024c013038d006e00d801c808f0f2c3658046805709d4097401f83ee1b8c1f380751245006e037804a800300040cf8013038e014403380550036007c0158049149605ec03281f700da0af413a803f01721b2c0a081850452056c2d1805d0a96046c37181b7121a246c1e6824f05c6248a036c01f03aa006a032c0650811012601580510092015400d801f03ee075403281410362044c1148309017207b40b583e48057015400d801f005601f4525817b03ee09d4045806d0d9601e40c2406d803e05ec0208f03149607e42d18e2106260ad4158806d1c15022e08981bd038a33d203ec0510056015400d801f00ca044c05c847703ee09d40d8816b050e042c045890480f3056c2d182871da22432037c60f0c560072036cd030865015602a801b00de01b40f140758d8e1b2c0f2406f8162007a02cc1b50a3a050202ac03f003e0014058801a80a3006c04a801e803702440288067016e01440338419003606d2028c01f02f2076400f402589420ca200fc13f004a004c000801f033d011e3138046803f007c02b403989de13ec0f0401f803e00e421e83f1012500e615e8198803f07bc01c80af003e038201cc025003600fa018ca3d02810096000819e803f071c0008039004a06c46cd874d1ca21d443c1814104fa007c27d80b9006206d428e820303ed00c6000819f1e3a00c40df404b8c4605c2012c1c7000200e4012801f06060004048819f03de06b40a0812b036a09f4782851d0e92343c27d80b9009606140a589110f7e06fc0dc845b0a0e06dc31f812105d61ee4379842b090a362416e821f0679012e01d817715ea12840c58ed3037e01642868c2d03ee05844844025838e00040128039833e00ae51e81ee804b007c000807b033e050478e80351e0a06fc751874900a206146878ed31d4a062c0dc8af5084d007e01f81ef0002067c00dc0ed001b103c53e81be80030034000813e802b097c1944001804a006c076800100de00e427d802b017100060e681cf00aa06c400d81ef0122007c070804b0172000402580b9003607bc02a81b1039e073400f80e1004a03b42ee80910342005202ac055012201bc03d84fb0172122c0ba406f803600340cc4055812201bc03d81c7009602e421e8c0b02e9012e025805503ed01be02581c7039e0734070827700ea018e040805b82c207da025c01b03dd0096033801b0122003405d401b803601bc03d800d00b5006e033802500f213ec0318aef027a071c025813d037e165401e823f05023874183807900de07dc0b0807d036e25ac01e823f05023874345851903ae06b415e82f7007a07dc13f8081021204b43a8818b032206142708af50372006c2dc879901a901f613f87b711f9018e01e823f050238740eb806f00f6003404880630ee20164756808f0209018e4b58281007a034411f81d70bba018c0e3859d1cde0334170856480c725ac28c807900de16a42ca8611018606c40ae87f104fe07da012c02500f2015e27d80b8804b00940378079036a06b40a0803500ae071c21d859d050a01fc32180f30baa175c0db85190d8605a40fb845902c209e41e781bf01061d443a4874d0f061ed46878e5107322444101835b030a2f640d8405781da06d412581ad057a0c0c03c806f001a3c143a48031037e0164031807d036200ec1268f43022e0cf402b81010309015e0d682bd0606052c3df81b90a0e015c0db407d80de01e40fb8f050e9a39443a48d0f035a0af4181810300e606dc00480571d4a06e2018cf050e92343c3a68e51006a3a8c769818503162bd40fb8201075e06c2012c09700de01f40698079001a03b405c803103ee01640378079028200d477a87491a1e115c6858801030a0f740ee855d0bba0fac0e981ad050a167408e890f04f202cc32280b50a3208c46828117023e088c012833c816b06b43ec85d3080a1b5436784e90ce612040dc40b380f214040db4031828202e40b1807b08ee00c40d8409780fa034c5878079012713bc0dc407d80de071c1fe814080df01e427d806f01c201f41468b27017101f60488175017101be03c84fb00de01e40708091017205d4020828d047203140d84079801a) (q (ReplayFast.packedGroup 6 0x126c0668461057a06b40d7850709be06dc3ef86f10ce60ddc72481dd0395003607081f702c20f2c005c18b038100260668d690125000e09f81f7001203b4184815f006e000c3b3874f019a09b4041807c80130c240af803704da08a4004800303d61d9c005874500d1001609f8005001a03b40708015003206c401781f700e207bc01c8027028208a4184800903d6002c00780691cae3aba004c7810f061d9c3a38eaf001207b2013c00d01c207dc00281b903de0f2c0a48185008206b40668287152a026411c8027017100e60f781ad019a09d41368079038d006600a813f00e200e40fb81ef007606e400c8185000a03b400680e104ea0f2c27480b9164e011c1698229050e0502023c7930ef6320a01cc00d01c2071c1458b270169006600680e1155600e200ac00d01c2033402c8073001a038403881ef002a00640668461094e07dc0f7827506fe071a00ac051019a00340708059001a038400a8089008d00560668461001a03840d584a7011238ac046801480e7003407080cd15260062038c0cd014a016e00680e080b302940f74051800a048c4604019808e04fc0c28019057a0034070800501da07dc1e5801f00b2071c0138acd04ea02e421e8181093606c4028814102460a1c46188bf1de2192a028c3cb045205541698da30ed1011e09f818500320034070805100b6007e0fb804904ea004c09f83cb057a03341f982b7152a02e400f87ad0282011c0da405b827e07dc1e5800d01c20014076805b028208a413682d30f221d8c0aa81b11c2e009c05c843d18f5016e0208e9b050e009c26a80b880a30af40668461035a06bc3078051033e3c4430d81c7022a06d2028c02b036e183c61780cc805718ac30f8049033d00660a681f6801b001403d800d017a00340f7800501da00b40fb802b00321d42015c27301063c8c039818480331fb46d184e1001a07bc139802b033e014400c81b9000a03b4066805b030a055c038837706e2071c3748f111a2a165404a8acb1c660b3c2f68675089e064a038c02b0161016e0158073016200ac0cf8019037200340f780cd06ee05cc0e384c50d860252015c051003206e400681ef000a03b4066802b036e1bcc3e6804904ee183c31d8d33036900ae00681ef000a03b40248d6f0ea2368c028862b005607da028c00d000a01ec00c81b9019a0a5c7a28838807716a40374019899a00340f7807b000a03b4066803b038e35bc03787510e92138420781bf08ba017c0288019033e16543c583ff163e016c0c2801103ed016e00681ef019a333c02d813e8023342c24b8b99002201d200cc005019a01ec006803b03de03b40e3840f037e014402f845d04ee133415b8d4308ca0ba408780bd0316070c0e28185091235e40d888e30032010c14a844480a3017c05884410582107a01dc01300a20614058800d03de01c409f81f704e60014076802d00e6020c3a88da302e600ea039c0cd02da059c05c87cb03610146009849701620034038813f010207bc00280ed005a07dc79187510e921d346d18d0b1ca200ec0be81b10182362c1ad82a100e6050201dc00d03de07dc009819f000a03b40668983007606dc02881408103055c0fb4071801a016c0f7400d80f603340068031027e3b7c02281bf038e030c07d80b880b303340618377017100c605580cc801b067c024800501da00c46e9874d0e861d443c1802d147a00340a081b500b208b45454065819a02ec05c4031809209f4018405b80f606ec0028de2804738340e34005800a008c0fb4001800204a2002c0d5019a0384054800500b604fa011c0cd0046313c0c580d50026038405481ef038e09dc002813f01021d3c3bd83cb0381012e05f8130804700040258023019a02a4032402383ee008c0a380ef01aa0334054800506ee071c09f80e11e220f2c07a82970a2a062c07780d5019a03840fb80a9000a04fc011814707961d843c68080809b0354070402381aa008c070403b98aa0274063402381de07dc1398023019a02a40028201027e067c0d883cb0066020c3a884e11b4601340a0803d00e2031401d830700ee2b3430d81c7010b2bbc0da407784e603641698297044631547268a81038d01c606680a9000a04fc1e5819f00ee3154577829701ca06d2026c001004607dc0d88309009600ee0fb80ef019a02a4002813f079609cc0118201036200cc04187510f6a0e7436184c48047035407080cd0152001409f80c9030a052c077819f035a03c406580bf0046014c01d835318b607dc13983cb015e013407c811f0df201c4042814104761d243a78d0b0ef63adc0e083e3037102160fb818501c2067c0d680cd0152061c04281c70122146478885951b2d013606680a9000a04fc0fb83cb01aa0384139814b035a014c01d8353060e03cc0a08187062a0c440488e4906de1d440268dc681e703340548005027e07dc1e580d501c209cc0a581df04761d443a487b51a160e741ca8eb70d860d6c0dc8b0306ee072a078c0010076012c07e80f7019a014c01481d714321312064c001019a014c01d835318b60f7406480f7009612846a581ad1d6103be06680a903dd039630d80f481ab028406640d18c62188c63640cd800206ca062c0af0339030e25780b4817704fc0e381ef014a01140cf8501036e0bcc05bc4e9037102d60008013009502ce07681b90362) (ReplayFast.packedGroup 5 0x118400680b10936028c4dc80ab06ba0a540078007141a2314083834b1509001e00a800908c2068c00580b1014602ac1ae800f052a07dc24d89b91bd6339400387df199e05cc06781250dae0e2425e805a802b002423081a3001602c405180ab06ba003c14a849b137237ac0068ce507be1c8c54281071189001e003806b039207f4462400f81d6021a004c0090016029c0d180ab014602c4007801700862a8c1bb80ed038e07bc07081b11ade06340a880550e99003e0d18461001a002c05580b11bd61bc424d89b91aa60a5c24280a3001e11a467280a713aa005433980df0d1a0d7407681c7033e07bc07082771c66324c0da401593aa1184006800b0162126c4dc81a3090a017c0078ce50cb235444d480e701c607441ef8a84801f028c02d400d8346002c77680b08017334c02f8009814e20e2000c0010146000a000c00900260002004c5dd001201ec04b8002801312bc05840058376000e00480b10006050400580e1050e04fc00580e1000605040fb80cd087a02940f783cb008200140d78b2709aa08e405081b1028e12e40c280b301da00bc547846107d2394472585a703ae1de405681c101be062c6ca400b8006050409f807b0012067c066800b03de011470a81c6801712cc004819f0006050400280cd027e06b40548053007a07bc00581b103ee09cc0eb818707ba00a40e3818501d23c442ca809102761d441118eb91c99002e09f80cd015207bc00181410012067c00585a9004607dc1e580d90c360212005c13f019a02a40f78003028200240cf81c71e2208dc3a8874d09c2368c72881f70066057406680a903de00f402983cb03ae01dc0a98028801303340048c4f027e033400480a903de00340d880d501c201240fb83cb046e1d3c3bd815d00150036004804d019a0024054801300f607bc0018141007a014c024813f001a1d2468581d7056e313c3b981f707ba00a40c5835b02c2012c0c2400d84ee018a004c0030282033454a8a3d0179000e00480030172030c0324009819a000c0f780a901da07dc002813f035a06bc00480e1001a06c423884731c920a9c28384ef036e06e40cb807f033e01140e3400d84f2036a004c0cd00b2000e0fb8005027e033413680030362002400680b9014211c423980ed0452033405080ed030210f41e582bd035a06bc70b8e49038e0fa40dc806f081e0b4c0df879308ba1dec0128c830309003625780b503ee00240078185092a04fc0b281c7001a049c00f819e801f002400181b1019a2a4c006c0b7027d002600181b1000a04fc0048057027d00260fb826d01c2058401a80830e9e1dec0ef847108e6002427781b9001a))) (q (q (ReplayFast.packedGroup 4 0x3402e400b802a002c0f140158db21cbc77d8257000a0004009843b001608f400a866b093e009400f84c7004201140c1403580ce00d2026c18d00050126699802e808b197c04540438046051201cc0130089003e007802e806f07a4001402d800a06c200ec005034d00460d280058086000c00280390162050c0768007003a00a401b8049038e00bc0dc819f01c2061413b85951ade00b43a4801103ed00760178003003a0126002800702d2004c0d781b7016205f406e401d8006071c003800e8037183c00d81f10c1e012400e4005800a05fa025c2770219010e0df803b000500b60a180ed005a001c0218db88077050c76b400f801e00ea008c0110199012600780d0808f003c047401b801e006a022c00f009d010e007806e803b003c00e40419cda033201fcccf019900f66a980cc80731fec06640378f96033201ac00f017900ce04f80cc8063118c066402f801e07ba015c2b7019900a605180cc804f066c066402581360332011c45d0199007e04e80cc8033017c066401793ce033200ac7030d72121a007c031000500361dc80cc80170ddc06640098cda196423d4007819a002c00384af007d001e0368007015607ba003c0a701da02e4016800700160ddc0db819f038e00ac2ca82771b721b1c0fb4007835e00240d18ce50016) (ReplayFast.packedGroup 3 0x1c00581e4800b00040018007000a004c00d800d001e079c00a801702de10440f44017807a0a5c02481e8802b000400e800703c2062c0138d7917dd003e00181e90006001c2728060801b004c01780170095002e01c80b080131c140008003000e33ca002c0b10003000c0028f3b000e00040e3802d006e00bc070805b007635bc0df874d1ca2003458f88db007e01340a880d6800b00040e38029006e00bc003814101c2016c0078229007606fc69a801900460a5c01988db0019000601b8001006a002c0028641000e078a002c0070002004c0da800500b6034c0068e290012010a005c00b000a000402d80370656)) (q (ReplayFast.packedGroup 1 0x4d40008b33002200c400c803d0082062c10881f2801700040048007016200e40db4005800200240018007000a002c058803909ca32fa005c0090002) (ReplayFast.packedGroup 0 0x180050002002c05a8009000e011c01481e90056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25118 : (runProg 6 (evenMask 217) (s25118,get4 s25118 0) p25118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h48 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u48 (R u44 (R u36 Z2228 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2240 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,(R (R Z6194 u34 34) u98 98),Z927,Z927⟩,⟨(R Z1814 u100 100),(R Z7373 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2850⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4612 u42 42) u60 60),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1122 85),Z6588,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2207,(R (R (R (R Z7689 u34 34) u94 94) u98 98) u104 104),Z2207,Z2207⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z524 27),Z5090,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6909 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u48 Z2451 48),Z3262⟩,⟨⟨Z715,(R Z5507 u60 60),Z715,Z715⟩,⟨Z1511,(R Z7137 u104 104),Z1511,Z1511⟩,Z2686,Z3493⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4176,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R (R Z6310 u34 34) u98 98),Z985,Z985⟩,⟨(R u37 Z1885 37),(R (R Z7449 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2869⟩,⟨⟨(R u72 Z380 72),(R Z4724 u60 60),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1174 u21 21),(R Z6623 u104 104),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2311 101),(R (R Z7740 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3100⟩,⟨⟨Z608,Z5144,Z608,Z608⟩,⟨(R u91 Z1378 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2564 u34 34),Z3295⟩,⟨⟨Z757,(R Z5854 u60 60),Z757,Z757⟩,⟨(R u27 Z1558 27),(R (R Z7192 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2740 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R (R (R Z6494 u34 34) u94 94) u98 98),Z1028,Z1028⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R Z7523 u34 34) u98 98) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2896⟩,⟨⟨(R u1 Z411 1),(R (R Z4957 u12 12) u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,(R (R Z6796 u34 34) u98 98),Z1206,Z1206⟩,⟨(R Z2376 u112 112),(R (R Z7763 u34 34) u98 98),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3155⟩,⟨⟨(R Z668 u69 69),Z5316,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),(R Z7010 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2600,Z3352⟩,⟨⟨(R (R Z798 u8 8) u12 12),Z5994,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u91 Z1598 91),(R Z7257 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2792,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4460 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6545 u34 34) u98 98),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z7640 u94 94),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z488,(R (R Z5051 u12 12) u60 60),Z488,Z488⟩,⟨(R u72 Z1237 72),Z6852,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2433 u112 112),(R Z7807 u104 104),(R Z2433 u112 112),(R Z2433 u112 112)⟩,(R Z3207 u94 94)⟩,⟨⟨Z685,(R Z5412 u60 60),Z685,Z685⟩,⟨(R Z1469 u21 21),(R Z7087 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u36 Z2650 36),Z3412⟩,⟨⟨Z894,(R Z6070 u104 104),Z894,Z894⟩,⟨Z1652,Z7339,Z1652,Z1652⟩,Z2811,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z6214,Z931,Z931⟩,⟨(R u36 Z1824 36),Z7388,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2856⟩,⟨⟨(R u72 Z287 72),(R (R Z4640 u43 43) u60 60),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1128 85),(R Z6609 u104 104),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2219 u108 108),(R (R (R Z7694 u34 34) u94 94) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),Z5096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1324,(R Z6921 u94 94),Z1324,Z1324⟩,(R u48 Z2455 48),(R u48 Z3267 48)⟩,⟨⟨(R Z723 u94 94),Z5602,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1515,(R Z7147 u104 104),Z1515,Z1515⟩,Z2695,Z3515⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4239,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,(R (R Z6362 u34 34) u98 98),Z1001,Z1001⟩,⟨(R u101 Z1891 101),(R Z7462 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2873⟩,⟨⟨(R u72 Z385 72),(R Z4906 u12 12),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u85 Z1178 85),Z6674,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2320 101),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z616 u108 108),Z5188,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1382 91),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2571,Z3303⟩,⟨⟨Z764,(R Z5869 u60 60),Z764,Z764⟩,⟨(R u27 Z1566 27),(R Z7230 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2753,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4356,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1033,(R Z6512 u94 94),Z1033,Z1033⟩,⟨(R u37 Z1961 37),(R (R Z7528 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2908 u104 104)⟩,⟨⟨(R u65 Z437 65),(R (R Z4983 u12 12) u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1219,(R (R (R Z6829 u34 34) u94 94) u98 98),Z1219,Z1219⟩,⟨Z2380,(R (R Z7767 u34 34) u98 98),Z2380,Z2380⟩,Z3174⟩,⟨⟨Z672,Z5350,Z672,Z672⟩,⟨(R u91 Z1422 91),(R Z7014 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2623,Z3372⟩,⟨⟨(R u72 Z814 72),Z6010,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1617,(R Z7268 u104 104),Z1617,Z1617⟩,Z2796,Z3706⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4504 u60 60),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6553 u34 34) u98 98),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z495,Z5069,Z495,Z495⟩,⟨(R u72 Z1241 72),(R Z6860 u104 104),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u48 Z2439 48),(R Z7811 u104 104),(R u48 Z2439 48),(R u48 Z2439 48)⟩,Z3211⟩,⟨⟨Z689,(R Z5428 u60 60),Z689,Z689⟩,⟨(R u85 Z1493 85),Z7114,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u36 Z2657 36),Z3418⟩,⟨⟨Z901,Z6086,Z901,Z901⟩,⟨Z1657,(R Z7349 u94 94),Z1657,Z1657⟩,Z2824,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4080 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R Z6250 u94 94),Z935,Z935⟩,⟨(R u36 Z1828 36),(R (R Z7424 u34 34) u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2860⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨Z1137,(R Z6614 u104 104),Z1137,Z1137⟩,⟨Z2276,(R Z7723 u94 94),Z2276,Z2276⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z558 91),Z5115,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1347,Z6928,Z1347,Z1347⟩,(R u121 Z2519 121),(R u48 Z3274 48)⟩,⟨⟨Z733,Z5661,Z733,Z733⟩,⟨Z1519,(R Z7151 u104 104),Z1519,Z1519⟩,(R Z2699 u100 100),Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4300,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1011,Z6394,Z1011,Z1011⟩,⟨(R u101 Z1896 101),(R Z7467 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2877⟩,⟨⟨(R u72 Z393 72),(R Z4917 u12 12),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u85 Z1187 85),(R (R Z6738 u34 34) u98 98),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2333 48),(R (R Z7755 u34 34) u98 98),(R u48 Z2333 48),(R u48 Z2333 48)⟩,(R u121 Z3132 121)⟩,⟨⟨Z639,Z5211,Z639,Z639⟩,⟨(R u91 Z1387 91),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2582,(R Z3313 u112 112)⟩,⟨⟨Z771,Z5958,Z771,Z771⟩,⟨(R u91 Z1584 91),(R Z7242 u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2768,Z3598⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4404,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1037,(R (R Z6533 u34 34) u98 98),Z1037,Z1037⟩,⟨(R u37 Z1971 37),(R Z7540 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2916 57)⟩,⟨⟨Z455,(R (R (R Z5021 u12 12) u42 42) u43 43),Z455,Z455⟩,⟨(R Z1225 u8 8),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2398,Z7782,Z2398,Z2398⟩,Z3187⟩,⟨⟨Z676,Z5361,Z676,Z676⟩,⟨(R u91 Z1426 91),(R Z7045 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2632,Z3378⟩,⟨⟨(R Z826 u112 112),Z6034,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1626,Z7287,Z1626,Z1626⟩,Z2800,Z3780⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4536,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1108,(R (R Z6558 u34 34) u98 98),Z1108,Z1108⟩,⟨Z2150,(R (R Z7651 u34 34) u98 98),Z2150,Z2150⟩,(R u121 Z2944 121)⟩,⟨⟨Z501,Z5075,Z501,Z501⟩,⟨Z1245,(R (R Z6891 u34 34) u98 98),Z1245,Z1245⟩,⟨(R u48 Z2443 48),(R Z7817 u104 104),(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3240⟩,⟨⟨Z699,Z5443,Z699,Z699⟩,⟨Z1503,(R (R Z7128 u34 34) u98 98),Z1503,Z1503⟩,(R u36 Z2666 36),Z3446⟩,⟨⟨Z908,(R (R Z6130 u34 34) u98 98),Z908,Z908⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7357 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2830,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4112 u12 12) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z6278,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z7444 u34 34) u98 98),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2864⟩,⟨⟨(R u72 Z332 72),Z4708,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1155,(R Z6619 u104 104),Z1155,Z1155⟩,⟨(R u37 Z2294 37),(R (R Z7736 u34 34) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z596,Z5123,Z596,Z596⟩,⟨(R Z1355 u94 94),(R (R Z6949 u34 34) u98 98),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2541,(R u48 Z3284 48)⟩,⟨⟨Z751,(R Z5750 u60 60),Z751,Z751⟩,⟨Z1524,Z7179,Z1524,Z1524⟩,(R u101 Z2732 101),Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4305,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z6458,Z1019,Z1019⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7509,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2889⟩,⟨⟨(R (R u72 Z403 72) u104 104),(R Z4937 u12 12),(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1194,(R (R Z6769 u34 34) u98 98),Z1194,Z1194⟩,⟨Z2362,(R (R Z7759 u34 34) u98 98),Z2362,Z2362⟩,(R u121 Z3142 121)⟩,⟨⟨Z647,Z5299,Z647,Z647⟩,⟨(R u91 Z1391 91),(R (R Z6998 u34 34) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2591 u98 98),Z3317⟩,⟨⟨Z776,(R Z5986 u94 94),Z776,Z776⟩,⟨(R u91 Z1591 91),(R (R Z7252 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2778 u38 38),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4428,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1069 85),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1995 101),(R Z7545 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z5032 u12 12) u43 43),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u72 Z1233 72),(R (R Z6845 u34 34) u98 98),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2429 u112 112),(R Z7803 u104 104),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3198⟩,⟨⟨Z680,Z5372,Z680,Z680⟩,⟨(R u91 Z1430 91),Z7065,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2644,Z3385⟩,⟨⟨(R u65 Z866 65),(R (R Z6062 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1642,Z7311,Z1642,Z1642⟩,Z2804,Z3789⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4548,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1112,(R (R Z6566 u34 34) u98 98),Z1112,Z1112⟩,⟨(R Z2166 u108 108),(R Z7664 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z508,(R Z5085 u60 60),Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6903,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u48 (R u44 Z2447 44) 48),Z3251⟩,⟨⟨Z706,Z5462,Z706,Z706⟩,⟨Z1507,(R (R Z7133 u34 34) u98 98),Z1507,Z1507⟩,Z2678,Z3471⟩,⟨⟨Z918,Z6154,Z918,Z918⟩,⟨(R Z1791 u43 43),Z7366,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2839,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z6198,Z928,Z928⟩,⟨(R Z1815 u100 100),(R Z7374 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2853⟩,⟨⟨(R Z272 u38 38),(R Z4616 u42 42),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1124 85),Z6598,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2211,(R (R (R Z7691 u34 34) u94 94) u98 98),Z2211,Z2211⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z541 91),Z5091,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6911,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u48 (R u44 Z2452 44) 48),Z3263⟩,⟨⟨(R Z718 u94 94),Z5587,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1512,Z7141,Z1512,Z1512⟩,Z2688,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4180 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R (R Z6311 u34 34) u98 98),Z989,Z989⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7450 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2870⟩,⟨⟨(R u72 Z381 72),(R Z4728 u60 60),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u85 Z1175 85),(R Z6624 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2313 101),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z613 u108 108),Z5146,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1379 91),(R Z6974 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2565 u34 34),Z3297⟩,⟨⟨Z759,(R Z5857 u60 60),Z759,Z759⟩,⟨(R u27 Z1559 27),(R Z7194 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,(R (R (R Z6496 u34 34) u94 94) u98 98),Z1029,Z1029⟩,⟨Z1958,(R (R Z7525 u34 34) u98 98),Z1958,Z1958⟩,Z2898⟩,⟨⟨(R u1 Z417 1),(R Z4962 u12 12),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1208,Z6801,Z1208,Z1208⟩,⟨(R Z2377 u112 112),(R (R Z7764 u34 34) u98 98),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3158⟩,⟨⟨(R Z669 u69 69),Z5340,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),(R Z7011 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2616,Z3353⟩,⟨⟨(R u72 Z805 72),(R Z5998 u104 104),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1603,Z7261,Z1603,Z1603⟩,Z2793,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6547 u34 34) u98 98),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R (R Z7643 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z489,Z5060,Z489,Z489⟩,⟨Z1238,(R Z6857 u104 104),Z1238,Z1238⟩,⟨Z2434,(R Z7808 u104 104),Z2434,Z2434⟩,(R Z3208 u94 94)⟩,⟨⟨Z686,(R Z5415 u60 60),Z686,Z686⟩,⟨Z1470,(R (R Z7108 u34 34) u98 98),Z1470,Z1470⟩,Z2651,Z3413⟩,⟨⟨Z896,(R Z6071 u104 104),Z896,Z896⟩,⟨(R Z1653 u94 94),Z7340,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2813,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z6218,Z932,Z932⟩,⟨(R u36 Z1825 36),Z7392,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2857⟩,⟨⟨(R u72 Z288 72),Z4680,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u85 Z1131 85),(R Z6610 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2220 u108 108),(R (R (R Z7696 u34 34) u94 94) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),Z5098,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1325,(R (R Z6922 u34 34) u98 98),Z1325,Z1325⟩,Z2488,Z3268⟩,⟨⟨Z724,Z5606,Z724,Z724⟩,⟨Z1516,(R Z7148 u104 104),Z1516,Z1516⟩,(R Z2696 u100 100),Z3536⟩⟩,⟨⟨⟨Z35,Z4272,Z35,Z35⟩,⟨Z1002,(R (R Z6364 u34 34) u98 98),Z1002,Z1002⟩,⟨(R u101 Z1892 101),(R Z7463 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2874⟩,⟨⟨(R u72 Z387 72),(R Z4908 u12 12),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1182,Z6678,Z1182,Z1182⟩,⟨(R u101 Z2322 101),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z617 u108 108),Z5189,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1383 91),(R Z6986 u94 94),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2574,Z3305⟩,⟨⟨Z765,(R Z5870 u60 60),Z765,Z765⟩,⟨(R u27 Z1571 27),Z7234,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2758,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4360 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1034,(R Z6518 u94 94),Z1034,Z1034⟩,⟨(R u37 Z1962 37),(R (R Z7529 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u65 Z441 65),(R Z4996 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1222 u8 8),(R (R Z6831 u94 94) u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2381 u112 112),(R (R Z7768 u34 34) u98 98),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3178⟩,⟨⟨Z673,Z5351,Z673,Z673⟩,⟨(R u91 Z1423 91),(R Z7015 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2626,Z3373⟩,⟨⟨Z815,Z6014,Z815,Z815⟩,⟨Z1620,(R Z7269 u104 104),Z1620,Z1620⟩,Z2797,Z3746⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4512,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1095,(R (R Z6554 u34 34) u98 98),Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z498,(R Z5070 u60 60),Z498,Z498⟩,⟨Z1242,(R Z6861 u104 104),Z1242,Z1242⟩,⟨(R u48 (R u44 Z2440 44) 48),(R Z7812 u104 104),(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,Z3219⟩,⟨⟨Z690,Z5431,Z690,Z690⟩,⟨(R Z1496 u94 94),Z7115,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u36 Z2659 36),Z3441⟩,⟨⟨Z904,Z6094,Z904,Z904⟩,⟨(R Z1658 u94 94),(R (R Z7353 u34 34) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2827,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4092 u12 12) u43 43),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),Z6258,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z7426 u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2861⟩,⟨⟨(R Z322 u8 8),Z4696,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1140,(R Z6616 u104 104),Z1140,Z1140⟩,⟨(R u37 Z2278 37),(R Z7727 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z560,Z5116,Z560,Z560⟩,⟨Z1348,(R (R Z6936 u34 34) u98 98),Z1348,Z1348⟩,(R u121 Z2523 121),(R u48 Z3278 48)⟩,⟨⟨Z739,Z5694,Z739,Z739⟩,⟨Z1520,Z7167,Z1520,Z1520⟩,Z2700,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4301 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1013,(R Z6452 u94 94),Z1013,Z1013⟩,⟨(R u101 Z1898 101),(R Z7501 u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2878⟩,⟨⟨(R u72 Z396 72),(R (R Z4918 u12 12) u60 60),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u85 Z1188 85),(R Z6740 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2345 48),(R (R Z7756 u34 34) u98 98),(R u48 Z2345 48),(R u48 Z2345 48)⟩,(R u121 Z3136 121)⟩,⟨⟨Z640,Z5243,Z640,Z640⟩,⟨(R u91 Z1388 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2585,(R Z3314 u112 112)⟩,⟨⟨Z772,Z5962,Z772,Z772⟩,⟨(R u91 Z1585 91),(R (R Z7248 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2771,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4408,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R (R Z6534 u34 34) u98 98),Z1038,Z1038⟩,⟨(R u37 Z1972 37),(R Z7541 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z459,(R (R Z5025 u12 12) u42 42),Z459,Z459⟩,⟨(R Z1227 u8 8),(R (R Z6842 u34 34) u98 98),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2420,Z7787,Z2420,Z2420⟩,Z3192⟩,⟨⟨Z677,Z5362,Z677,Z677⟩,⟨(R u91 Z1427 91),(R (R Z7058 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2639,Z3380⟩,⟨⟨Z830,Z6035,Z830,Z830⟩,⟨Z1629,(R (R Z7297 u34 34) u98 98),Z1629,Z1629⟩,Z2801,Z3783⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4539,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1109,(R (R Z6560 u34 34) u98 98),Z1109,Z1109⟩,⟨Z2162,Z7657,Z2162,Z2162⟩,(R u121 Z2945 121)⟩,⟨⟨Z504,Z5076,Z504,Z504⟩,⟨(R u72 Z1247 72),(R Z6893 u104 104),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u48 Z2444 48),Z7836,(R u48 Z2444 48),(R u48 Z2444 48)⟩,Z3245⟩,⟨⟨Z701,Z5452,Z701,Z701⟩,⟨Z1504,(R (R (R Z7129 u34 34) u98 98) u104 104),Z1504,Z1504⟩,Z2674,Z3463⟩,⟨⟨Z909,Z6134,Z909,Z909⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7358 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2831,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4116 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z6279,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2866⟩,⟨⟨(R u72 Z335 72),(R Z4712 u60 60),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1157,(R Z6620 u104 104),Z1157,Z1157⟩,⟨(R u101 Z2304 101),(R (R Z7737 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3089⟩,⟨⟨Z602,Z5127,Z602,Z602⟩,⟨(R Z1356 u94 94),(R Z6951 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2548,Z3291⟩,⟨⟨Z752,(R Z5751 u60 60),Z752,Z752⟩,⟨Z1525,(R Z7180 u104 104),Z1525,Z1525⟩,(R u101 Z2734 101),Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4307,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,(R Z6462 u104 104),Z1022,Z1022⟩,⟨(R u101 Z1939 101),(R (R (R Z7512 u34 34) u94 94) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2890⟩,⟨⟨(R (R u72 Z404 72) u104 104),(R (R Z4949 u12 12) u60 60),(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1199,(R Z6771 u104 104),Z1199,Z1199⟩,⟨Z2365,(R (R Z7760 u34 34) u98 98),Z2365,Z2365⟩,(R u121 Z3143 121)⟩,⟨⟨Z651,Z5308,Z651,Z651⟩,⟨(R u91 Z1392 91),(R (R Z6999 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2592 u98 98),Z3319⟩,⟨⟨Z777,(R (R Z5989 u34 34) u98 98),Z777,Z777⟩,⟨(R u91 Z1592 91),(R (R Z7253 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2779 u38 38),Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4436 u42 42),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1070 85),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1996 101),Z7557,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R Z5033 u12 12) u43 43) u60 60),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1234,(R (R Z6846 u34 34) u98 98),Z1234,Z1234⟩,⟨(R Z2430 u112 112),(R Z7804 u104 104),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3201⟩,⟨⟨Z681,Z5404,Z681,Z681⟩,⟨Z1447,(R (R Z7072 u34 34) u98 98),Z1447,Z1447⟩,Z2646,Z3386⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6064 u34 34) u98 98),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1649,(R Z7312 u104 104),Z1649,Z1649⟩,Z2805,Z3792⟩⟩,⟨⟨⟨Z247,Z4552,Z247,Z247⟩,⟨Z1113,(R Z6570 u104 104),Z1113,Z1113⟩,⟨(R (R Z2167 u98 98) u108 108),Z7678,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z509,Z5086,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6905,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u48 (R u44 Z2448 44) 48),Z3257⟩,⟨⟨Z708,Z5504,Z708,Z708⟩,⟨Z1508,(R (R Z7134 u34 34) u98 98),Z1508,Z1508⟩,Z2680,Z3472⟩,⟨⟨Z921,Z6158,Z921,Z921⟩,⟨Z1811,Z7367,Z1811,Z1811⟩,Z2840,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,(R Z6202 u104 104),Z929,Z929⟩,⟨Z1817,(R Z7375 u104 104),Z1817,Z1817⟩,Z2854⟩,⟨⟨(R u72 Z284 72),(R Z4620 u42 42),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u85 Z1125 85),(R Z6606 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2214,(R (R (R Z7692 u34 34) u94 94) u98 98),Z2214,Z2214⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z546 91),(R Z5093 u42 42),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6913,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u48 (R u44 Z2453 44) 48),Z3264⟩,⟨⟨(R Z720 u94 94),Z5592,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1513,Z7142,Z1513,Z1513⟩,Z2691,Z3508⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z6318 u104 104),Z990,Z990⟩,⟨(R u101 Z1889 101),(R (R Z7451 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2871⟩,⟨⟨(R u72 Z382 72),Z4732,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u85 Z1176 85),(R Z6626 u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2316 101),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z614 u108 108),(R Z5168 u43 43),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1380 91),Z6977,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2567 u34 34),Z3299⟩,⟨⟨Z760,Z5858,Z760,Z760⟩,⟨(R u27 Z1560 27),(R (R Z7205 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3575⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4348,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1030,(R Z6500 u94 94),Z1030,Z1030⟩,⟨(R u37 Z1959 37),(R (R Z7526 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2900⟩,⟨⟨(R u1 Z424 1),(R (R Z4963 u12 12) u60 60),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1212,(R (R Z6819 u34 34) u98 98),Z1212,Z1212⟩,⟨(R Z2378 u112 112),(R (R Z7765 u34 34) u98 98),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3172⟩,⟨⟨(R Z670 u69 69),Z5341,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),(R Z7012 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2618,Z3355⟩,⟨⟨(R u72 Z808 72),(R Z6000 u104 104),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1606,(R Z7266 u104 104),Z1606,Z1606⟩,Z2794,Z3661⟩⟩,⟨⟨⟨Z139,Z4468,Z139,Z139⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6549 u34 34) u98 98),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u48 (R u36 Z2016 36) 48),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u48 (R u36 Z2016 36) 48),(R u48 (R u36 Z2016 36) 48)⟩,(R u121 Z2938 121)⟩,⟨⟨Z491,Z5061,Z491,Z491⟩,⟨(R u72 Z1239 72),(R Z6858 u104 104),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u48 (R u44 Z2436 44) 48),(R Z7809 u104 104),(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,(R Z3209 u94 94)⟩,⟨⟨Z687,(R Z5416 u60 60),Z687,Z687⟩,⟨(R u85 Z1487 85),Z7109,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u36 Z2653 36),Z3415⟩,⟨⟨Z898,Z6078,Z898,Z898⟩,⟨(R Z1654 u94 94),(R (R (R Z7343 u34 34) u94 94) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2815,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4060 u12 12),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,Z6222,Z933,Z933⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z7401 u34 34) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2858⟩,⟨⟨(R u72 Z289 72),(R Z4684 u60 60),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1133,(R Z6611 u104 104),Z1133,Z1133⟩,⟨(R Z2221 u108 108),(R Z7700 u94 94),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z5100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1329,(R Z6924 u104 104),Z1329,Z1329⟩,(R u57 Z2490 57),(R u48 Z3272 48)⟩,⟨⟨Z726,Z5639,Z726,Z726⟩,⟨Z1517,(R Z7149 u104 104),Z1517,Z1517⟩,(R Z2697 u100 100),Z3539⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4292,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z6370 u104 104),Z1005,Z1005⟩,⟨(R u101 Z1894 101),(R Z7465 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2875⟩,⟨⟨(R u72 Z390 72),(R (R Z4912 u12 12) u42 42),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1183,(R (R Z6721 u34 34) u98 98),Z1183,Z1183⟩,⟨Z2325,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2325,Z2325⟩,(R u57 Z3117 57)⟩,⟨⟨Z621,(R Z5190 u60 60),Z621,Z621⟩,⟨(R u91 Z1384 91),(R Z6988 u94 94),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2578,Z3308⟩,⟨⟨Z768,(R Z5872 u60 60),Z768,Z768⟩,⟨(R u27 Z1572 27),Z7235,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2764,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4364,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,(R Z6522 u94 94),Z1035,Z1035⟩,⟨(R u37 Z1969 37),(R (R Z7530 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2910 u104 104)⟩,⟨⟨(R u65 Z443 65),(R (R Z4999 u12 12) u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1223,(R Z6834 u94 94),Z1223,Z1223⟩,⟨Z2382,(R Z7770 u104 104),Z2382,Z2382⟩,Z3181⟩,⟨⟨Z674,Z5352,Z674,Z674⟩,⟨(R u91 Z1424 91),Z7027,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2627,Z3375⟩,⟨⟨(R u72 Z817 72),Z6022,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1621,(R Z7270 u104 104),Z1621,Z1621⟩,Z2798,Z3756⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4520 u42 42),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1106,(R (R Z6555 u34 34) u98 98),Z1106,Z1106⟩,⟨(R u121 Z2106 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z499,Z5071,Z499,Z499⟩,⟨(R u72 Z1243 72),(R Z6862 u104 104),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u48 (R u44 Z2441 44) 48),(R Z7815 u104 104),(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,Z3234⟩,⟨⟨Z691,Z5432,Z691,Z691⟩,⟨Z1501,(R (R (R Z7118 u34 34) u94 94) u98 98),Z1501,Z1501⟩,Z2660,Z3443⟩,⟨⟨Z905,Z6102,Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2828,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4100 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z6260,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2862⟩,⟨⟨(R Z323 u8 8),(R Z4700 u60 60),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1147 u94 94),(R Z6617 u104 104),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z2285 37),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z592,(R Z5118 u42 42),Z592,Z592⟩,⟨Z1353,(R Z6938 u104 104),Z1353,Z1353⟩,(R u121 Z2529 121),Z3279⟩,⟨⟨Z742,(R Z5747 u60 60),Z742,Z742⟩,⟨Z1521,(R Z7177 u94 94),Z1521,Z1521⟩,(R u37 Z2703 37),Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4303 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R (R Z6454 u34 34) u98 98),Z1016,Z1016⟩,⟨(R u101 Z1899 101),(R (R Z7502 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2886⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4931 u12 12),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u85 Z1189 85),(R (R Z6754 u34 34) u98 98),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2354 u38 38) u42 42),(R (R Z7757 u34 34) u98 98),(R (R Z2354 u38 38) u42 42),(R (R Z2354 u38 38) u42 42)⟩,(R u121 Z3137 121)⟩,⟨⟨Z642,Z5254,Z642,Z642⟩,⟨(R u91 Z1389 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2588 u98 98),(R Z3315 u112 112)⟩,⟨⟨Z774,Z5966,Z774,Z774⟩,⟨(R u91 Z1586 91),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2776 u38 38),Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4412 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,(R (R Z6535 u34 34) u98 98),Z1040,Z1040⟩,⟨(R u37 Z1973 37),(R Z7543 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z480 u12 12),(R (R (R Z5026 u12 12) u42 42) u60 60),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u72 Z1230 72),(R (R Z6843 u34 34) u98 98),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2421,Z7788,Z2421,Z2421⟩,Z3195⟩,⟨⟨Z678,(R Z5370 u60 60),Z678,Z678⟩,⟨(R u91 Z1428 91),(R Z7060 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2641,Z3382⟩,⟨⟨(R u65 Z859 65),Z6038,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,(R Z7299 u104 104),Z1631,Z1631⟩,Z2802,Z3784⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4540,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1110,(R (R Z6562 u34 34) u98 98),Z1110,Z1110⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7662 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z506,Z5077,Z506,Z506⟩,⟨Z1249,Z6897,Z1249,Z1249⟩,⟨(R u48 Z2445 48),Z7843,(R u48 Z2445 48),(R u48 Z2445 48)⟩,Z3246⟩,⟨⟨Z702,Z5460,Z702,Z702⟩,⟨Z1505,(R (R Z7131 u34 34) u98 98),Z1505,Z1505⟩,Z2675,Z3469⟩,⟨⟨Z910,(R Z6138 u104 104),Z910,Z910⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7359 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2834,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z6282,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R (R Z7447 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2867⟩,⟨⟨(R u72 Z336 72),Z4716,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1158,(R Z6621 u104 104),Z1158,Z1158⟩,⟨(R u101 Z2307 101),(R (R Z7738 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3096⟩,⟨⟨Z603,Z5134,Z603,Z603⟩,⟨(R Z1358 u94 94),Z6956,(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2554,Z3292⟩,⟨⟨Z753,(R (R Z5792 u42 42) u43 43),Z753,Z753⟩,⟨Z1526,Z7182,Z1526,Z1526⟩,(R u101 (R u85 Z2736 85) 101),Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,Z6476,Z1026,Z1026⟩,⟨(R u101 Z1940 101),(R Z7519 u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2892⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R Z4953 u12 12),(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1201,Z6775,Z1201,Z1201⟩,⟨Z2372,(R (R Z7761 u34 34) u98 98),Z2372,Z2372⟩,(R u121 Z3144 121)⟩,⟨⟨Z660,Z5314,Z660,Z660⟩,⟨(R u91 Z1393 91),(R (R Z7000 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2593 u98 98),Z3339⟩,⟨⟨(R u48 Z781 48),(R (R Z5990 u34 34) u98 98),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u91 Z1596 91),(R (R Z7254 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2790,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1073 85),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1997 101),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z484 u42 42),(R Z5043 u12 12),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u72 Z1235 72),(R (R Z6847 u34 34) u98 98),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2431 u112 112),(R Z7805 u104 104),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3205⟩,⟨⟨Z682,(R Z5405 u60 60),Z682,Z682⟩,⟨Z1450,(R Z7074 u104 104),Z1450,Z1450⟩,Z2647,Z3388⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6066,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1650,(R (R Z7333 u34 34) u98 98),Z1650,Z1650⟩,Z2806,Z3810⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4592 u42 42) u43 43),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,(R Z6572 u104 104),Z1114,Z1114⟩,⟨(R Z2168 u98 98),Z7679,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2974 121)⟩,⟨⟨Z510,Z5088,Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6906 u94 94),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u48 Z2449 48),Z3259⟩,⟨⟨Z710,Z5505,Z710,Z710⟩,⟨Z1509,(R (R Z7135 u34 34) u98 98),Z1509,Z1509⟩,Z2682,Z3489⟩,⟨⟨Z922,Z6178,Z922,Z922⟩,⟨(R Z1812 u100 100),(R Z7371 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2841,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z930,Z6210,Z930,Z930⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z7376 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2855⟩,⟨⟨(R u72 Z285 72),(R Z4636 u43 43),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u85 Z1127 85),(R Z6608 u104 104),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2217 u108 108),(R (R (R Z7693 u34 34) u94 94) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z548 91),(R Z5094 u43 43),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,Z6920,Z1307,Z1307⟩,(R u48 (R u44 Z2454 44) 48),Z3266⟩,⟨⟨(R Z722 u94 94),Z5596,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1514,(R Z7146 u104 104),Z1514,Z1514⟩,(R Z2694 u100 100),Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4188,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z995,(R Z6320 u104 104),Z995,Z995⟩,⟨(R u101 Z1890 101),(R (R Z7452 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2872⟩,⟨⟨(R u72 Z384 72),(R Z4905 u12 12),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u85 Z1177 85),Z6666,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2317 101),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z615 u108 108),(R Z5171 u43 43),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1381 91),Z6979,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2568,Z3301⟩,⟨⟨Z761,(R Z5863 u60 60),Z761,Z761⟩,⟨(R u27 Z1564 27),(R (R Z7228 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3577⟩⟩,⟨⟨⟨Z88,Z4352,Z88,Z88⟩,⟨Z1031,(R Z6510 u94 94),Z1031,Z1031⟩,⟨(R u37 Z1960 37),(R (R Z7527 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2903⟩,⟨⟨(R u65 Z434 65),(R Z4975 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1214,(R Z6821 u104 104),Z1214,Z1214⟩,⟨(R Z2379 u112 112),(R (R Z7766 u34 34) u98 98),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3173⟩,⟨⟨Z671,(R Z5349 u60 60),Z671,Z671⟩,⟨(R u91 Z1421 91),(R Z7013 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2621,Z3357⟩,⟨⟨(R u72 Z811 72),Z6006,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1608,(R Z7267 u104 104),Z1608,Z1608⟩,Z2795,Z3663⟩⟩,⟨⟨⟨Z141,Z4472,Z141,Z141⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6552 u34 34) u98 98),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2086 u42 42) u43 43),(R (R Z7646 u34 34) u98 98),(R (R Z2086 u42 42) u43 43),(R (R Z2086 u42 42) u43 43)⟩,(R u121 Z2939 121)⟩,⟨⟨Z492,(R Z5065 u43 43),Z492,Z492⟩,⟨Z1240,(R Z6859 u104 104),Z1240,Z1240⟩,⟨(R u48 Z2437 48),(R Z7810 u104 104),(R u48 Z2437 48),(R u48 Z2437 48)⟩,(R Z3210 u94 94)⟩,⟨⟨Z688,Z5417,Z688,Z688⟩,⟨Z1489,(R Z7110 u104 104),Z1489,Z1489⟩,Z2654,Z3417⟩,⟨⟨Z899,Z6082,Z899,Z899⟩,⟨(R Z1656 u94 94),(R Z7347 u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2821,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4068 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z6248,Z934,Z934⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7403 u104 104),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2859⟩,⟨⟨(R Z298 u69 69),Z4688,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1134,(R Z6612 u104 104),Z1134,Z1134⟩,⟨Z2222,(R Z7701 u94 94),Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z557 91),Z5101,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,Z6926,Z1331,Z1331⟩,(R u121 Z2516 121),Z3273⟩,⟨⟨Z728,Z5641,Z728,Z728⟩,⟨Z1518,(R Z7150 u104 104),Z1518,Z1518⟩,(R Z2698 u100 100),Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4296,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z6378,Z1008,Z1008⟩,⟨(R u101 Z1895 101),(R Z7466 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2876⟩,⟨⟨(R u72 Z391 72),(R Z4915 u12 12),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u85 Z1186 85),(R Z6723 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2329,(R (R Z7754 u34 34) u98 98),Z2329,Z2329⟩,(R u57 Z3118 57)⟩,⟨⟨Z628,Z5193,Z628,Z628⟩,⟨(R u91 Z1385 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2580,(R Z3311 u112 112)⟩,⟨⟨Z770,Z5954,Z770,Z770⟩,⟨(R u91 Z1580 91),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2766,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4380,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1036,(R Z6526 u94 94),Z1036,Z1036⟩,⟨(R u37 Z1970 37),Z7534,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2911 u104 104)⟩,⟨⟨(R u65 Z450 65),(R Z5000 u12 12),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1224 u8 8),(R (R Z6839 u34 34) u98 98),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u48 Z2392 48),(R Z7771 u104 104),(R u48 Z2392 48),(R u48 Z2392 48)⟩,Z3186⟩,⟨⟨Z675,(R Z5360 u60 60),Z675,Z675⟩,⟨(R u91 Z1425 91),(R (R Z7043 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2630,Z3376⟩,⟨⟨(R u72 Z820 72),Z6030,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1622,(R Z7271 u104 104),Z1622,Z1622⟩,Z2799,Z3776⟩⟩,⟨⟨⟨Z175,Z4532,Z175,Z175⟩,⟨Z1107,(R (R Z6556 u34 34) u98 98),Z1107,Z1107⟩,⟨(R u121 Z2109 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z500,Z5073,Z500,Z500⟩,⟨(R u72 Z1244 72),Z6889,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u48 (R u44 Z2442 44) 48),(R Z7816 u104 104),(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,Z3239⟩,⟨⟨Z698,Z5441,Z698,Z698⟩,⟨Z1502,(R (R Z7120 u94 94) u104 104),Z1502,Z1502⟩,(R u36 Z2663 36),Z3445⟩,⟨⟨Z906,Z6124,Z906,Z906⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7356 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2829,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R Z6262 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1837 36),(R Z7439 u94 94),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2863⟩,⟨⟨(R Z324 u8 8),Z4704,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,(R Z6618 u104 104),Z1148,Z1148⟩,⟨(R u37 Z2291 37),(R (R Z7735 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z593,(R Z5119 u43 43),Z593,Z593⟩,⟨(R Z1354 u94 94),(R Z6948 u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2537,(R u48 Z3280 48)⟩,⟨⟨Z749,Z5748,Z749,Z749⟩,⟨Z1522,(R (R Z7178 u34 34) u98 98),Z1522,Z1522⟩,(R u101 Z2729 101),Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4304 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R (R Z6456 u34 34) u98 98),Z1018,Z1018⟩,⟨(R u101 Z1901 101),(R Z7504 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2887⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4935 u12 12),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u85 Z1190 85),(R Z6756 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2361,(R (R Z7758 u34 34) u98 98),Z2361,Z2361⟩,(R u121 Z3138 121)⟩,⟨⟨Z643,Z5264,Z643,Z643⟩,⟨(R u91 Z1390 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2590 u98 98),(R Z3316 u112 112)⟩,⟨⟨Z775,Z5982,Z775,Z775⟩,⟨(R u91 Z1590 91),(R (R Z7251 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2777 u38 38),Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4420,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,(R (R Z6536 u34 34) u98 98),Z1041,Z1041⟩,⟨(R u37 Z1974 37),(R Z7544 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z5030 u12 12) u43 43),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1232,(R (R Z6844 u34 34) u98 98),Z1232,Z1232⟩,⟨Z2424,Z7789,Z2424,Z2424⟩,Z3196⟩,⟨⟨Z679,Z5371,Z679,Z679⟩,⟨(R u91 Z1429 91),Z7064,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2642,Z3384⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6056,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1641,(R (R Z7310 u34 34) u98 98),Z1641,Z1641⟩,Z2803,Z3786⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4544 u60 60),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,(R (R Z6564 u34 34) u98 98),Z1111,Z1111⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7663 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z507,(R Z5080 u43 43),Z507,Z507⟩,⟨Z1254,Z6901,Z1254,Z1254⟩,(R u48 (R u44 Z2446 44) 48),Z3247⟩,⟨⟨Z704,(R Z5461 u60 60),Z704,Z704⟩,⟨Z1506,(R (R Z7132 u34 34) u98 98),Z1506,Z1506⟩,Z2677,Z3470⟩,⟨⟨Z913,(R Z6140 u104 104),Z913,Z913⟩,⟨Z1765,(R Z7362 u104 104),Z1765,Z1765⟩,Z2837,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4175,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R (R Z6309 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),(R (R Z7448 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2868⟩,⟨⟨(R Z352 u69 69),Z4720,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1169 u21 21),(R Z6622 u104 104),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2310 101),(R (R Z7739 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z605,(R Z5140 u43 43),Z605,Z605⟩,⟨(R u27 Z1377 27),(R Z6971 u94 94),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2563,Z3294⟩,⟨⟨Z754,(R (R Z5832 u43 43) u60 60),Z754,Z754⟩,⟨(R u27 Z1554 27),Z7184,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2738 101),Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4312,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z6478,Z1027,Z1027⟩,⟨(R u101 Z1941 101),(R (R Z7522 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2894⟩,⟨⟨Z406,(R Z4955 u12 12),Z406,Z406⟩,⟨Z1202,(R (R Z6783 u34 34) u98 98),Z1202,Z1202⟩,⟨Z2374,(R (R Z7762 u34 34) u98 98),Z2374,Z2374⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z666 u69 69),Z5315,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,(R Z7001 u104 104),Z1394,Z1394⟩,Z2594,Z3351⟩,⟨⟨(R u48 Z787 48),(R (R Z5992 u34 34) u98 98),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R u91 Z1597 91),(R (R Z7256 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2791,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4456,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1077 85),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1998 101),(R Z7639 u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z5048 u12 12) u60 60),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1236,(R Z6848 u104 104),Z1236,Z1236⟩,⟨(R Z2432 u112 112),(R Z7806 u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,(R Z3206 u94 94)⟩,⟨⟨Z683,(R Z5409 u60 60),Z683,Z683⟩,⟨Z1457,(R (R Z7085 u34 34) u98 98),Z1457,Z1457⟩,Z2648,Z3390⟩,⟨⟨Z883,Z6068,Z883,Z883⟩,⟨Z1651,(R Z7335 u104 104),Z1651,Z1651⟩,Z2810,Z3811⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4608 u42 42),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z6582,Z1115,Z1115⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z7688 u34 34) u94 94) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z511,Z5089,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6907 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u48 Z2450 48),Z3260⟩,⟨⟨Z712,(R Z5506 u60 60),Z712,Z712⟩,⟨Z1510,(R (R Z7136 u34 34) u98 98),Z1510,Z1510⟩,Z2684,Z3491⟩,⟨⟨Z925,(R Z6190 u94 94),Z925,Z925⟩,⟨(R Z1813 u100 100),(R Z7372 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2842,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25118 ok25118)
