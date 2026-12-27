import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s42456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544365527102) (lf 1933420) (lf 57349)) (node (lf 1297089471254331416) (lf 1116999920173121560) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575997) (lf 9298275991627431346204) (lf 8657575997) (lf 8657575997)) (node (lf 128108474425541) (lf 127552744914956) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 110511187435657) (lf 3178765) (lf 130855037943876) (lf 110511187435657)) (node (lf 130304812916909) (lf 1008913530592428078) (lf 130304812916909) (lf 130304812916909)) (node (lf 127556839325892) (lf 8486340042399976734772) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150666052579048063144) (lf 103363622961166) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108257235091) (lf 3522881) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286613) (lf 1035951072684589152) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 8707493781512778776584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762097385646) (lf 127553281785876) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51129237069845) (lf 3285391) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 139654084034686) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 9445615746041636225032) (lf 1826911) (lf 1826911)) (node (lf 140754200461544) (lf 8191201130125690634266) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 1597575) (lf 70927023808609) (lf 107763951239216) (lf 1597575)) (node (lf 15503581351) (lf 131954482839580) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 8264916056523206393896) (lf 680003) (lf 680003)) (node (lf 61029808365639) (lf 107761535320076) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9887652997285959254020) (lf 3227925) (lf 127556637229126) (lf 9887652997285959254020)) (node (lf 11879702695) (lf 1116999922052169780) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 9150611983537613340730) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 7231970431693979353102) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838725143) (lf 3342667) (lf 5838725143) (lf 5838725143)) (node (lf 1396149973103722518) (lf 136355549569144) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6376104027) (lf 8117233999950018412552) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011731804336) (lf 8707709960891962720276) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 121506572230805) (lf 3506553) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 1080973871932833816) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612375) (lf 8707863076682223829000) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 120956614574106) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 141304358969569) (lf 8707854091473201627184) (lf 13221601413)) (node (lf 101716705222793) (lf 1135014319085289502) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 9371846801737359360040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 140746884644876) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 783713206245908614) (lf 3506473) (lf 129757136912476) (lf 783713206245908614)) (node (lf 26941189365801) (lf 1035935129564659776) (lf 26941189365801) (lf 26941189365801)) (node (lf 22549364808) (lf 1080987069293789256) (lf 22549364808) (lf 22549364808)) (node (lf 139104127639781) (lf 120955809267726) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 3825410057) (lf 3490135) (lf 3825410057) (lf 3825410057)) (node (lf 3825541145) (lf 1008893187614048286) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 9445426594857286320136) (lf 14698569883) (lf 14698569883)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 2080595983) (lf 107212853870620) (lf 2080595983) (lf 2080595983)) (node (lf 139100905906333) (lf 6862972507520915324956) (lf 139100905906333) (lf 139100905906333)) (node (lf 794719) (lf 8707502790911056789516) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 107763951239216) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134610055) (lf 9482770506747171700928) (lf 129754989428796) (lf 10134610055)) (node (lf 128655344124076) (lf 878304193461829676) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646665) (lf 8265006130714777223212) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 7305577264003856629774) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 3522869) (lf 9445732885811436437596) (lf 1812127763)) (node (lf 132503030849681) (lf 1144024269602144328) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995510293) (lf 1135039062526099552) (lf 51132995510293) (lf 51132995510293)) (node (lf 1648386740300103782) (lf 7231817312605183361044) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751533025091610) (lf 1144024266179592264) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218715) (lf 8781442887394336833544) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549845) (lf 1261594) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 136352529252472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 8265042150715703230492) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 6936669403027247153164) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527037) (lf 120959433146436) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548869) (lf 141304358887615) (lf 129757136912476) (lf 548869)) (node (lf 1335331) (lf 878294296783290396) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 1080956280149180446) (lf 141300197744817) (lf 141300197744817)) (node (lf 134705812644037) (lf 7231916387398939181068) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7379382255801213173892) (lf 3293453) (lf 8781641078763290329156) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1116999921649516590) (lf 1433647) (lf 1433647)) (node (lf 127556839325832) (lf 1080969475765305396) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052578913616040) (lf 120955809267726) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117108257235077) (lf 3227973) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 1117015865977405536) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 78074452492296) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107185) (lf 7231916391796985692180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1946329101) (lf 3359091) (lf 1946329101) (lf 1946329101)) (node (lf 35738221977645) (lf 1080949682676662296) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451359) (lf 9445624753240890982408) (lf 69825364451359) (lf 69825364451359)) (node (lf 140754200363192) (lf 107762474844186) (lf 140754200363192) (lf 140754200363192)))) (node (node (node (lf 873787397950718084) (lf 70926889590849) (lf 8707746005082144538672) (lf 873787397950718084)) (node (lf 57727112241161) (lf 878294296917508126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 6862999535715749363752) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 8707745985290935238668) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 918820095555379332) (lf 3162395) (lf 8781641079862801956934) (lf 918820095555379332)) (node (lf 97318524477583) (lf 900827140340645946) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 8412616123096857378880) (lf 15906480325) (lf 15906480325)) (node (lf 2056427) (lf 8560136005003482988558) (lf 2056427) (lf 2056427))) (node (node (lf 14429659287) (lf 3260753) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 1144050657881211000) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 8781316786604770230280) (lf 8255168603) (lf 8255168603)) (node (lf 958547) (lf 8191237155624174780436) (lf 958547) (lf 958547))) (node (node (lf 103914386137229) (lf 3391869) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 8264852999531353325596) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699514015) (lf 9445777875628221857800) (lf 140202699514015) (lf 140202699514015)) (node (lf 16846250171) (lf 130852219371546) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1543577607) (lf 141304358772929) (lf 7305793462074738245692) (lf 1543577607)) (node (lf 828759099802173576) (lf 878304193193394216) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172895966150788) (lf 9150593959243499175976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500754985) (lf 8781641047976964751372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927837191354310790) (lf 3408175) (lf 129757271130206) (lf 927837191354310790)) (node (lf 1369121227842879528) (lf 1135014321366990912) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 130851414065166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 828746454143238280) (lf 3195229) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622761) (lf 131952670801960) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 108860778528776) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131061) (lf 8560280123490093989908) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375596055) (lf 107214061830190) (lf 6375596055) (lf 6375596055)) (node (lf 9298023808194401632412) (lf 7379508363183486566428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838173) (lf 81373255860236) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768221) (lf 122057602613296) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13356032135) (lf 9482761497348356702400) (lf 8707854098070271393852) (lf 13356032135)) (node (lf 33538393350157) (lf 963877534184423468) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 1080973873275011116) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 8707529813608332689422) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3473719) (lf 8781695136252470034526) (lf 14161191059)) (node (lf 132504104607917) (lf 1035944475614822484) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509764628) (lf 9372081019704308629600) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13503584176538450182190) (lf 8191048004439824875540) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845873339) (lf 131955757809750) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218709) (lf 8117414143935113560072) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 129752707727386) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140077751713934) (lf 878294296514854936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1080980469271134236) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 8191048000041778364428) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131196) (lf 130855037943876) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548883) (lf 1153061709118554302) (lf 130856782774366) (lf 548883)) (node (lf 2751782947) (lf 878304192388087836) (lf 2751782947) (lf 2751782947)) (node (lf 869299194305118384) (lf 8486340030305348829214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1062977070778040516) (lf 8781442889593360089100) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7379454317793767399556) (lf 3244303) (lf 8781650085962545086532) (lf 7379454317793767399556)) (node (lf 61027123601455) (lf 878307492533633076) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695949) (lf 9298167918430513791028) (lf 1695949) (lf 1695949)) (node (lf 8255283307) (lf 130851414065166) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822122132367603810436) (lf 3162439) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134153036562613) (lf 131956697751652) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 8190993954647226564616) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347177) (lf 8191147083631627206676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6241361933) (lf 3506547) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311901) (lf 1080956279746527256) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357932669026334) (lf 129751499767816) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 8389615707) (lf 8781532969282489057306) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630585349) (lf 14167680482238421270592) (lf 120958090969136) (lf 4630585349)) (node (lf 10920940896786848227366) (lf 878307491057238046) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 55531042021381) (lf 9150422822457658785832) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 8117459182130410602508) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 3326235) (lf 9445732873716808532038) (lf 1171471)) (node (lf 131403519221903) (lf 1116999922454822970) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 9298167925027583557696) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478765) (lf 8191237152325639897102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429708439) (lf 3391829) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 131951597060120) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 7231817306008113594376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1666398940121808978) (lf 9445615752638705991700) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 846763051944411276) (lf 3383707) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557138589) (lf 7379454319987958022172) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 5682236762817187397644) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889607277) (lf 8707854079378573721626) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2617368583) (lf 141304224686305) (lf 8560172059089269456956) (lf 2617368583)) (node (lf 11745468579) (lf 1008913530189774888) (lf 11745468579) (lf 11745468579)) (node (lf 12027664485213765386246) (lf 1080989266169593896) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731139051561) (lf 8781650055176219508748) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 97316510998665) (lf 3211569) (lf 130857453863016) (lf 97316510998665)) (node (lf 106114751783085) (lf 1008916280780783688) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9371981927318366765128) (lf 14698586323) (lf 14698586323)) (node (lf 8855504637150434525356) (lf 8781641049076476379150) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101165338640520) (lf 3162463) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 131953476108340) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 127552476479496) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 8781650059574266019860) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882882575) (lf 109964250185800) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 8264979100320919928860) (lf 4362592303) (lf 4362592303)) (node (lf 15101313244) (lf 8117234002149041668108) (lf 15101313244) (lf 15101313244)) (node (lf 139105067049149) (lf 108864268189756) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 8191246189211708604484) (lf 9740205143286557491204)) (node (lf 1351139265865973805) (lf 131954482970668) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 4899512329) (lf 6862999539014284247086) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388457) (lf 7231817309306648477710) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 3391803) (lf 9445804950002544263272) (lf 1220629)) (node (lf 132503030800529) (lf 1144030866671910996) (lf 132503030800529) (lf 132503030800529)) (node (lf 134705007206597) (lf 5460866824533992112136) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192058031) (lf 9445426601454356086804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981886983952621714) (lf 3539303) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 1117015862554853472) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717709) (lf 8781496930589865377800) (lf 139103053717709) (lf 139103053717709)) (node (lf 1693423836756607080) (lf 96767358402586) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 4362330137) (lf 878304192119652376) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 9150593952646429409308) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 9445426597056309575692) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872510601273245884) (lf 122059079008326) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1335429) (lf 2105473) (lf 140753461313646) (lf 1335429)) (node (lf 11342766243) (lf 963877533110681628) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231119024) (lf 9371846796239801221150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 8560136003903971360780) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3358995) (lf 8781713136357328388164) (lf 1155085)) (node (lf 11142112670088899641358) (lf 1008913530995081268) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695939) (lf 8486511182484352008250) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 8117360104038119899150) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 3490121) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516153) (lf 131956831969382) (lf 516153) (lf 516153)) (node (lf 118211594469526) (lf 5682263782215928414216) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153054011731837160) (lf 7305757411287486660628) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 51131384569877) (lf 3408249) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899919687708) (lf 8264979098121896673304) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202833862871) (lf 8560280116893024223240) (lf 140202833862871) (lf 140202833862871)) (node (lf 8255266875) (lf 8560181047596826542106) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 9463472261) (lf 141304359002353) (lf 130853695766576) (lf 9463472261)) (node (lf 10920940896786848227336) (lf 1008913529518686238) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 11953940565910645915652) (lf 8412616109902717845544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1044962122311188646) (lf 122055186694156) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 87420906365063) (lf 3326241) (lf 8781713137456840015942) (lf 87420906365063)) (node (lf 131403384938639) (lf 954870336271843392) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 1144046259633373248) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399517228) (lf 8191246159524894654478) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1677910037) (lf 3359063) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 131951865495580) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 8191047997842755108872) (lf 14832853147) (lf 14832853147)) (node (lf 2056419) (lf 8707754996888236507156) (lf 2056419) (lf 2056419))) (node (node (lf 8117414155484147122316) (lf 3506559) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 8486258964412544385052) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338141) (lf 7231763265011608305676) (lf 6510338141) (lf 6510338141)) (node (lf 70926889361469) (lf 8707863086577828479002) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 9597689991) (lf 141303956250817) (lf 8781541995173441486908) (lf 9597689991)) (node (lf 15772115117) (lf 1116999921246863400) (lf 15772115117) (lf 15772115117)) (node (lf 7896134315035445444742) (lf 9298275998224501112872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 9445795892225754628108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 96766755192968) (lf 3391797) (lf 140753461313646) (lf 96766755192968)) (node (lf 97318524493969) (lf 1117002671837872200) (lf 97318524493969) (lf 97318524493969)) (node (lf 8043744303020015894674) (lf 1080987070233313366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 8781713106670514438158) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 3342687) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 1026930675867746376) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 7231916385199915925512) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 96767358402586) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592731) (lf 125357412974692) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 7379562406379015110684) (lf 4228341791) (lf 4228341791)) (node (lf 17181712604) (lf 8781316788803793485836) (lf 17181712604) (lf 17181712604)) (node (lf 141304224653533) (lf 129754989428796) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 84122371432583) (lf 3178761) (lf 120959433146436) (lf 84122371432583)) (node (lf 12684992653) (lf 878300895061114926) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 1080973873409228846) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 8559982882616152113166) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801187861) (lf 3195197) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 1117010368419266646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269653364932) (lf 76974940848136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372026984762366017742) (lf 108861583835156) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4093878299) (lf 3195245) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026797) (lf 1117019161089736806) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 8191237149027105013768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1693423836756508728) (lf 7231970438291049119770) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 6509797401) (lf 1008913529116033048) (lf 6509797401) (lf 6509797401)) (node (lf 4362592317) (lf 9150611967044938924060) (lf 4362592317) (lf 4362592317)) (node (lf 107598678076773038304280644) (lf 108861046964236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093889002893577404510) (lf 140750776959046) (lf 14093889002893577404510) (lf 14093889002893577404510)))))) (node (node (node (node (node (lf 90117) (lf 141304358985967) (lf 1949806) (lf 90117)) (node (lf 1297089473536049180) (lf 1135014318682636312) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8657575993) (lf 9372062967922403770396) (lf 8657575993) (lf 8657575993)) (node (lf 130307497681093) (lf 129751768203276) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 110512261177481) (lf 3195149) (lf 140750642741316) (lf 110512261177481)) (node (lf 130304007577741) (lf 1026927929101942830) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514207752328) (lf 9150422829054728552500) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855486620552901755048) (lf 107761669537806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387172460931514421) (lf 131956428505099) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1098999269653250196) (lf 8781280757807751200776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372022478413690945710) (lf 129752305074196) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025421) (lf 3309935) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 6862891440528599253016) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 108860778528776) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410180968632) (lf 8560136011600552755226) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335443) (lf 70927023808577) (lf 8117450194722365145136) (lf 1335443)) (node (lf 15503515783) (lf 1116999920441557020) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 1080958479843557416) (lf 811075) (lf 811075)) (node (lf 61029808136231) (lf 8117450174931155845132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3277077) (lf 129755660517446) (lf 95118293082253)) (node (lf 12819243183) (lf 1135014320561684532) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 9150620990736868098106) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 7305757407988951777294) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 138554572824700) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 8191020976244990836744) (lf 6241869907) (lf 6241869907)) (node (lf 1153054011597586608) (lf 7305793440084505690132) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 103914386186381) (lf 3539321) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665325) (lf 9371846792941266337816) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245099679) (lf 8781650052977196253192) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 122056126218266) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221666949) (lf 141304358969537) (lf 8781641067768174051376) (lf 13221666949)) (node (lf 128105521225897) (lf 1144021518340046878) (lf 128105521225897) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 8265096200508301541416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 8191345237617185357836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927828394321764486) (lf 3522857) (lf 130856648556636) (lf 927828394321764486)) (node (lf 35737416622125) (lf 131954280783936) (lf 35737416622125) (lf 35737416622125)) (node (lf 2752584) (lf 9371954905720602493000) (lf 2752584) (lf 2752584)) (node (lf 139104396091621) (lf 122055320911886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639529) (lf 131951999713310) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 96766150443016) (lf 16846119067) (lf 16846119067)) (node (lf 8389599349) (lf 129752305074196) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228112411) (lf 107212988088350) (lf 4228112411) (lf 4228112411)) (node (lf 7084401006900703232156) (lf 8264925057125391384604) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838175) (lf 8781289767206029213708) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 108863462883376) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 9482770506747171569856) (lf 130854501072956) (lf 11208351879)) (node (lf 128655344107682) (lf 878307491996762156) (lf 128655344107682) (lf 128655344107682)) (node (lf 4899528773) (lf 1080969475228434476) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 81373390077966) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10109185061857406386195) (lf 3359031) (lf 8707908158857985982556) (lf 10109185061857406386195)) (node (lf 97318390276241) (lf 963886881576763476) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327672045589) (lf 1144046261780856928) (lf 64327672045589) (lf 64327672045589)) (node (lf 1648378493627318318) (lf 7305604288900155785236) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819341499) (lf 1026937272937513044) (lf 12819341499) (lf 12819341499)) (node (lf 123709890977949) (lf 7231970428395444469768) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549813) (lf 120956614574106) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 138551552508028) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 1080973872201269276) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 7231817308207136849932) (lf 15772459235) (lf 15772459235)) (node (lf 139104664395965) (lf 122058944790596) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 90119) (lf 141304358756543) (lf 130856648556636) (lf 90119)) (node (lf 1368227) (lf 878296495806578716) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 1080959578684112926) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 7305703363693911605260) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379454313395251101828) (lf 3326221) (lf 9445723865418042146884) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 1135014320159031342) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 1080973873811882036) (lf 127556839309448) (lf 127556839309448)) (node (lf 1925227) (lf 122055320911886) (lf 1925227) (lf 1925227))) (node (node (lf 117110136316053) (lf 3260741) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 1135030264486920288) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540282755446358038) (lf 6493893499862860808200) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 141303419363561) (lf 7305703368091958116372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4093878293) (lf 3391859) (lf 4093878293) (lf 4093878293)) (node (lf 35738221977629) (lf 6862900447727854010392) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 120955406614536) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 8117450182627737239578) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 70926889394241) (lf 8781532981377116962864) (lf 1089541)) (node (lf 31339370061833) (lf 878296495940796446) (lf 31339370061833) (lf 31339370061833)) (node (lf 1859779) (lf 7084360464600666636328) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 8781532961585907662860) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 918828891648401540) (lf 3195163) (lf 9445723866517553774662) (lf 918828891648401540)) (node (lf 131403519221927) (lf 1008913531397734458) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 9371846814931498893376) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 8707709957593427836942) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3293521) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 1144052856904466556) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 9445399573259522048008) (lf 6376087579) (lf 6376087579)) (node (lf 1007715) (lf 8560172037099036901396) (lf 1007715) (lf 1007715))) (node (node (lf 121506572181645) (lf 3416479) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 1080950782456741916) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194702) (lf 8781713103371979554824) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 140747824168986) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617319431) (lf 141304224751857) (lf 107764756545596) (lf 2617319431)) (node (lf 1044936280432255142) (lf 878307491728326696) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 9445723834631716569100) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79724190736521) (lf 3440943) (lf 130856782774366) (lf 79724190736521)) (node (lf 1369129474381430828) (lf 1144021520621748288) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 9371972920119112007752) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 140747018862606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122707067016) (lf 3244381) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416622745) (lf 131952939237420) (lf 12416622745) (lf 12416622745)) (node (lf 51133398294557) (lf 1114120) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566565) (lf 8707854076080038838292) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228112399) (lf 107214464483380) (lf 4228112399) (lf 4228112399)) (node (lf 9298023808193998979228) (lf 9150395794262824747036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1056865) (lf 6936642381429482881036) (lf 1056865) (lf 1056865)) (node (lf 141304224768189) (lf 129754184122416) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1122313) (lf 3162371) (lf 8781641074365243818044) (lf 1122313)) (node (lf 59927477755949) (lf 1008913530458210348) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528713) (lf 9371846803936382615596) (lf 4899528713) (lf 4899528713)) (node (lf 128108608430249) (lf 8781316789903305113614) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403111059) (lf 3506487) (lf 8781713150650979549278) (lf 10403111059)) (node (lf 132503030833297) (lf 131955624009812) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330785989) (lf 1080990369707769956) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192090855) (lf 8559982885914686996500) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 1026943870007279712) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 8191201120230085984264) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298276040562678857908) (lf 130852219371546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080612377) (lf 878296495538143256) (lf 2080612377) (lf 2080612377)) (node (lf 12819325103) (lf 8412724189696705167388) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 8559982881516640485388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345000124) (lf 140750642741316) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061709118423230) (lf 140752387571806) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 878307490923020316) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 9150422816960100646942) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099005867797004484) (lf 7231970430594467725324) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 106507) (lf 3260687) (lf 9445732872617296904260) (lf 106507)) (node (lf 61026184060943) (lf 900827139937992756) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 8265006138411358617658) (lf 1679555) (lf 1679555)) (node (lf 7449960547) (lf 140747018862606) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230220957885309074) (lf 3211591) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675520925844) (lf 1117018065000661092) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976533143) (lf 8707502788712033533960) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 8707655917696434176020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 6862999526919656341528) (lf 33538661785629) (lf 33538661785629)) (node (lf 12913288357932668993566) (lf 130851011411976) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 8389615675) (lf 9445615755937240875034) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 14167680482238152835136) (lf 122057602613296) (lf 1409392645)) (node (lf 10920940892388331929608) (lf 900827138461597726) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 11953940565910847266882) (lf 7379562412976084877352) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143297191) (lf 8191246158425383026700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1215988393071165446) (lf 3178785) (lf 8707908146763358076998) (lf 1215988393071165446)) (node (lf 11745419407) (lf 1135014320964337722) (lf 11745419407) (lf 11745419407)) (node (lf 14966972615) (lf 9371954901322555981888) (lf 14966972615) (lf 14966972615)) (node (lf 68726792429613) (lf 8781532962685419290638) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642887) (lf 3424597) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 711654512695427100) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 7305604282303086018568) (lf 14967087323) (lf 14967087323)) (node (lf 2056437) (lf 108861583835156) (lf 2056437) (lf 2056437))) (node (node (lf 990878240020267148) (lf 3408255) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139101174472885) (lf 7822176177757792567324) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 78074720927756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727732019293) (lf 8781641055673546145818) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4764852231) (lf 141304224686273) (lf 8707746011679214305340) (lf 4764852231)) (node (lf 12550791341) (lf 1026927928699289640) (lf 12550791341) (lf 12550791341)) (node (lf 12027736542807803314182) (lf 9150611973642008690728) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500509225) (lf 9445732841830971326476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79724123619464) (lf 3309873) (lf 140753058660456) (lf 79724123619464)) (node (lf 97318524526737) (lf 1026930679290298440) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 1135039060915486792) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 9445723835731228196878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101165338624136) (lf 3211615) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711688377) (lf 131953878761530) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 129751499767816) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 8781695095570539806740) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 116561319952468) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 8486340029205837201436) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 8191020978444014092300) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 1540156) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 8560181070686570725444) (lf 9740205152082650513412)) (node (lf 12685025453) (lf 1116999921515298860) (lf 12685025453) (lf 12685025453)) (node (lf 57729259970569) (lf 8486340039101441851438) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 7305604285601620901902) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3440955) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 1008923977362178134) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 5682227753418909384712) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735759) (lf 96766955749396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1286173) (lf 3309929) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261210) (lf 131956697333860) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103053717661) (lf 7305793433487435923464) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710125199416) (lf 8117360110635189665818) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6509813785) (lf 878307490654584856) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 9298167905236374257692) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971973) (lf 96766418878476) (lf 59930430971973) (lf 59930430971973)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 70927023841401) (lf 103365904662576) (lf 1597573)) (node (lf 11745435815) (lf 1008913529384468508) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620096901296) (lf 1080987066475216926) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273482311) (lf 8707709956493916209164) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1206980094170578948) (lf 3391763) (lf 9445795923012080205892) (lf 1206980094170578948)) (node (lf 11142328850567662002214) (lf 1026927929504596020) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794255) (lf 1080987068354265146) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 8191147080333092323342) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 466983) (lf 1117019164512288870) (lf 466983) (lf 466983)) (node (lf 122060220711062) (lf 81372987424776) (lf 122060220711062) (lf 122060220711062)) (node (lf 9445818464107210014896) (lf 103364025614356) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 51131384569869) (lf 3424633) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 8486340027006813945880) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 8707854069482969071624) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 8707755000186771390490) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000343173) (lf 141304359002337) (lf 140749300564016) (lf 10000343173)) (node (lf 97318121824393) (lf 1026927928028200990) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747322053) (lf 8486403086197690269736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166769830) (lf 127552744914956) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 96217938927759) (lf 3375401) (lf 9445804931310846591046) (lf 96217938927759)) (node (lf 131404458745999) (lf 963877535526600768) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 9371900862525073948744) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845590572) (lf 8707754993589701623822) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1677910025) (lf 3408215) (lf 1677910025) (lf 1677910025)) (node (lf 4362543145) (lf 1116978479159509020) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 8559982879317617229832) (lf 14967070931) (lf 14967070931)) (node (lf 2056403) (lf 8781541973183208931348) (lf 2056403) (lf 2056403))) (node (node (lf 990895282651824268) (lf 3539327) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 103915996946589) (lf 1080956280014962716) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 78074720927756) (lf 70925010329693) (lf 70925010329693)) (node (lf 68727329366109) (lf 8781650062872800903194) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10134560903) (lf 141303956119745) (lf 120958896275516) (lf 10134560903)) (node (lf 12550791331) (lf 1135014319756378152) (lf 12550791331) (lf 12550791331)) (node (lf 8486430125394151096454) (lf 9372080988917983051816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 81373390077966) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 96766755176584) (lf 3424565) (lf 8560289170271767347292) (lf 96766755176584)) (node (lf 132503030849705) (lf 1135017070347386952) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 1080989269927690336) (lf 1744981) (lf 1744981)) (node (lf 69826438324327) (lf 84672327663636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85232590831888008332066826) (lf 3514795) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405299277976) (lf 1035937875122503752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492372788973043740) (lf 96766150443016) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114389) (lf 103364428267546) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218043535) (lf 126456924602470) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 8265006121918684200988) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 9445399575458545303564) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653501) (lf 130854501072956) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 92918464454791) (lf 3211529) (lf 122058944790596) (lf 92918464454791)) (node (lf 15906349229) (lf 878307492130979886) (lf 15906349229) (lf 15906349229)) (node (lf 110514274869385) (lf 9371846805035894243374) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 8707556835206096961550) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 1135024766928781398) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 990909030104334484) (lf 8117197971152999383048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372026984762366017710) (lf 1212436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6241361947) (lf 3309933) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026781) (lf 1135033559599251558) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 8560172030501967134728) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956283625) (lf 7305757414586021543962) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6510092317) (lf 1026927927625547800) (lf 6510092317) (lf 6510092317)) (node (lf 4362575929) (lf 9150620974244193681436) (lf 4362575929) (lf 4362575929)) (node (lf 13134604257418583777378) (lf 1146892) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 14093889002893577404478) (lf 1802332) (lf 14093889002893577404478) (lf 14093889002893577404478)))))) (node (node (node (node (node (lf 155653) (lf 141304358985951) (lf 2097280) (lf 155653)) (node (lf 1297089473536049176) (lf 1144021517937393688) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8657575985) (lf 9372080982320913285148) (lf 8657575985) (lf 8657575985)) (node (lf 134706081112293) (lf 130851279847436) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 110512261243017) (lf 3244301) (lf 8191345268403510935620) (lf 110512261243017)) (node (lf 130304812884109) (lf 1035935128356700206) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044945627757707400) (lf 9297996781644673400884) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150634525732254580904) (lf 108861181181966) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516339658901) (lf 3178821) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363716799950966136852) (lf 131956428505155) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1761367) (lf 5460875831733246869512) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 130851816718356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129237069837) (lf 3342703) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 7379400274593406222360) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 8117459179931387346952) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754200461496) (lf 8707709964190497603610) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 1597587) (lf 70927023611969) (lf 8191237171017337569328) (lf 1597587)) (node (lf 1384489) (lf 1135014318951071772) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 6862972514117985091624) (lf 1614019) (lf 1614019)) (node (lf 13208364209916567371814) (lf 8191237151226128269324) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 112711552868493) (lf 3326229) (lf 130855172161606) (lf 112711552868493)) (node (lf 11879702671) (lf 1144021519816441908) (lf 11879702671) (lf 11879702671)) (node (lf 1053962173398220994) (lf 9298276008120105762874) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1958123) (lf 103363622961166) (lf 1958123) (lf 1958123))) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 139654084452478) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 8559955857719852957704) (lf 8255152219) (lf 8255152219)) (node (lf 1007733) (lf 107762072190996) (lf 1007733) (lf 1007733))) (node (node (lf 121506572230797) (lf 3187075) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 1080987066072563736) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612319) (lf 9445732839631948070920) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 127553684439066) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1105927) (lf 141304358904033) (lf 8781650074967428808752) (lf 1105927)) (node (lf 128104984289417) (lf 878297596123529256) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 9298113868637915480104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 8560280119092047478796) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 927837190414786694) (lf 3440941) (lf 140752253354076) (lf 927837190414786694)) (node (lf 35737416622121) (lf 131954483134528) (lf 35737416622121) (lf 35737416622121)) (node (lf 2752608) (lf 8486529204579442917448) (lf 2752608) (lf 2752608)) (node (lf 132507057823917) (lf 127552879132686) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84122774184073) (lf 3490139) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 900812294115098664) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 103363220307976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 130851816718356) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375596059) (lf 107213659177000) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697964) (lf 6862999529118679597084) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838173) (lf 9445372553860781031436) (lf 8657838173) (lf 8657838173)) (node (lf 114852565098911132447113276) (lf 1441840) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 9482770506746634698944) (lf 140750105870396) (lf 13355835527)) (node (lf 128655344124066) (lf 900827139401121836) (lf 128655344124066) (lf 128655344124066)) (node (lf 57729259987013) (lf 9150449846254446313516) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 8191020979543525720078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3408183) (lf 8781713149551467921500) (lf 10134659219)) (node (lf 132503030833321) (lf 1008922877850550356) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544200348022960848916) (lf 9298276029010826690656) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1648386740300103726) (lf 84672327663636) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528627387) (lf 1035944472192270420) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766869) (lf 7305757404690416893960) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547861) (lf 122056126218266) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459918) (lf 139651064135806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 9298059818845317169180) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 84671790792716) (lf 15369789603) (lf 15369789603)) (node (lf 139104127525053) (lf 127556503011396) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 155655) (lf 140204578824415) (lf 140752253354076) (lf 155655)) (node (lf 1859747) (lf 878297595318222876) (lf 1859747) (lf 1859747)) (node (lf 141300197728433) (lf 6862999530218191224862) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041039229124) (lf 96766418878476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793297612932) (lf 3162383) (lf 8560289157077627813956) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 1144021519413788718) (lf 61026184060967) (lf 61026184060967)) (node (lf 876635) (lf 9371846808334429126708) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 3293509) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460757) (lf 1144037463741677664) (lf 134702859460757) (lf 134702859460757)) (node (lf 1540278906820018198) (lf 7231763262812585050120) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 132507192074417) (lf 96766955749396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6241361941) (lf 3424627) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311925) (lf 1080950782188306456) (lf 68723839311925) (lf 68723839311925)) (node (lf 12913288357932669026390) (lf 122054918258696) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8523849851) (lf 8191237158922709663770) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 70926620958785) (lf 108863462883376) (lf 872488965)) (node (lf 57727649128457) (lf 878300893987373086) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 8264979106917989695528) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 9445615748240659480588) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828892453732493) (lf 3277083) (lf 8560289158177139441734) (lf 918828892453732493)) (node (lf 105015240155279) (lf 1035935129162006586) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 1080987068756918336) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478821) (lf 8781496933888400261134) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642899) (lf 3342673) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 900803498022076440) (lf 1368215) (lf 1368215)) (node (lf 6107586587) (lf 84671522357256) (lf 6107586587) (lf 6107586587)) (node (lf 1007699) (lf 8707745989688981749780) (lf 1007699) (lf 1007699))) (node (node (lf 121508719730837) (lf 3539325) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 6420223628153316507676) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 9445795890026731372552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 8191345245313766752282) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764803079) (lf 141304224751841) (lf 8117450201319434911804) (lf 4764803079)) (node (lf 1044931881915957384) (lf 900827139132686376) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 56630687899719) (lf 9371954888128416448552) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 8560289126291302236172) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 97316511015053) (lf 3457327) (lf 140752387571806) (lf 97316511015053)) (node (lf 1369129474381430824) (lf 954873085252239432) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107603027) (lf 1080990367828721736) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007368016167116) (lf 8191345238716696985614) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101165338640532) (lf 3277149) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622837) (lf 131953073455150) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 120955406614536) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 9445723839029763080212) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375596047) (lf 107214867136570) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 9297969746852769595420) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 7231790286609372577804) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180253) (lf 130853695766576) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 108864805060676) (lf 40134926082057)) (node (lf 59926672416781) (lf 1026927928967725100) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 1080987067414741036) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 9445399576558056931342) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161240211) (lf 3522871) (lf 9445804944504986124382) (lf 14161240211)) (node (lf 106114751733905) (lf 1117009268907638868) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785941) (lf 9150621013826612281444) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735787) (lf 8707556838504631844884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 981886983952629915) (lf 3457383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 1035951069262037088) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218701) (lf 8560136001704948105224) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 140747824168986) (lf 2039929) (lf 2039929))) (node (node (lf 4362330141) (lf 878297595049787416) (lf 4362330141) (lf 4362330141)) (node (lf 12819325087) (lf 8486511165991677591580) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8707556834106585333772) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 1622086) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1106053) (lf 1153061708313116862) (lf 130857722298476) (lf 1106053)) (node (lf 6912548903) (lf 900827138327379996) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151800) (lf 8265006123018195828766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260036) (lf 103363488743436) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 122891) (lf 3293455) (lf 8781695121958818873412) (lf 122891)) (node (lf 61026049777679) (lf 954870335466537012) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794253) (lf 1080969476167958586) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 7231916388498450808846) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230218758660702340) (lf 3227975) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134152768102548) (lf 1135032463510175844) (lf 134152768102548) (lf 134152768102548)) (node (lf 122060220809414) (lf 8781289765007005958152) (lf 122060220809414) (lf 122060220809414)) (node (lf 141303419347121) (lf 8781442893991406600212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 33537050976269) (lf 3252619) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 9150395792063801491480) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 140746616209416) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833435) (lf 108861986488346) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 4630618117) (lf 14167680481138641207360) (lf 127555160834096) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 954870333990141982) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953868501719538221060) (lf 8265006128515753967656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166999238) (lf 8707754992490189996044) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1215997189164187654) (lf 3211553) (lf 8781695123058330501190) (lf 1215997189164187654)) (node (lf 12819226767) (lf 1144021520219095098) (lf 12819226767) (lf 12819226767)) (node (lf 16040714439) (lf 1117024661869101120) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517284) (lf 9445615749340171108366) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7895918115861830975622) (lf 3473749) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 900805697045331996) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 84671522357256) (lf 14832853203) (lf 14832853203)) (node (lf 2007267) (lf 8117459186528457113620) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873428) (lf 3441023) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557073053) (lf 8264898035527627112476) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 6493893502061884063756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492573) (lf 9445723842328297963546) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4764917767) (lf 141304224555201) (lf 8781532987974186729532) (lf 4764917767)) (node (lf 15772016813) (lf 1035935127954047016) (lf 15772016813) (lf 15772016813)) (node (lf 127008023044231) (lf 1080990365681238056) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282128667113555558440) (lf 9445777877827245113356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 792713258540826760) (lf 3326257) (lf 130857722298476) (lf 792713258540826760)) (node (lf 132503030849709) (lf 1035937878545055816) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1144046260170244168) (lf 14698602707) (lf 14698602707)) (node (lf 9298226494919463764140) (lf 8560289127390813863950) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 3277151) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 131954281414720) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 130851011411976) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852433461) (lf 9445777882225291624468) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 117660831580246) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 9150422815860589019164) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 8559955859918876213260) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719069) (lf 120958896275516) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740205152083657170950) (lf 3547567) (lf 8781541999571487998020) (lf 9740205152083657170950)) (node (lf 11879686285) (lf 1135014320024813612) (lf 11879686285) (lf 11879686285)) (node (lf 7047028745) (lf 9150422825756193669166) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899561) (lf 84671925010446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3473723) (lf 46731190542357) (lf 46731190542357)) (node (lf 7084346957107568115856) (lf 1026938375871692886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134705007206549) (lf 76974940848136) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735727) (lf 103364025614356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946378261) (lf 3539307) (lf 1946378261) (lf 1946378261)) (node (lf 1548349) (lf 1135032460087623780) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 107761266884616) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1693423836756607032) (lf 8191147086930162090010) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 6510092319) (lf 900827138058944536) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 9371954881531346681884) (lf 17114325151) (lf 17114325151)) (node (lf 64328477483077) (lf 103363488743436) (lf 64328477483077) (lf 64328477483077)) (node (lf 70927023726687) (lf 129755660517446) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1204359) (lf 70927023841377) (lf 8707709976285125509168) (lf 1204359)) (node (lf 15503532199) (lf 1026927927893983260) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 1080989265498505246) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 8781496932788888633356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1206988890263601156) (lf 3178773) (lf 120959567364166) (lf 1206988890263601156)) (node (lf 91277957943850287122137102) (lf 1035935128759353396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925327) (lf 9150593969139103825978) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 8707655914397899292686) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (node (lf 466967) (lf 1135033563021803622) (lf 466967) (lf 466967)) (node (lf 999917328870719638) (lf 6936642379230459625480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1085498367919587504) (lf 8117414150532183326740) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 86322065875085) (lf 3449251) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187757) (lf 9150422813661565763608) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862863) (lf 8781641045777941495816) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980599019) (lf 8781541976481743814682) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 141304359002305) (lf 8191345257408394657840) (lf 13221568645)) (node (lf 128104984289447) (lf 131954482855966) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 1080973873006575656) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 129751768203276) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113810124972175) (lf 3408169) (lf 122060555403356) (lf 113810124972175)) (node (lf 8781505959783715618958) (lf 1008913531800387648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 9371909869724328706120) (lf 16040714383) (lf 16040714383)) (node (lf 1639378441399468076) (lf 8781541969884674048014) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1677893641) (lf 3424599) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 1134992877669023772) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 8707556831907562078216) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 9445624759837960749076) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 3309953) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 9150341751067296202780) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338141) (lf 8117206980551277395980) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 8707908122574102265882) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 141303419248833) (lf 122058407919676) (lf 11208302727)) (node (lf 102266259734690) (lf 1144021519011135528) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466154191170060422) (lf 8264952087519248678956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 6493920524759159963662) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 3473717) (lf 8707863122861712195676) (lf 1812111379)) (node (lf 106114751783057) (lf 1144024264971190283) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132995625029) (lf 1080990369439334496) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438324271) (lf 6493947549655459119124) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590957989897477251082) (lf 3309923) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 131954818285640) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 8191147077034557440008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114357) (lf 107762474844186) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 16107307075) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 1080969474154692636) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 84671790792716) (lf 7181475939) (lf 7181475939)) (node (lf 141304224522429) (lf 108864805060676) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110512261111941) (lf 3227913) (lf 127556503011396) (lf 110512261111941)) (node (lf 15906218125) (lf 900827139535339566) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147913) (lf 1080987067548958766) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 9445426598155821203470) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497287824) (lf 1144031966183538774) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1098999269653364884) (lf 8190984947447971807240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8855513644349823500462) (lf 120956211920916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944730714125) (lf 3342701) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 136355549151352) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 8707745983091911983112) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956283577) (lf 103364428267546) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6510092313) (lf 131951596429336) (lf 6510092313) (lf 6510092313)) (node (lf 4362575921) (lf 1117024659453181980) (lf 4362575921) (lf 4362575921)) (node (lf 13134604255219359170628) (lf 120955675049996) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 14093889002893577273406) (lf 1818718) (lf 14093889002893577273406) (lf 14093889002893577273406)))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 122060555403356) (lf 286725)) (node (lf 1297089473536032792) (lf 878288799225069596) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 96718788228421268288241712) (lf 6862945487022662680606) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307766132933) (lf 140746884644876) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 6198790635083801870468) (lf 3260685) (lf 8560280149878373056580) (lf 6198790635083801870468)) (node (lf 1062952877965025420) (lf 131954482987054) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579047833768) (lf 1163278) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387172460663054356) (lf 131956429316192) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 52232641470535) (lf 5682236760618164142088) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363565) (lf 140747421515796) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51131384569883) (lf 3482023) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 8264843990133075312664) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 8191246156226359771144) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905574121656) (lf 7305793443383040573466) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1597603) (lf 70926889590881) (lf 8560172052492199690288) (lf 1597603)) (node (lf 26940786663433) (lf 1144021518205829148) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 8264925063722461151272) (lf 1630403) (lf 1630403)) (node (lf 13208337187768711561254) (lf 8560172032700990390284) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 774704907479523460) (lf 3490073) (lf 140750776959046) (lf 774704907479523460)) (node (lf 16040468655) (lf 878307492936286266) (lf 16040468655) (lf 16040468655)) (node (lf 14832738501) (lf 8265042170506912530496) (lf 14832738501) (lf 14832738501)) (node (lf 1925347) (lf 8117414147233648443406) (lf 1925347) (lf 1925347))) (node (node (lf 10268893319) (lf 3244369) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 1135043458626453624) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 8707529810309797806088) (lf 6241869851) (lf 6241869851)) (node (lf 958563) (lf 8117450179329202356244) (lf 958563) (lf 958563))) (node (node (lf 121508719730843) (lf 3219847) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 6862900449926877265948) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 8781695088973470040072) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 129752707727386) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 141304358904001) (lf 8781713125362212110384) (lf 1006706695)) (node (lf 128105521160329) (lf 878300894658461736) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 1080987067146305576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 8707854071681992327180) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927837191354318991) (lf 3359023) (lf 127558247841886) (lf 927837191354318991)) (node (lf 35737416605737) (lf 1116999922857476160) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549364808) (lf 1080989268317077576) (lf 22549364808) (lf 22549364808)) (node (lf 139104396091565) (lf 129751902421006) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094446217) (lf 3178845) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 1008898685172187176) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (node (lf 8121131093) (lf 8191345242015231868948) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080563215) (lf 107213927612460) (lf 2080563215) (lf 2080563215)) (node (lf 9298023808194401697948) (lf 7084360458003596869660) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 794717) (lf 5682263784414951669772) (lf 794717) (lf 794717)) (node (lf 141304224768237) (lf 120958090969136) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355901063) (lf 9482770504547611443392) (lf 8560280145480326545468) (lf 13355901063)) (node (lf 1417261) (lf 954870334929666092) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9371810775139363586092) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 8559955861018387841038) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3424567) (lf 9445795936206219739228) (lf 10403094675)) (node (lf 106114751766673) (lf 1026937276360065108) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262509879316) (lf 9372063005305799114848) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1648386740300070958) (lf 8117261028144852451348) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 120409073901723) (lf 3359079) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 1008923973939626070) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766813) (lf 103363220307976) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443547829) (lf 127553684439066) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 878287699444989976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 9371846795140289593372) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8117261023746805940236) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345131228) (lf 129755526299716) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548871) (lf 1153061709118554334) (lf 129757271130206) (lf 548871)) (node (lf 1368103) (lf 878300893853155356) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 8264979101420431556638) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008067021611234) (lf 8191147079233580695564) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7379454317793767399558) (lf 3211535) (lf 8707863109667572662340) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 878304193998700596) (lf 34637904994319) (lf 34637904994319)) (node (lf 1486246157188874250) (lf 1080987067951611956) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 7315742819) (lf 129751902421006) (lf 7315742819) (lf 7315742819))) (node (node (lf 6641530511650192507012) (lf 3342661) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103366442524820) (lf 1035953271707844708) (lf 103366442524820) (lf 103366442524820)) (node (lf 1540282755446259734) (lf 78074452492296) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 141303419363505) (lf 8117360107336654782484) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4093878285) (lf 3473779) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 6862945483724127797272) (lf 68723839311917) (lf 68723839311917)) (node (lf 12913153249393756520478) (lf 127552476479496) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 8389615723) (lf 8707745992987516633114) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 14167680482238421467232) (lf 8560181059691454447664) (lf 1409359877)) (node (lf 57728185999369) (lf 878304192522305566) (lf 57728185999369) (lf 57728185999369)) (node (lf 55531042054213) (lf 8486340035802906968104) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 108861046964236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828892453707908) (lf 3293467) (lf 8707863110767084290118) (lf 918828892453707908)) (node (lf 131404458762415) (lf 131954483085370) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 59930565189677) (lf 107761669537806) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671546503) (lf 3375445) (lf 10671546503) (lf 10671546503)) (node (lf 104465954029718) (lf 1008889889079164952) (lf 104465954029718) (lf 104465954029718)) (node (lf 8255135771) (lf 6936669400828223897608) (lf 8255135771) (lf 8255135771)) (node (lf 811091) (lf 8781532965983954173972) (lf 811091) (lf 811091))) (node (node (lf 121508719730829) (lf 3359103) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 6862945485923151052828) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 5460875833932270125068) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 8560280126788628873242) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 141304224751809) (lf 8191237177614407335996) (lf 1543626759)) (node (lf 1044936280432255112) (lf 954870334661230632) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12027736550504451858498) (lf 8486529186987256873000) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66527500738601) (lf 8707863078881247084556) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 97316511015049) (lf 3178801) (lf 129757942218856) (lf 97316511015049)) (node (lf 1369129474381414440) (lf 963880284506996808) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 9150620998433449492552) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 8560280120191559106574) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 828746454143238280) (lf 3342685) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526441) (lf 1008905282241953844) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 122054918258696) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566517) (lf 8560289130689348747284) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 107215269789760) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 7084387479601361141788) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668572) (lf 81373255860236) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067180221) (lf 107764756545596) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 8117459212916736180292) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 1035935128222482476) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047028805) (lf 9298167914032467279916) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 84671925010446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 945840594210685075) (lf 3359035) (lf 9445795942803289505896) (lf 945840594210685075)) (node (lf 132504104607913) (lf 1135023667417153620) (lf 132504104607913) (lf 132504104607913)) (node (lf 117112149942421) (lf 1144050660901109880) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 8781343814799604269076) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981886983818403986) (lf 3506535) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845889723) (lf 131956428898400) (lf 16845889723) (lf 16845889723)) (node (lf 139103322218653) (lf 8707709954294892953608) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926621024313) (lf 7231916395095520575514) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6509813789) (lf 878300893584719896) (lf 6509813789) (lf 6509813789)) (node (lf 17114325179) (lf 1080987066340999196) (lf 17114325179) (lf 17114325179)) (node (lf 57731139264581) (lf 8781343810401557757964) (lf 57731139264581) (lf 57731139264581)) (node (lf 9335178535360133824700) (lf 120959567364166) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 140753327095916) (lf 1204357)) (node (lf 6912598055) (lf 954870333855924252) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151792) (lf 1080969474288910366) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1099008067021611204) (lf 8117414146134136815628) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 221195) (lf 3326223) (lf 9445777908613570691140) (lf 221195)) (node (lf 61027123585039) (lf 963877534721294388) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925325) (lf 9371846811632964010042) (lf 1925325) (lf 1925325)) (node (lf 13355992209000642732130) (lf 96766553096206) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 7822230220957683957892) (lf 3293511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134153036538004) (lf 1144039662764933220) (lf 134153036538004) (lf 134153036538004)) (node (lf 122060220809366) (lf 9445372551661757775880) (lf 122060220809366) (lf 122060220809366)) (node (lf 141303419314353) (lf 7231970434992514236436) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 51129237020685) (lf 3375481) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 9371756720948718764056) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862875) (lf 8191345235418162102280) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833403) (lf 8191246166121964421146) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630683653) (lf 141304359002361) (lf 129754184122416) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 963877533244899358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11953940559313576148996) (lf 8265042157312772997160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071984270166999206) (lf 120955675049996) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1215997190170861578) (lf 3277089) (lf 9445777909713082318918) (lf 1215997190170861578)) (node (lf 16040452239) (lf 900827140743299136) (lf 16040452239) (lf 16040452239)) (node (lf 13893165199) (lf 1135039060378615872) (lf 13893165199) (lf 13893165199)) (node (lf 1639370194860933164) (lf 108861181181966) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 1008892088102420508) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 8117261021547782684680) (lf 16846135515) (lf 16846135515)) (node (lf 2007251) (lf 8191246162823429537812) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 3473791) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 8412471988117571960860) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 6936615359831718608908) (lf 1843297) (lf 1843297)) (node (lf 70926889492541) (lf 8560289133987883630618) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4765048839) (lf 141303956250849) (lf 108864268189756) (lf 4765048839)) (node (lf 12550774947) (lf 131954482937896) (lf 12550774947) (lf 12550774947)) (node (lf 8486466157489772093634) (lf 9150620980841263448104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757233557544) (lf 8781713105571002810380) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 96766755192972) (lf 3375413) (lf 140753327095916) (lf 96766755192972)) (node (lf 106114751783081) (lf 131954818703432) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 9372081006510169096264) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 8707908115977032499214) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 32437673631771) (lf 3318163) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 1008916277358231624) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 140746616209416) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 8781713109969049321492) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 123158389719136) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9297996768450533867548) (lf 4228341807) (lf 4228341807)) (node (lf 17181712606) (lf 8707529812508821061644) (lf 17181712606) (lf 17181712606)) (node (lf 141304224719037) (lf 127555966140476) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9445624786226239815748) (lf 9740205152083657170948)) (node (lf 15906250925) (lf 1144021519279570988) (lf 15906250925) (lf 15906250925)) (node (lf 12101532526851584983048) (lf 8412616113201252728878) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 128108474212521) (lf 8117261024846317568014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320616) (lf 131955758227542) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134704470204565) (lf 7305541231908302716936) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 107762072190996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946378253) (lf 3178861) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026805) (lf 131956831551590) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 8117450172732132589576) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1693419988130267192) (lf 8781442897289941483546) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 4362313753) (lf 954870333587488792) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 8486529180390187106332) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 107761535320076) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023726655) (lf 130855172161606) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1335431) (lf 70927023841345) (lf 7305793455477668479024) (lf 1335431)) (node (lf 15503515811) (lf 1035935127148740636) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 1144046257351671838) (lf 581699) (lf 581699)) (node (lf 57731273252903) (lf 7305793435686459179020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1206988891270258698) (lf 3195157) (lf 122059079008326) (lf 1206988891270258698)) (node (lf 11142328850567594819598) (lf 131954483036212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794243) (lf 9298167921729048674362) (lf 1794243) (lf 1794243)) (node (lf 1941739) (lf 8781442890692871716878) (lf 1941739) (lf 1941739))) (node (node (lf 5838675991) (lf 3260747) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 1144040762276560998) (lf 516119) (lf 516119)) (node (lf 1794139) (lf 81372987424776) (lf 1794139) (lf 1794139)) (node (lf 1153054011731837104) (lf 8560136008302017871892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 103914386186389) (lf 3473785) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187741) (lf 1080969473886257176) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 9445723832432693313544) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 9445624763136495632410) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 141304358969585) (lf 8560280138883256778800) (lf 10000375941)) (node (lf 128104447402121) (lf 1116999920575774750) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 9150485872852442087464) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 130851279847436) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3457321) (lf 127558113624156) (lf 113811198713999)) (node (lf 1450033) (lf 1026927930309902400) (lf 1450033) (lf 1450033)) (node (lf 22549364808) (lf 8412724213885960978504) (lf 22549364808) (lf 22549364808)) (node (lf 139104396091627) (lf 9445624756539425865742) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3825410069) (lf 3473751) (lf 3825410069) (lf 3825410069)) (node (lf 8120705081) (lf 1144000076923781148) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 8781343808202534502408) (lf 14967070875) (lf 14967070875)) (node (lf 137455329886418) (lf 120956211920916) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 2080595991) (lf 107212585435160) (lf 2080595991) (lf 2080595991)) (node (lf 139100905971869) (lf 9297915703657241051164) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 8190993956846249820172) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658419804) (lf 8781713113267584204826) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 9482770506747171700960) (lf 127555966140476) (lf 13355786375)) (node (lf 128654538801314) (lf 878300894926897196) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489704943750) (lf 8264979109117012951084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 7231790287708884205582) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5570207763) (lf 3506485) (lf 8781650099156684619868) (lf 5570207763)) (node (lf 132504104607919) (lf 1144024264971190339) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327672045637) (lf 1117024664016584800) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 6936669407425293664276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957988797898440714) (lf 3375461) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1414197357364871227) (lf 1117002668415320136) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123709890978005) (lf 8707655911099364409352) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549861) (lf 108861986488346) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771350710796430) (lf 16107724944) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 9298023790048298139676) (lf 8523341871) (lf 8523341871)) (node (lf 106993846205060452603936802) (lf 6493947545257412608012) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 139104664527069) (lf 1605700) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 92919001391241) (lf 3326217) (lf 129755526299716) (lf 92919001391241)) (node (lf 103915728511117) (lf 954870335063883822) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 8264979113515059462196) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 96766553096206) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371454885892) (lf 3440961) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 1026943873429831776) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 8559919828922833928200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372026984762365821102) (lf 122055723565076) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 33537051025429) (lf 3162479) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 138554572406908) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 8781532959386884407304) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956185273) (lf 8117414153830718210074) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1297071879068287000) (lf 131954482806808) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 70922862567473) (lf 1135039057962696732) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307766132963) (lf 122055186694156) (lf 130307766132963) (lf 130307766132963)) (node (lf 14093889002892771967038) (lf 1900648) (lf 14093889002892771967038) (lf 14093889002892771967038)))))))
set_option maxRecDepth 524288 in
private def p42456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2694459529b80b2032c0625299856e49c294bc0cb22e54a5602c80390196022a949c207252324b445cc8fb11714a3e25286a18d461a8439f528d87fa080a945c265003e0322944d10904c94a1e1a38410a50b04dc0885283841a0992940c8070dfd49fe3ab87eea4fb10ac39f48f9934e23e293dc351082149e62dd8558a4ef005c0b7488b91f6222a401c70b10061bfa45bc981116d49d62e58ff8a4d749ac9365273934e2522938c6a50dfd49be936899d11960a7a936c8e7064125ae4b5926b933a26d2934c6a50949499e06392658192498e02c80daa4bf14cc403925ea4c314cc92fc5cd0b61497602c80cb0185496e0c98558a4b3039c3f852578d4a099292ac0e724a714fc0b55251805a0272927c8d3125549362388d82a497125c159820b04bd49262e590c4a48f0ac40625245805a01ca921c36702d9490608883b1022948fe0bb921501ba4792456c981115948f62e390c2a4773f7c25385c71ff548e638786fea46f171c83c52358b8e38da919c03d011948c63e587d70e7d48be02f847b08b548b63de826f03361ae488a809ea457445435c52298e3a08b461e52278b8e42f28adc02d045a456a912c62d08f2116a911c13703fa023411282cea4430adc06248d392ae234a90fc92d0981477e01a91dea43b005c90dc4b1015d0866213910b065e116c22e8219096600a426b8516a433091c0a3808ca42f010c25384f308854536256914ca42b024c01981890135484e045808906aa0532908c21521e5483e2e384c692f7255c4bd45b3895602ba2d7c5b3093616ba906c49d094616b2379c6f30dda1292905c12d0a2d46561f79194a4130414189c34b0625223644689a510f107a6193832303d12486490848ea40f241c4925205813a480e26091b9911623ec496487d932a21f23c4c3530cf21e224d7d1b9135d48064d38978a3ff0d6489d51fd8cf647ba8fdc3e9108e10628fcc107029947de0c88f72a3eb055c1b051f3864e0c8c0ef51f1936226ba8f7c3570f0547b629581cf02b547ae1958418a3d3477404e51e7911e241e4d38906a3cb056c88c8880a3bf477c04d51e38cfe45aa8f0c4cf0a31477e21a91dd911623ec48751db922a265444851d992a2269449149019202240c4d648db933a236a8ebc0f7060923be4d888eea3ab0bc406b502f8cca474a438c8db06be21c44795027a05e118c81351d3843a18e28e8c32b0291473e0bb8ee0a39b17fc39f51cb83ca0c128e4c6750f05469619c91a4a38f1cec3f551c587e61bf28e1c34f07d20bbc20949398e8e443c3bb91b91271470611891278642449c45d48e18332379a43ac87511c146fe3cd880e926326ac49851b3a366050a8dec3b3068e46ee3b1831291c70c843bb88e3237326c44cb51af868646ba45fc987117d46de36387ec91ff23fc4cdc99d133546d63af87eaa36721cc4d051b18cde1c8a8d7c237235b1ddc8d5c8bf130e267a8d4c3470625469e1a18749234b1ddc18181e591b226620f0c1e1065607928d1c2eb0e4546861008883233f269c45a4edf9dbe061478e519d90ea24028cdc93f12db261c4b651998eb2465c192878293131d741a6878290ef21dc4c48730a32f178431c48fd91fa23664d588d8a32b1e9c409519390ee238c19049679362259a453c767062921ce43988a6a3231e9c39f518f87ae46363c9835ea317259c4d888baa31326c449c51878f362042451c98111451fc629c816a8fdb1fc439987ec98570cfc19c8c2aa30b04a48c1c4cf0a2d459e3ac9166a3031ce430746178ec21fba308c21f0bd218da20dc7330e7613f20a9c6110e6a185a0a5c153064e052a20bc41b0646105a8bfc3570eb61e1a8bec0e702d545ee02080a8a2f30fa44095177820e45d601f80a892e7103c204832e90df21bc4b94909932a24228b9c4af007e06ac054517186a61e22882c041220945be14e832111962674473445b884e116a8b6c041095602aa8b5c3570f11140e28b832b102513ee27d87370a0526de399873b09f11ffe1ef87ff053a26dc466c987119945a60948150849f087431d424d849a0c94127516786ae1e1a8b2c10b09fd458e1ac8788844308848b0c5e10c6d457e3ac8780a2bb145c39d8812a2b70274468c2c91106269c468515981860314045808902620fc41aa910aa27b11b489e5157854e1bf28aac41d0be600c421b486d813a22144368909086d454e4439151930225328a7c4d10e7d453634f84a4a2971a642525149841a1cfa8a3c27d0da1451629d873ea287014c8a0c293016944fe29f84a4813b024c04e513d809a01ca89dc7570f0902d604a80b4a2730a940625137803e006489ac245011544ce1aa824aa2630d4420c512f8a161cc449d912d9356262a488c9a5122144ae18191298642235c893c9b111c5449623390a6a247009c00f862d08b5448609e8200a23f014c05a510d87ea1e6c886511d9102446e4d2888ca233269445451179156269c447511592f6255c44451138a9a1d343e15111879e0de41af510f8996142a886c59f1076204a885c21d065d44261f787a706e5441e25e80c8a20b12ac222414f86aa04a428c90f9029e12cc02f808508b5440e1a88150a2031bdc87fc2210c7943f610e8636a1f7028c14350f98252145a87bc243047a0cba63ac3cf07a231d287ac33306ee101a879c5db0c492e56199833d1729) (q (ReplayFast.packedGroup 6 0x1f3497592df0e7d4e9638887eaa7474b8404d53a1839e02ca9cfc69f04ee4dca9cec27d01554e6e13b82450e260be29b7c03d26dd4e663e9873ea72f12b49cac7d90d994e4e2708434a72321a4433938f8f36205a9c6c3ef0f4e205a8e6c605239923ae2fd896511d54e2e248849d0da14e264b6889aa70f1a6438486d0891f22b424753858bda1b429c1c6990e0a1b429c0c5210aad4dfe445809aa6fb0fac1b9537b82c615042a1914904c54de6254860b0daa1d8422453778ec21faa9bac91110f14dce25487130c0e1b429b8c6d50ae611229b7c47b00be02229b6c8070b554dae06e818102b54da63d592d0a6cf0cbc9b2c12b025e00a29b1d11b01654d863d786baa6bf1ed435e535d84ea4bd29adc62d08ad44fe25c913ea6b30dcc8cf5357888a4d5622193538eca183a9a8c4db08914d3e8c28458a6334c6421b534d82221d9c9a5c34b06214d2624880a8a2f712ac8bd534784ea45b29a2c04722814d0e4b08968a683258c23c8015088d4cfe25b80650512032299ec4ef0e7d4cee47b89baa673010c22453378d724cd62468558a66711e422153318032097a0e8c1d111d94cbe2708438a65b1d6432d85e10c1d4cae01e805f08f6022a993d1190a4e4c9c0ad5329a232149c0af932780222392992c52701ba057a991c61d08a54c8647b835ea63f00b404d5303894e010c2798448a53311e48b3528b8d4a49b625a925f8c5a1bf291fc047016548961369250a4330ac40635217896a11628f6c0470169479624e825ea3bf12dc03280c8a34b039c0885165839e262c8acc00d016543d634682930dc926f6316845a936301944b1423b8476090419749ab896e019406149a9894e482a4d3c4bd251526960169302933b01648ac49958126477a4c9c097247d053e267814e932300cc8f2486d883a21b24c7c7492349200e3518802931b00ec90c498b812e47b24c3c76922c910d620e84348873107421c4433883a10ca21bc41d086d056604b815882bf025c0af415d812e0572227c41f089d114e20f845282b7025c0ad40b7812a02da059c0950165114620f845092ff0f3c87a409b8126026a04fc093013d028604980a092eb12f494c4963896a4892481c4b924bd23de48188f69187240c461491b933a246a4adc99d24d924ce4ce896291f7267449948b191f622c2452c8fb1149225e47d889691d3269c474453192b614c24a0c95b128124de4ad89369233256c48c4965930e25924b0c9ab131521ae4d5886a92bb26ac4d4495793562582478c9ab11e1038e4d880e2918f26c446345df92ae177a4a8c957137924564ca891491cb26944724013934a004a4a2c9a512fd247e4d289508e63264c398491d93221cc248dc98d0e6123ae4c787308d2f25d434b45df92ba177a298c9450a61123e48f848e91d3247424748e59236123a190c8eb0641226e47483209133239419040e39132038a435c89b01c5004e4358012a23f025488f520b807a11123c4c8590f11472626b920a86af0d5c8e451998cb646628e1c847238530ae1a18c2aa2ab11cc8aa445f884e117a22bc42708ad2e5619f8b9489b310a426c4443884a110a22ec42708b9116621384588bd710ac2f54441884a1102224c4250891111e2128446888b10942225123896a448a15cc4bd0571459e21292168ceb19d48b35105884a441298ec4db0aed260603284b7227125564c08954a3cb024c0be80dd23ca028298dc02304ae05ba98cc90710f54c5e25a84a4a5d714dc97553158922126c2bb531385520cba4c1c95713054c4630086090e7d4c3e212848908894c363fa86e4a48f12f4923530b85121b8a984c7a104c5017602d805ca60f186434152fd81264bf202ec05d065d4c1634686e4a6074914038834123814c063d785ed0d79239e19088e7133a232c14d518ba31608c297fc03901514bee231803525f6130a97ec02d25f921fe47d887ea5fb024497dc9251106026a97cc4690985024623584c2811f023c00a8090a5ef1d7c3f452f58d4a0a9c12f52f38f7a1562978c04d248944b61908731225a239215cc06305720312977c34706a2043a976c1d3065d4bae29a873ea507091c19748ed8642240c476527f90ca49fc43348ab934e22aa8cfc6a7250525268cf8948a5d31dec43452e78bda1864972c4830d054b8e9718de102f6385a971c17703223dfa970c87b1107269c44152df8852129296ec40520c94b6e55e8acb10422b1a4a6c94d1302242a96cd2d91c86061c6f452d98306066c7d652d78f4a204a62dc7bd0d71316662c8c4b1042316a12ac25509494b5615a832ea5a7016401d8086a58b0f9c96281e6a5a30fb41b952cf88220c9c0f152cd831e05e40c98de6a5970adc88352c98e721a8c31c8702a58f17242ac52c5864e1042961c3fd05950a7e4cb89b1118e0a7a960c6a90e7d4afe352826091ab23ec46a52bd899e1cfa95dc22d2279262e4c58730a57300fc0ce80e7022d4ade00e8170a5170adc352928aa56b109423f9216a5674a7c39f486d806a17cc43652b1824a484a957c557255b49cc49252ab836a02a292ac1d724a925e64bc89a712494aa626d857c913f21ec03bc9a7113d01d603b800100e94a9e1958410a54b13c427586a0a5470fd44095103824a440a950c8b7040d22864ca88a0927b267449e529f88561a9c252529d8d521a9c39f48a99152) (ReplayFast.packedGroup 6 0x55068aa953f9212249c261553d898653b405a553b8d321b4aa9cc79b102549e62909278aa6f14cc25c84a4aa6b000404d55338e1212f437e5531a9da447aa97c5b9097d54b6026952b2645245e4378916aa57537404855298fea338aa93c19129b6483aa92c3f5102d548e34587af0da5483624e920d0b560fd440855218276504aa0ac3412829547e43e9284a92b01342909494aa3b22fc46e547ba8f645f2a8ac2312a2a17eaa8dc04d274600c420e887b122624940388451098204ec2e081f901362654442941312121d4421b551989461b42a8bc5390aed54564ab88bcaa2701844b9536d8b9a4db2a88c03f035602ba9f6c02f27d9543e34e869b2a1b13dc99e54ff8e260104141860729fd542e29f9509833a45f2a83d5052372483aa82c02d2a07064404d5501a9ce1302a7fc0af089215cc36b54fd8a7205baa7dc8070bb248329b6c4b926d94d8e9b18878a7a71b5c368879d27a553e63039302a9ef181c9c154f58d3a1a6c27884eb0e7d53ce4bd86b6a9e34d8c49154ef8b8e0704a7484c0a9db225c49654eb91ca248aa74c923223648faa73c87f125921ae4358898a27b44f422954e589b251a2a71c04d274700b49d154e18fb215d2a6fc54109b1537648a8926a77b1a6438482b1097a0ae49de86d0a9b746e404d54d9a55a157288ac02d0d6e445404e54d7805a535697c94d3a3720272a68c52711d1533e017887d27d95336019809ca27b191489e54cba7b21cfaa64d11b119d531e21385e50bc200a422e845b09664722a62c5cd0af5530e2599184a51f109c94754c18c5e0cbaa5fc4b308b552f600e808ca97714fc0f354b9920e10d2a5bc6990dfd479e0188467247e479c21b54b5893602f48be534d80824d32a59c767062152c62449104a95f1ebc36a54ad8f420dcaa55c4b12739528606694a0a9530f5c8b754a7844a0be2a50c2752941529698994a383b6030aa50c2a50156031424b801f04bd527e2f0873ea8c714f4a31549d8a7a14eca34549b91da268aa4cc05301654a160188435250a01c2a4ac5250a4600c4233845100e2047ca4a54978d621562942c4db2509525621a843708a2114c26f85db225d4d36073934d25714f7623f93dca88b00fc8b384f3035651148b954938912459aa48d25d07e24a6aa47c4bb03ba4972a46c58f0a0a1162947c4b5251d522e14980b6933b12dc02f845b133a1162a27c039289d522625781a50151521e3da85c90ab9521619c8772a907242c48788a310fe51fea3f80fca90315ec2bb87610f3a1cfaa3fc00d00e151f606e942287df1e9c1f78810a8f70fb40b75393806e4e4aa2ed45d015d2d9e5ab8b67089a2db2a3cc4bb03ae4972a3bc95d0f8151d60689473850602aaa38c3710f5951be26784fca8db07342de940ca8d7150c2a09468a8ab01042559454a8d3180c305873ea433033490c5375809a00bc236932326ea4fb2a33d3812802519644b894ea8c71aa42525461838202dc371945f93062252a2ec27501b1516e017804727da21e488d9404a5634ac40445459838248faa2bc1a528a55156066944ca8a709d40575451808212aca27c0d1289b09d4055544b88f6459aa1fc059019e4c4c11d943ea89300ec27993030222045c3b381470621511e25686d0a4cf0774933544581020442a21c1bd22f9510606081d303aa08ec197943f828e4b4aa1ec1310a354a0e34686b6a273016489c423f847e4a0a9cdc0cf273550ee4419214a7370a949cd54398ebe183aa1bc1d30a2d50d6299914ca627030c98980c4a8674774050543185fe03eaa17c4ed27a94b5615992d4a85b076c0ee832ea6270fc498953818b7a4e0289cc0cf227150ae0d080e702dd4fce08b81d327e550a607494278a221362a12c8f70e61508e0e2852b02b54e8e0c493a327d95086308845ea83f0184031832ea5db0754976541d896e109c8a6452f8a5a14bc273941b926e2472a0cd3d50949505e26585db09ce17ec4b28934a82b08548c59210a827132c28584e7126224ea454c8a9040150468c988bb046d503e350913e928705044768942a763109c9d8540da8020804a05c8b7112546960d091a4a8130514197540780d20cbaa02c1c10165500e06e80fca803073405953ff8d3e09dc38986d0a7fb02cc88e809aa7f70dc40b853f9895a1f7c27a857ca7ef1a6489f53f588f6010c2798111022e04949f9c34b02a14fc60238070a7df477404d53ed827a01c29b0c5ed26c14fae352913ea7d3097c131821b07d60af24dec4b5137916ee2dd8554a7c712c49f153e78c0e44129f2c25f003202ba9f1c27d015d4f86317845ca7bf08342f553b38eba4eca4c8c1cf13214f76254860724154f6e150825ea7b3043c3b48110a7af1e849685221897a4882227c61d089d47768ee8436a7ab1a749e9c69b0e7d4efe25693bea7a3043c08893cf8ed20c429e6c767062d4f2e3ec86d2a793114c14486190df94f1e975873f0d3a12929e2c5ed086d4f0e4748952a783109425484a4a77f1b4436a87d90e414ef68cb86fca777150c1b8816ea773089403953b784ee1b429dac64508a5497e34c84b50e0a497a9d9c34d0f094ec634c93168233114c8ed911e8227046400b8112a75f49449709244a75b1a7c13b825e8d8312a4301860b087a4bac2be86c109494eae2a0873ea75325a44ab85faa74f12b436692df8fbe))) (q (ReplayFast.packedGroup 6 0x2b2b5fc279015d5af62e384c4ad7712843815121831a4482b5cc7c90e7d5a4e026846b2d260242b5bc34b061d5ad626296b3924a220c455809b000a508ab58c2b70e395a0e032892b2d06260c24686e0912b225405a56af80be022ab56c36d04b95aae282845ead53014c99156a785620334aa356a5a55a1562b51c66f02a553aea7584bea66309d499856a1809e071c0595363a6c601c244ac89513061b92b4fc01f0c22116ab4ec05f08b55a6e2f08634ad33256444b80b2ad2f0974011816ead2b011c2619693a9ce01ca922c4c329ce4912b48c46b0122539c978568f895e069497f568d83264a32b45c06513795a260cf9254a2a7454c04f56878b8e55fca825685aafe55cab41c4b71256248c4c1891f0b2216340de85050192117c14486190dcd5a062dc84c4aa331254a8c567f807a111ab3ec3d911d959ee10a86278bb6189a89ec031124a248c4938907122221f489e8436acf30d9c13056778d1a1a5447556758d3212b4a9b92d7094959ce4da87fca94311bca9f95e2a793014c88d8911279202d2998c0cd054a4cc40558015003247940625331854a124424b9331294159c62588285015959be1fe82ceacdb149c0bd815aacd7064c2de852125e559a64bc86b6accf00c42388434accb016406592b124b9598e01a8434acc311fc90553438bb617cc348934321e55236290891f223616f4a0081cd008a5232ad4c9112236014cac680b30a0a56a2b2fc4ad09461afc2be565d809a114ab2dc26d01394c760b9931ca5531ebc95456598262145a9bfc55926fe253ab2bc76109f9538620582f68e531f6c36744e98a661734a7044e589d21ca427256558242443a3fcc78d0ff1594e19c8774aba7008c07595d303cd4f8603493e0a80f019ca0356518eba0d34188564f8956110ab26c0332c97579c04d501d88024072a8bc1a52a2d052603f8355029159264d18776ac8f02040a5564580821122b21c0472a0354040385641a9da1312b1fc1c11f4d58f60118019022958ee8d68230ac7319343bb56378996139ab1ad51d060d58ce45b963192521302b17c7df20014076202901cac5b55fc04d562ba406026ab0fd61f20fd4c5e2139316ac53249426356278c9e089c471488d808e48fc44695f0a25b176c896562582ee55b2b11d4e700e9588603284b708b14d6e25a935aac3f11c46c8561d86a21052b0dc1290a315866195832302a1585e22c84b30bad58563bb89571331584e23884c0a3a30d448e88414ac230794183560f85ce105ab06c3cf2935582e0e7923eac13129c2205607835a044ab02c7470ee9580e2b487610fcd58062cf95ff87ea2052746ce831d1a17cc74755fd85e6035c20b85d92bf712bc0d780aea97f1464a5f851682130d1408e895a820304240808028abf3428c231907ea5d31f5497455f788d611c483655f5a0fe428c2338d90a63300c498c95f0abaf042caeb526f87ba49baaf9c44d2141049e0938123005157c6238803100e157be01a809cabdb1f742bc55eb8c0218a49ef55e99246130a8b2d11922364592456c8ad1251579e4418925098557962378ec4abc717cc2378436abc31c1ca9d53ef806a4fbaaefc63108bd57761348fd8abb704ac01455d984a200a2aebc769062957563408ffeaba70fc41f69256aba31f0c4ae89b2ab9f160c88755cd88de11a423a8d72aadf130c01b956eab9708b46a954858e925212ae4c5ff25d5571e29a853728d147a601a91e9086957160238072ab87128c24a80af2b83006413155bf841a4baaadec06708b556ee23a95b9808e54f2adbc46b1b1d55062389540ab6b446c88f498ba22e262aad9c65d232d56c6237846920d9017602e808cab5f1a344725239900e48e2ad6c1bd0a0a164aad5c26d0d7156a60de85acab4f45640ad55a5830a149c0ad55a3832e55cc8a98556ab4355f4231959f924a241c9c9559d8a4e1562acdc52111d1566644288831212249421a84c109b616dc2bc48c78536231c45d457f80a6114a2bcc579092a15faa30c29328c1565e0bb826d013d55e6441911b2af2026a097c12f024a0222acac0352a05564e044808b043644caac8d1510ab951d601c9474ab1f1fd42c8522ba4560282ac6c05308a1562e01e847b133903fe99280ff0706156aac4c7bd0ab54dae293936aab0f12ec92e55859162253aac1c435129a155aac0c4b122e955fe8dc84c4934b00b402391ed0166491403883dd023a0b0410989a4aafb118c907557b828e0c240875579800202caabbc497092a0d9cabac16f0046098aab9c033032e026aab8c04d08a155be9038434aadb00d404d489d827a05d406e80fd113a446ca2c556b8112022c092823aa69300e49a4929aaad3039cab3c36702dd51d62589474aacb12f494d5563842a191411a5561902a203c19187330f091b5e3a287708d9f1b3c24b86d6aabf01b432991ae8f3b1e743cf84a4aabb0d640a8555b8176079aaacc3df0ff5555e32090f2aaab11f402f89bcaaa7118c2605551884a129c252517f8cea45fc223554f8e921ddaaa6c3e306e5552e3a685530f8555261d88414aa8f019425b80c4aa8b1d3419e838d23ad550e41c83f30dea461a667c7630f420dcc19183108a071ccc39b85990a0533263778814998b0efc9044c3f82c24b4261dccc5187e30ec3208c38998b332432786491989332666786451991) (q (ReplayFast.packedGroup 6 0x118425b97e71bf55fbe23797ed88c64282bf5c3e708215fa68ef825d02cb0fb40b281e2afcf0164065803924ba04bc94d5669acd25ecabc5c4af2f155f964a28976afc7063c10155338d3254caa15c53928555f862e497df8802080abeec2ad018e0f9c17d57db831205dc0c88ee6afb3168c22f57d783765e840db54a380c2528a95bc1d7256e441abeac427090a2742be9c49509461b4ab2fc4ad0d9e597c36a57d1899e13e2be7c5270a4234e2bdbc2812bb71f9436754d3806a4edea6984c2a5a71a7c9db42a9895a1f94bdb97ca80fb01f40679547055a12dc969943e80fb033caa382ad135612dc02c8241055201f422d84590262442a154c241048a033caa382ad055226ac25b8427281a01644ce979b08be1844aed57cd8902022abe5c2812dc14f1e25693c6af9306449c057c7895a1b342518574af1f1244bc752818e2a12ec158869925015e26bc49730af8b14ac47254a58976016406794a482bb14ac0e2815caf871a7c1528260a26b0164067803b22695f062ae842f09815efe34f82a52cf143862e085cb21c15ef623184c2af7706f43f98590af7314e4ab45443833e510a9d5c54327555ede251857aaf6b14dcadf937d84c64df412f57b38b821312bd8c435240f481c26357af8d3e1b52bd6c4952f57128c36a57a9924a5a02bd3c5c12afd5e96a17857caf4712ec06457a181ce05c2bcfc491093a1b52a1dd43b098d5e7639987390c255e6e098832eaa6718b4a99579992e60bda0acc17d02b1576e02c823b00fa576a969c14525a55e5e01a84632efd5e5621b92072a5d5e4e092814ca6f7128c9bd53f5a7ea459a994c09726514c9e04b9326ae3b1d2cb8e55d3aba6078298cc471263126462958990aa5b11d4a96534da69a5912916c09324595ca619c9728ac731d14b1c55b788d256da44ec02f113955ee01d957aabbb09b4aee54ff896253faaa4c3472a9154ce1589532aab70fc4aad45df8846177a997c037265d5d7613d975caeb712c4bad579187ce5872b87c3392e1d5c161ea9704adff0f6cb7f567b8c8a59eaaefc4b52bbd57ae35395eaa693032c9a44ccf874e333aaa7c3392a9d5576094955ca43312f490c532583024c92908c645242154462579510addb0ec4b76564f8082593ab22c4ab2c894f7e35393deabaf0d2caeb4cc58ec633128f0c12923c10d5e3ac8356af1f1274369578d8b6e15eab70c4ad2dc15e2e29c9316af13481c21b57878966109ca1a578584ce17b436a578387ca0af2bc0c46f2eff54fc21b577d895a1f9434f86d2aef711bc26157798a42163abbbc68d0dc51b7629085b90dba5a048ecd1d90b215dd613392f4aee754fc21a5771854e59e28e2d1c50df143f62f0865f21f95dbe1449678aedb1714262531dacc64c74ab6576b883a26522d9c0410b655da609e80faa4b3068492c576788f6482abb2c84d23fd57c602695f0ab3f567c907576388d65972bb0c539034e15f2bafc27306c60a8c12e575d8d3e0d8c130575b850a02aaad1c5212b45476e02991db22855d661ac8784aeaf09b4baad6bd23725b52ba9c03d08fe44d2ba8c61d16ed22b6b9888ad28f95d3e013825eae9b12cc252574b8e0216422b0c5610949511e34f9446ae93011ca0057478a421562436c26d10d95d16252927d885249f29a5c4af035600fc0738539257204442be8763269551f60ba947cae8706740739284a95f156434594aea43f033492348a58b8e11c401884e1027a063490f887f114a51faa01c17528055d06b348090ae7f1d6c3c054a78512529a8abc6a50e1a455ab9ec41f2e595cee37e86fb07ea1a8cb9cc59f10254c3e021930eac63155c8a89630ae6f1a7c12f5735807a11ec22154e9a9d2483aa8bc4af2a2d4da60b39368ae67099c12f57318b821302b4cc1cd0b7a1484b4c572f807e02bab96c52111c95cae234932288db11b4991540d80b2033c923533b839a5032380c3db0f2e0d7c99d87fa8df71c0424e86faae535c3c0f29484ae4f039c0b457258c2612a4307572382520532b90c7930f854b8e96692e2ae3f1614b2a43138ed2042c189571d871e1acc3e0571b8e8a193cb8cc3430ee55c5e1a29604adef0f6cb7b571591de235ab89c06d046d5c463a78304920324043e0516b8cf645aab87c749060544ee427835322755c362b785d8aca71d24b29570b8eae1e02b84c79306c15c1e1f98814ae0b207cb81c78d0ff95c062be84398bda136c21c543ba8762492b7fc7970ff95bf60e68fa2adf70d2445356f98bda4fbab7bc7970b0e1ff2b78c75d2de15bd6027805112b55bce1f38414ade30d343c356ef877a15f2b76c769021a46a2b75c17703223e82b74c17703123b92b73c7150fb61b4ab72c97310c15b8e0e081c51d855b863f286d2adbf109c214961aadbb275c014412f87e20224045812f2562051c10d832eadb706940f051dba3b64c8ab4cd6990b1d5b661da8416adaf56a449156d58322027aab2c2b72ac954c6a9892f8ada70b2419d82caa0a7414c1348e28ada309e4afd56cf834a02bab66c19b013d5b2e044867d010d4916023822d08ea4912ab3c5392acd1f8e3f1873ea48714e40d39242ac2b0cbc96a836304b90386070811d02b555a60cf95688bf358542fc56c993321ddab63c57b0aee12943f187d109da49f2b62c19d22e957a688d95e8ad87532416456c184f2) (ReplayFast.packedGroup 6 0x57c2460d6912ec657c41a0821501ea08c42738937118159de3499676b0ef1aa412f5875868e0cbac39c6650e3961c6af394ccb0df172c26358698612044aac2d8692b0a4daac36d393129a61a2c35c505037a5de28cdc031012224944918927120e244443e9667233610dac34c52709c206042ab58678a3216d2c32c15316e5618e13587bd0d79618630e8654b0bf1714263585d8f7a061c2ac585b809a466e01880732ae2114caf8811f2335461e41e9186b0b325e435e585787ca104ac2ac1bd24b1614e2db9516afe31d9427c512f8d1a23a226fc4df09ba44baa41c031027a4e4c270818d290525be42e8416923b0fa440a412382465fc44b78dfa8a6314c448e518ba42208540a0918a92df25bc7e2584f85121beaac8d39309c20634ac8890ab09b07142958590b0974f7c39f58478c66117abddc48b08b5455607381e292df352c4b790012f7645549078ffaa2ab107449292732402241cb3391551ff6171c4529837308e600cc278fd2b08f171c9399201306e136c25b80651ffe400c77d8fd30c5a00fc0d486a5056e117c8ef87030b4e45a2bddcd4b12de5eec048920f1fdd5eee6a5896f20022494483966709b6249c43e920124e6611c7f695f11ff63bec09b85c7306e5eec7e957f99fa249dc7af519ba21e466c90857bb807e09e40d480af02260444925830900460394b0a5521897a0adc4ba97bb019125be4b784c2a2d3472408b8111069645a24b7d001124a480445589071256234c49688b912de5fe46a5966709b6548477d8ffd2a224ae42e082791ec260847e95521896e12bcc2695210f5e1a3435c82672a223beabfccd4b2cce136c09e984b2ff23ff47e9947d309f49dc7b057f981e212dc25785332a421b640a58fd3095e06bc93b857d1ec21f740ba97f8aa4314cc2139269200525be6a58925120e599c26d892d11724004c27952112de3be47f895112572170413c98519ebe60847e8496f8062249448384372cce1d4426d892710fa248c4888547083a25bcab895f10d1a04eca0997c51df64ae47b055218b0200c44928907086e599c3a8892710fa248c48885471fda55c4a9095f0b09f249c43e813d2be23fb2c26c533303a3beab37c26b2cdd612e1fe982503164cfc0ff496f809a25ba5ddc1f7177561260bc8206969f025c5a754c58a665312c22c40530831fd4418541b8996506cb1b583f8d1a1ae2c1bc26b0f7a4cde0c99336b03b12bc0d5857cafcf05ec0af53a98bb64ea431256cbae365ac64b6899eacbb122c5ae55d992c225a490852d592ce265c3bb496f80620244b4989251246249c89e8227120e244443e8435086e5974ab893ed0ea243ccb1b893712dd2dc62db84be96d71fcc3814123afe25ac46fd812320012d3e29395ae968f201c2e688668cd70e34b94412382463f12123c0eb0051048e01c80cb00b210b4c1b92d5048e130c335812502464974060849109325764055466b925a22e409b863f019619ac1919491029a12448b992ff3036174433f8173020a081c5a78b568cd724b445c892b11a604dc01c80cb00b22d1c24892ff015619ac0608289304a09e47e94b47826e032c92e929b2fce0a2404281bd0c7e00e40358925125624b448388d31172609433598413092029cc22981b0ba219fc1338b6b168e198c33c96d30bee2db45b89563291f46ac3b94b4f969e19e41fe84052e522dc2335c173037a078c10081a53035091e96a842d306e00e40658059010e0224b6582470cee2dcc2fb866b065619fc25780ab04f210445aa83fd1fa519fe2e8981c8cd7016406580390112021c33f96cb16fa2cc41a2866b16ee18fc28d983f16d20f34a48811f097a3fb43bb9003132e188c8c952d5885a60dc02c80cb0072523c25d94a3307e4a6c1449479083a130c492892b120e234cc1282b73092611c96a8efd1db6600c7825849895e4bfc0d78fd2b08f4e4c7fd58458c7e17b432e86730cde10cc5a48b7716fa08541a187470ee6610e8d58234b08310142e58204b07f08fc043583781961204c1b583d8b8e40f2c1dc0052cd960e601b94a0b06f5f9c5ae84bd0e390c3e1a483bb061d4b560a392d4b06b483c860524f8986493c16458338352029ac18c03b028a0394088582f80b24b2ac16c1470612581ac15c19f02dd309e16382c3184d60a68c988bb0469609e092832eb04b09ac9614135828a039409a5823818a126424e84bb00520994060816582560592c10c1c53025607e0c5928cad6337ec25b929b0072032c4ce847d2002032c21681531ffe17ccb588b72b03b2dbcc0dc5c1244d530623e898d2982116ac0cc68d2616477ac0bc2cb267f06f499f5815806e5e22c09c179251960460ee82bb8576477ac07c3f307ca218a62dc26b18b560368e48028addf149cc0653e5840e25242ae534b895e06bc13c93e4a5734ae40ce84af0a725444b77934ab01b05ec2ab580b803a12bc0d287f1017202a2c04c4af2d9d601e20285c30405601600c9256b007025c29396bd300356bc49157ffad7a4c9c49157fd8a7215f2bf8c4632fe23fb2bfdc18b040d5fe638f8b88ab870714295858e891f025c295848f28f949de13c8367034655dcae19277015d22664788898afeb0634bfa57f781ce067408857f589c24e02bf9c1a50a7205b2933c32f25aa499abe2c0972f895e8629f97a0afe35fc42388d4aafe3)))) (q (q (ReplayFast.packedGroup 6 0x5f062e397c09cef3d9c763871304ce00d434f97cb1cee4fbc04d85ed110e220c3679151124a1ebc3ed98d49cef05dc0c88e7731c355a407393bb2a3215048e658df8f8e1cfac6ec905121e446c43f94a696e31c4c25692d30bfe18145b849a58136220c4d258db895a4b4a5b8c69f095a4bac36987cd0e7e13b45b88576af1b1f9425698d93196128c26d978d2f6163663f284ad0da9529eae294a723d9635e389869f2f955e96aed97cb0fca12b430284a32f494e2e389938ab1ab3a2476585c52f81634e88d91ecb1a33d9c80058cf934a3532c66c0233199563e29581cf2b1d633600c8110abb71c4caed58cb8fca597ac46c1cd293158764b9961cb09f1864c274b4792e62d1ac45c7c910c93d9e7b394d2855f12e47fe42ab85560aba7b3cf6731194c560d693149ecf00d47b393b69fe712ec0eb80c29ecf01c4c458059019e099c89c8981054a127425d80c12cf2097c130801906c6078c0928087048a50540498ff31ece631e0bb92fab11f15ac27d42af855e0cbac45d88f318e622cc64d8b5317d622e13398bf02e606240bb988b1db5631e72d98c5abce4852c45c53924860d9c0de816f00460974144988ab187483cc48d1b92b29623e01a98912c96099c0b981770322623c7b1892f06ce0a24b9381bd31156246c4898beb183555474258bf806a592ac48c177312162f60c4818f1a39559e0d39566b17706440c48d209b33063c0c88d689a7736640bb81891a765ee469258b9a1ee0be2c5bc273125d48ae79990572456429aa09c11f282562d60c881891df9399e7548e791d9e5ee47335891af723d82c47c177032239bcbdc8e88b107201c93852e1813a220c492888122364b8491f982983e61302938c2a724e14f16c14892480e301c4c40496992124f12108c717042124beab484a32cf1230615291de80e301c46a546afa3e21ff2297c77f285901c601a8071276d038e42693b280e314bc152826f0a5e02c431f82bf01c601c43578ff71fa2099c35297711ebe13360bb95e7263d01c601a841d311e130ca8389251246249c4418907122221f498f8437086a17dc26688c100e1038e137852f016218fc15f844b00e2038c8ab8fda81c7455c0714211881a0bda071c2bf0c7e14bc058844b23be01c413380e311062494c3797312032404438b840d03b6077487b82f681c74c7ca82921502ee402c78297b91ed501c601a8093083a623c2619507124a24ac49189271106241c4c1887d263e485421b843502ee17dc2668071009625a449884e680e301cc038813b09ce24bc49880e312d2084400949698d1a25a446486272eee1b841ef8298b053241c9e2452f9a9600d49db98830a5d56e626193a3924a248c4938883223621f498f923f03d64fc2297d5b90132034ca6993a304ce62442978717081a0bea9d1c41d3122455c748988f0986147c4928883263e48540bb8e5b2ad239ba297c035083a3a4cc488e850b960134bcb98292f624e8c2fb85f1311e14bc72d55b99a960a24adc58b3aad234b2adcd5b91d0d58ee1a1963ab1635ddc4c198af9256130ac56cd8b08ce4272c55c463214962a6231909eb14f11c46c9524d88c64932c52c4711b19628eafb8d4aa24b16fc25f50a1a24a36526c1d0a1314611946c158a39b1e4286239846721414576316935b2b7a1be48e2915cb1431ed4c1f53df8c624f7ac4fc2a704e60bdac4ec27325e9626e4bd983ea9e7222434694f288bb017c22e58998c564f7ac4bc68d0d694d8e0239362b12b14842aa58938be63ffac48c26f1d0114be28f80f12ad214bc7375829857e3a443579828b11f024cc00d8010985269643d888f134962361378fd2b117130ca7680b6b11306540cd8f4cb10f12342aa58858a4235aa915c68d0f6e065491558838c7e130c4918927223621f44d252e1a4a24b849f85881806a61e6a508ffe937b1c5c25a862d137a56f4c3c90f6937b1c5c4de587fa75605c2c3ec4631d6d5abe23e96aeb0f756e414482f7044a5a52a5cc4db297126f625a862d137a1a1cade80690efe0cbcc3cc2af10121beac14ce8522af12d43169156a63b220c483931ca547109c98b86ff2a6e14dc95157fd80ca1162963c7b5258d5d1e29c81a70af55a2e0d097fca58309948cf92c081bf037c7e25663aaaa3f32ac4c17729b54c56248849b09764c54ac4857ca4cf16f4ba3412388de3ffa06fd829024600d4800965b11062494b3197b3098a3ff401a965b111225ec231968b1fda118425b806508b2144c22d862f11062494bd98471110209b431f8099012610742e390032b5e4a0c2fb85f1085e352c06f9267131a3beab45c46308c25a2c7f652b78a7e4adac14c123200200d4b9ec26d276d598e0919001006a596c44289092bc63ffaaf6c883013605dcbdc8f68ab57068492a55898fba175a978c1ad2bd9466e21695f88a5f149c2974935926a050445f8230a2ab1384290958891a303948aa4791a5da477a298c405040d14a61a2877685231a5429488e4851b05dca11413f8ebe185209cc8d12cb5037e346965b111225ecad58791110a2284469826d0312037c07e81fd027e04e416582cf05220a34c1440df81be037429846af806a024c20e92fd009a5e5c26194a1233617dc97886af124a248c493973d2cc623a4488887d099a2302a0ac03529414bc6482890f122221fcbb192f1282a) (q (ReplayFast.packedGroup 6 0x1f8c0679890ac97172c262556bb1c23ffcb2592f89c4f37ec71380cf2b1663847ff98e71fd93f967f298711bf6099c067803d00b244e4152849d018209841f6956b08c2130cb25c9251106485477d42f5810e592c17a58719fca63847ff8dfb019e562c02c9871018a12ecc738ef931c63fc2c73c469276e0004c72c4c329ba4c8ac38c28930e2631e2348fecb0e3631cc388ef8b18f1874c58586188c217b490554d588d261827f2c7e331c23f943f180cf1bee3bdc0c494d5312326047ee54d588d25932713c0cf13021f8cc709891318e389c6fb94d51fb9389e7138f2b211a638ebd39214b1c34cc4c7080cf00b25d4c3f18e20b1c31f8c06780592ea63c9406780592ea662443f1921511062494c6ad7b320f5633e2eb8ce2b19309bc7e758c79bee00cc77b58c592f24a0ac19c27f30651f8e99887e31bf562fe231846f216942ce231846f216562ae25d94a2b12312ec89c5835930238babf6c2a527595f0645589530b215e96b7087d908295e462378e3aaebb16443fa8e409c3305e470c51c782f238527bfc17d1efd34ee0c88d3a9dcf1cdc8e34edf9dbe060c0cd8ee6ae8f05dc0c48eecab3300d44418907013610dc21a81732b315ab634e8810ad2f04c422f5135b12255f24b4c88512d21b323f1c7e3226a3d9c2168059019e44e4152898109221274060969704ce479413080230032082c10683ed2e8e090412280852eba5be4bc896ad01263fd4c638f68af2309840b0967927a15ab6b5686d4aebb033c02c9135054a44e424e80c12d2e099c8f2801904165d1c12089810126631477c92ed318e3b6a0acc0dd02b15d1e133826107da0bd40438351304d5ab63d096acadf3184c3b387652c795ab66678373075a043ab4bd13529a5479689c82a523c91f8e15287e3226a6342b2fc7e52e8d44de2cd8516a26b11bc89a47e380b2033c06082772f865cdc1f687e2a26b033c89a89812fd91f8e00c956a8fa31f443f15135854a033c230913500b244dc062849d245543862e390e0a73706240bb8ee2a45709cc12f5135819e260489a519baafe027289ad39b019e1184122808f226a0164a06919b054a0304b2f87172f220bd4133803508c648acc55565f80b2033c06082fd2c9704941a8814c9a6f06440bb8d36a977136cc654f8582ee063c7c253ff808e4fb28acd4bb02dd41a627090c09e4306240c78f2085470a8cb564f0183824564b364209831e064483440138412004a154d3ff0552631478055998bda136cb2f53ff85526324c6893ff0e26636c2f6818927dd4ffec6882a9095a4ffc2f693ef31ae063c77a54cb8ea21374b3b54a786ce5a5a984d30926f94f4e14098ca97930e345e453c584ee1b4a983c2810d9e1f849e952798bda636a154c2a929a549263dc92788e530a0439450ef894615f2172c2e505b6097a7dac5ed260d35be0c798e31add3b5e10582649d9f063c04d42a99ffe63441548713006a063c9f7809b0bda220c492920f31b63fea755c7b90ab93a9e31e86809a7705dc7d84b718bda4b4a4cad6f925a50aa64ca8d3b0552417c5b898c31d4e06b485f4ea784ce3a9cc6190be9d4f00d4bc68e678bda5dfa5b8cf67006a630c87181ad2f723ef40bb809b1106566449287dd0982172c87742a984ce3d9c01a82a9318641843898b7102e64fbc04d85ed11061b3c49284c10b9641943ec905a96e3630c82d84ad0e26099c01a8b708553091413380351cce1c4c1548173033e06b49f7809b0bda220444186cf223624943ed83b905ee0a2490784c1016e172c0e08fb485531c4c133803505523a9c9f7809b0bda220c36789250fb6483c92484c09d4f00d40bb81911d4d3aa61d381169d4f099c15482450e263a9c48289092236249c26085cb03de02dc1448211125e3ed2753c267086e17b4a8c95691ec5399e7b380351cce05cc0d68ea69cef11f422c4e6784ce3d9c01a8e671cee3a9e04d8883124a60d273bc03b02ee06447d880e72ad224bc1b393bb2af6128c2a082a30542098c197820d028a532a733cf67006a399c04d88832b3224943ee84c10b96435a733d7b91ece05dc7d34d6d85465d72154c7132bb60aa42f685b7134934ee13380f11ece34ec76b8e671d5134ee73b8ea6934b481c21b4995806a265469d8d6d1d52592c4d24d3b932a3aacc5f81912c9634ea755c99504ce03c47b38ed71ccf00d434f8e6727de026c2f6888331b224949078ece9ccf05dc0c88e66932b265404c80d304ce00d47538eab0e264f149f7809b0bda220444288830d9e446c43e8925294e483c2608d690b961f6483253c58e26099c01a81732c964f146cc564b806a4e8cb2596129d573d9cc6a8d6e9d4f099c7b380351d561c4cbd293ef013617b444388830d9e4b4c8a889250f5e12b4be08ea6af4b3d9c7558713006a05cc0c88ea7278b12b45b8cb71278a4b4a4cac09901a639dc1338035132a1c4cc6797a527de026c2f688832bb61b3c49287db241e13042e58d9eaf4b1c4c133817302ee0644bd298e11a6d5e9638997a4b1bb5f2c2ff86052fa65e3c2be84a109da4f1ac67c2670e2600d49d1950731ba130421b964b0bda026caed8883319d26567b38035083a6354c71809b132a220c26d8925241e13046cd85b70b964bc46d658e382ee064469e97b91b35635601a95b8ac9707bc0fc93629cef39dc01a81732c95) (ReplayFast.packedGroup 6 0x35bc441892529451cbe4ca82fb29c601f4703872f0896130c492892311062444a498d4d0322026c00093231aa11cbe225807d19fe18743978cfb0b8e12fc492892b124622ac4c189112646113c005800d0a0a3b3c68084a9019e5fb4987835d00463f5c67985272fcd3f5e1b88fd709de51a27ebc37129be51a2767c41f0d1a44bc5a786e12b36147cab54e0780fa188ca538e07273e354a703c093083e130c4928883225e147c6b7826f1a9a3514c0198b29adf5b546a6462380fa4c0c2f6860719f2130c4928883240235bc6a9826700fa09bc3118d449adf027c9418d6e9af706b42be4ccf8f721004418499585f601f46a382fb132a01f476791351a99265617d807d132a351cc6e8cf90126333c7b3803504ce354cbcb92fb0bda05cc0c7978d1a89333ea6998e71af5265617d807d199e01f417d8e07095a1c4ca53899531ae5f046b14995831e26546a34ecf85f6529a72cc6052b91381e7038e1b80fa354a703c07d199e01f467a8f671a8d333e2318d7485f74cc417d49338d1a5d0217dd4e308d60bec6fd95072a5a24cc39790be92670bec9cf8dfb08d6541c7fd8dfb005a538c17d846b12664edc1338623854a188a499c02d08d640044998fd291f7182c9bd837129c9119e15298b685f7119c17d952d20f90beea71846711f611ac6fb950705f60a04a0682a51c0d0bee23594e308ce23ec6fb950705f641340c792fc85f71c4c355846729c612b4bf682770d3e0bec013820d0da658bc97e8173031e05dc7bc92eb296a453247dc46b1c42541c47d8ccf054a09cc703c92f25fa05dc7c54ccfa5fa05dcbdc8f5c926709bc9db48fba0fe00b423598c9276d1cbe225807d2925188e02181ad22ce13cc98184a70cde1804304867725d60bdc2be83b30fa203a408b44d9895210940d687e522ce13cc98186c1093615f2233d3310062119ca7180f1057e13641ba952d0c461aac667913531d2546c1388907118a599c21b893311f61d442fd872f09cd333e311952d08ce013470d8ccf241e2494493890710fa599caf884db026e033cbf68023003258f41d29284999f0a040188e45019e5fb4bdf871300460064a9f8cce8c4700c4233807d0c4644d4038951b2bda4022311c467083e188c6fe920f12460a94139892f1c7a2d3c6ee462381e20afc31144d98062119ca71952d1c0e396489a951b1106026c0c78fd709b23f5272cd4e31c0e386c72c8909124e55f471b4e59a9c6381c70d952d0062119c02684370bda38dc907892710fa0a9406797ed04ee008c00f8019250a06dc0b080c9271638ea70dd52d006213647004e078062119c03e8e07226a01c4a8d8fd911063b3a703d52d0062119c216804d089601f415f98eb1bfa171c90789251246249c9398907122221f421b976300e617b47008619044a4b947038e1b1cb2064ca4a87b90ab1381e233920f12462444493887d124a241c9398df51c0e064ca4a92c6b1d703c4311c5472a5a00c423384c32d2624944918927120e244443e9667086e5d8c3119570b06700fcc1958e98062119c04e88832a35638e941897b315d6386026809129ce4fb2c6ec46308d235eac4bcd77169e34c2c48c4db2c9d538e99894e2a5cb1c5c972493583ae0322311d5f10ea2188c49a9636b0e324944938883120e21f498f966701ea57c2c1ac9292d7960b62e39684af871ebc2ae565f895a597abe0d8db0bda5e5aa71c07d1a9637ec23594e31df55e963ec86ce88db0134236575d81920b640615753838a51f429597c0abb74bac25385cd0aea219427588050e7d562634f93c0aad733f43f98cf30976075c2da54a780fa33e2a52c4bb2869528eb5e8d8aa8e7181c220544188d6538aa1fc4b128e5333e21b8ccf0bda0eb43674ccf886e10d42f684db0d9e333c08b44d98e2612b423397ed04ee1a7c9698023041a1b4c2f686050f9a10dcadf873f120a13b426c89110a0a55c2a06c7e5035a0a04256871331ba576a98ac1d72f410bee38984ad054a033c13b869f05f60f8c17c86d304865e92989c2812f7d49ae03e8d4aa3cb149c0bd92c697032e04b008b42a2731ed4c4b4fe5881a21a27c0c2732cf1389e1a1823096f71ef42ae4b79854a2d9629c81a7294d254e1fd926a916306748bd48afa52208023f1c8b128f901f603e940d200501f6998807c89cb45ec01d8089020e593a120c2a5125d033e13b97c280fb0904067807d1fd9033e12087e309ca38e412087e31c4e033c02c88af2ea61394863846909862494491888312224c8c000809b02ee06440c78fad1f0213ccc1691e48fc7033c25d94a3294a0c8ca1f44e5915e09042c08059019e0a94ba9940d0076608c308802322723ffc30e84e50ba2254a272c61d0b02033c07887e30a8e13cc8b393031fca11842f6944912a6130c5b28b770bae15bc49584e510ae20645bd886f12622de43a694d513320d0c3ba51e580b2033c27981ad1fca60c49894fe589e64c52713c8af00b21094120803b01ce00a402c80cf054a082ca2049538b822db2457c7e31fbd0bd6ac497b284834cc4ab580cf306a55ac7138fe531c20a9471d82671c7a016406780c1037a031425d849108d218743f18e211b9e38e401e91e50b820bd4105822504824bb46f2947d0a5622bc455886f12a61954bae85ed0e2a4b4a458d5c311622562ab5c0cf2ad661c4ac58fecb0e3))) (q (ReplayFast.packedGroup 6 0x174426289251256220c4c1931f013a099c4fe845f0c321844bbb802905120394bf449fd82e6010c03e916909de461428b81310bce27f40f58c1a9a4b1b64021916709e603f42308cf309862654492826f11064c7c68ec1771ef90ab603e82ad09d92b0ebfe969f301913b66a88ecf1a8d0ab6b438fab1fc23eac03284b700fa0ab4276848b31aa5ff422d892b0a2e18644c1813130310ab67d582ad15864a142624ac38b6e172c2e09093211a4bc423a904f04de2652156cfab005a3f8cbd989251106027467f98c882b301c40ac847922ce34741568d191a4922160bd868d19f6600c44281bd03e226ac8ef85e705ba2b0a692c065246a12dc22d86190d1a131449589832eee0a248ef81bd1bca38dc67dc17b2ffd0ab603881591a3a11e48b3807d055a349467d8cfc9a4b019425b847908b61864bfe9167008601f4262892b13065ddc14491df0262174428b84ef088e45a432c865f02e63304623806d1109347603284b708f2116c317862b2ffa459c03e8d251a32144c2888d1d294634dc49289231106026c0048d4d169e34b268ed6871a3a34d649288831a6a4c7a68ed687098a592c2db90c52dd61c5c4b98d1d263e2e2482d88890f5e09bcc4d4d2588f2459c03e8d67234a353c6a685c10a4234926b3c065096e11e422d86192ffa459c021807d30361314492892b1106260c98f977702e60a248b491df09de596269ac1771ec5056603881591bf5002e005800f2b5d056603e8d671aee0564a5189251246220c6ca9689244e34d400498969b2b36648e741599aee01f4ad58159124a220c6a38d35aada05dc69a415980ca12dc03e964b0986365423081589aef5a1c7d590791fb25a247d58d77250b2494441931f02ee3d727eccfab2d0e41e4ad58d77124a220c98f8fd7831e05dc7bc4d7780ca12dc261964b08c2420c0acd7fd08b61c5c28985110c5618bc0ac4d67812601f47eb91a5124a248c4418d671fb235dc913c07d054a489a7ecc07d1fb200d46a34fd9a34a24944418923012601f404d81771fb21074ad7851f316535de00480352b5e35e42908d76a44f027404d8267125e34da6b3cfd7234a2494441807d239e063c6b351cfaada027c1378d62a34b01f46e64fd7ad0e3eac7eb98d5124a220c98f81771fc23f6667f8f5c9faf3eac01698d5124a220cc64809c9f5711c47b34d2389e64c0c25381ad0a6650a4aa8857d0bc61f42690c8b3040103f60218065096e109c2799303035a45a422f861101f9004688c97c50022508a1b5c0e706d660aa5bdc19316f534762069231171134660eb88c0971321a4432877f10160cba2f3cb89135505664b985cd25d21cfc402988a81fb45841108029065223448ef407180e20bec7f6407180e201f407e8d1919f201f40ac85e71a351f760048b4e8bcf60b46c54159896e01f425385332aa2347c2998065096e1a3403e921511122204441898322322494262964b098616dc6ca84612ffa116c28886190bce5204bbb86e105121fcc8ef9547037a075c69a81b102b21f74206835d10c6219438b82eb2de20f1268cc0fd00fa33e4346807d012637344928923110648546918d191a4262ecb9680090135346603e8dcd124a220c90a8d2311563474c5e81771a313cae2eb95289a3b01f404d809f000a09bca118d1d1a3333fc68c4dcdaf66363267dccfb0a421314692c065096e116c30c97fd0a0a24ac4918983123e2e7ebbb933f0b1d2e2617091de81fb3bec03880fd1bf527f64d591df05c20b745c681ed173d22862e08e38910b1314495892d1172260c100933f2eed0ab62e385c11c8503f6017813d00ca12dc34686d9012648540c4982d1112220444288871106260c45088b7124a130c262964b2f66118423a85b72ffa116c30c97770dc20a241ef91df2a8e06f409881ff07ee0ab428881d70b4627f485f8fa5094e554406e85e7290203f40d884db0fa215d24fec07d0296075c1fb82bf0c5e27f438b866105e23eaca1680dd28620d6a4fec1d713fa2e24ad781b10f2a0dd43fe89bb233a101c198942c855b431c2db922700ca12dc22d97fd094e433428b871709d60ab432d844099e3179c31b452f8ece1cfa156d39110ce0ab41fa91de80e301f429780711aea01f46e68cf11a4a3b3e2378f669b9b01f401b94a11b1d01c629780711d9e3734795802d2d0e11d42618f27276e249413788831e2e4c7c67f91ce9d9f01c42978e21242a220c49284c31a0311d483e40718a5e01f4238803100e233dea508e3a8a5f0bec03e8d011aea01f468f807d0a5e33dc6b7d24d1ecd14bea538065096e1a347b3921508c2222444197fd08b6260c49286190c5e5ecc262964b2eee1b842db82890fe6477c098807d314a36544b9852e9a030bec6808d6f1e46387c90a8e0791062494afb84c29adf01f423880711bf134066808f251c4204f403284b70d1a48540c48889110e220c4c188b7124a130cbd984c52c9611842db845b0c3218bcbbb86e105121fcc8ef81bd03fe0fdc841907b0a5f1c5c29788669a0311c403e80711bf533fe1528b6584e62d92679c0e724b206849f991a4926717b44994995805a4eda17dd33105f51cbe5a7892285f70beca71807d132a1cbc23095b722ce107c03e94a719e633fc3038d9099ff010c22284a91b2133ce03e8cf304ce09bc6a28d4d30060a944978d2c99e7) (q (ReplayFast.packedGroup 6 0x584ac7fc053100e12e408cc6ff0df20a2430c8118a5170a2494557a1812a446c472800f280122a6a3e85c102ea04f445454c180be530291cc4b9247107660ec836d2f4163f615b81d7299163ee13b869f095a4f2ac7cc03508c64eda9a7d7672cfe12449a74f01924a3c0449158f780724f8a038c5ff00e163d613e86d4b1e7010484958b9819a037aa73c4c329ce4fc24dec47913795f76923806105621c34bee98b8a77b491c03293bcb1e3171cb2152e1805a4b82063c4bd018d544e92382b92a2563be4b18015212554062359500b1db1cf430758eb8df2471496b55bd82e61572910c73d0e6a13f28afd15f2e7e4ce2063d2210d4a0adc00f8021094a031c9b4925681d7019c075845902621fc28c1d5bd230563a62cd9182aee309ccbb858e7a9420004a9e58e182a6331ac6ed3b3021d635e30e9776b1ab0e7c13158c98dea0fcc40858bd84da4022c4bd89720fd62ee1f882bcb16f0fc4bcd58b390362084658589ba04240c42708f0cb1170b5c1a79856923324644d04e01b1163802c4bc26d1f81622e2f98e02ad875b0c05a546d831a51b2c42c4f32571445e0e7936b222e5262c41c5ed31b160aebe4819128ce253c000888b2a05606613c85b286d7150c1b5580daece11ec02f94c729c946860c491a124295ffe065968ea89300f407381a109e65124754cea92ec15ff60d28283008202babf4c5b90a42155c8a889292d015f9e2f69644a2ab06648aa57c18802081abdfd6450b661b2c2be57a7afa615eaaecc03d2416110c3b295d8af4712e438186fd100e1c8abc6c0df01a95d362f686ceae831a7424e805f2e6a4b94b6ac4cf08b15b0629f84272e995a2e14295faac9300fc9f14f019156446c780562fa9ea5542b15c4b32bdb017c22d90fd0115578634f95d98d4e183aae4c1af2d8145d60d49174ab731c3c93855b7805a220c29855a38e1255e625c9882aad70d74992552b815600649be549f8a7614f425184b9100e1c1caf086d10df21f4ca4f52a5a54a4b1aa94c5c72d7a24949399201306d546e14287db2bc15396bb393532e69538ea4e93c0a9bf061498f47c1935a1f02274c4ad09d1532602c97a28bd3087c2f48638a94f0704a4c5335813e2224443897b22a24cd435d4ea9835a039c754942aa9470474b3e9648a8df1d6ca37549586a61d6442d87848cd720a433554738606547411a54378d9e4002a18c33701ee0c1aa06c5db2bb14fce7e082691f9d4cfe70b8dcb03023782991c69b0bd54bc60268471227a5dea972d4692ecd4b1e21284a72a6d4a4e8a094ed098d1e5e06283f1018516763cb835e8b2f16742cb84a4a4c712b43ec95e08a63061404d44d788d6541a096c5c90a6103be26b812d01dd489e3ad8784a39f54acbb151c787d20f8c3d651b980ca12dc22d51a588e2130ca769344a33f1a642569536a20f01f406f50938952181c23c8444a11b19449db508788ea130a837c5b92b45413e0fa84c49fb312f48839263018d3df625486070d993b3e23598e09c0f00bc6e6c22d2d25366623593ec9b2b5324c124d8f84fa098a6c2c02d08ea4eda6bbc9252af2248a6b7c46331a135ae016846b2b7135a613f81b49acf12bca274d51838248fc69bd11b12465af2699c92309893496254847928e534063678cf38f5e15625efc4ad27612f3e8dc961296f305dcbd3931e910b0ac425e86990e121bf23eec0332c55188e949961289db17445ab434b97be0e0c5e742ad850a486a04ec1110696045a038c605278d004617d807100220274717868d00fa13b415686231b0a064491696bd1aca24944919689110634cc3ee809a8c4701f48b384610c46524a156c4ed2d0e0ab2276c07d09da5a1c7d5906f2b563e1c0bb8e07263d0276008807105f638bc03e809d1a9113b66b78d72813b5a1c04e82ad9fde1a348b384f32606129c23085ed098624944419201263e1ad40bb87af2d163d7a04ecfab005a5a1c838906f2f660bd44928f8711064c7c04e818f04ce2de48244011802237ea0acc4751c7503962388d00802300440ac807100fa039415684ed2946249449188831a3234dc04d8009110a2d3c6a6488580fa34b2276c2ad2d0e1334261892511064c7c0b9817724aa3d8a266c475217d0ab625b868d00fa459c2799303094e14cc69184610bda130c492888324024a0c35a826f0f5e15f40b9931f1a890396072807d09d903f66ba846f1b1d0396b438fab01ca421c68c8475099a3e2a072cfab2b56340494284c28023056403880e5055a01f400885d11c7203f403e801119e6228403284b708be186471b88851bc92b0e03284b7084e2b0a679c0fd11421314491891f0a0a570c6f249fd8652467c31b40fd80fa004436c88a10086019425b842701ce00a4308845f13fa03f40cf916917de13bca1b85e681fb2284262892524e637fc6fe966b1be9004636c88a1098a248c02184f301fa33cc6ee8dff0d1a471c00842ad80fa33d46fb803119ed039603e8093055a03946e689251246220c69285d11aa234dc04d80092b5e5f3c6a64d518db201f4692981b1b9a249444189230086024c03284b7084e039c014861108be27f404d809f001209bcad7851f2ad262146b44d258db2373449292011246010c34684f3260603f467985ed250609bc6b58d2f02ee0042072c6d9055a010c03284b7084e01f40168d253036) (ReplayFast.packedGroup 6 0x674e27e9644b3a325e426259cf8b4e0fd409888130e761472351c963002a11e49ad84970d46110c22284cf262167362388031008e130ca9e94e72d2a248c1098341223664a405988bb33970f7408e9192a833182ca0c59c988e2539a98cc0472631671e212842b0942184c30a8711338167162148425092615ec2804bbf80fa2efc20c59c38f5a49f2ce0c42509261b4c30a59bfa1de5b82cdec5b32e5e054acddc3e505ba1062cdcc3e505be1062bedc3430ca61ddab92c59f0ba957361eb835e9bcf184cb92844297ff0fa4421841897d32fa45f7854d17fd371ebed8dc71bce05d46e84ee182f606347704455ab9a11526e3c18d02f6371acdbc039014d62f642e8722a543036c88380d6988b026c9508886977f0f9c1f280c0976b037c8144bb3977e2ed42a8854d17652efe6228c4b0a9e2efa621d8bd1bf92ed66218bb4b36b00e4afd59b38072486acd8c0d700f20322cd7c4e11dc966b672181771f59664e24984a10da95eae2548448af3f5e7ccc997ab0b61534e23894d2b3570ca420851f587b247d2cd4c99b0ee9669e2c383e12e05669650e8028a2b328540144bb9976e45645fc4bb797ee2edc3208bb897ef19243278bf6ad771264b5d40c180b20302ccec4a926712cfe410999c967b01fc0a84b3b967a2cfc40d8b3aa35746accd1c343042608d2cd0c3433251667e160963a9807209c40e8c029ac7358c2359048923318fc31c865088ef246423b599d8ee2666e4d796feb33312c43664c4f989e4182ccbd8b901b14136826819302f23e2a826d04d02f63de2621cc430aa6312accac8272189664e24884950b614b6696c905cb08f41942df905cad6f0f9c0f14c05904230125f9cbf117e6206c5fa533f941a084c5044f8580d212d4c234f7f820a5ada76fc493093e15da627cf85189d2386470933f1dbe065c7bf533f91c24cfab1dc2132c75389e1098e2706861d1c8d650ef892e43bacc8c58b2ca9663e87b86889f07124422d4e1988ba116425a86109bd73e0c70c8dea9f0705dc0c78f82b31b66347c1817b20cd66360c981791f5d66261f3816899db15f42ec4c5787d261d20b4c16903bd314ecc48b20989f05e46f648e1989e23846e381871ba123860bf88e0989f065476f4c3b90363132328cc3b189e190c328864d18ad313e62786470c96314a627cc4f0ca633b28accbfb0c8a2ef20b4d15902d1662e250802704c966263278a56b047154c2a88ae480c7082c031982298ab662462a86431879662632286511999661e2dc9292b1771a349165053a0a609ac1368e1291e3086c05d98ba919323c4464589188c26242ac5c0cb2b15661623492f932435374ac64d2183824594690562bac5664829d1c02d27454e76258939ca2ef12ac8bb581d8a260764a6057bf8b421be297bc533084a12bc0d5930309e65efc2bb981d0b9a1e7497b598391a24fd2cc0c1a527c565fe0e69362b2fb014cc72c46931c9447688e9400aa734714a9c51dd80624774928411980a60462b67c4af05065b3ccbdc01926b934de0e08d37016565e601c80cb015565de0e6948ab2eb5264ac68585098165ce15392beb2e315a427d596f8f46203acb6c4ad0a661f64274857b09b605ccbb545ff8e2217facb5c17327c565a610d82bcb2cf118c7b3514b897a452aa6cc5c729b2483aa79d4f3013d1a9e24b86a729015b8eb7196fd1ce904ae8ca83f503c2079c96b812b02dd51dea3b8998b1bf1a7c13045ff8bfe4f543e986050d9d17fe36886d30c0a17fcc6f59658f564df2cb1cfc73216353273dcfb9039a39ea8bbd1772c9d121e2138425090d658627b9644a3031ccc8c0595f99220ddc658543d8b3650f239ec73d0e721512caec7330e721852cadc73d0e6a13e2cacc12532af167c0f1451b839a07047db44559b0641f2099d1c900521154099851ab2ab19447ff572f83525cbaca9c32906460922ca8c27d2a215066212949d2831653ea4e9518b29b3c04907594b8b8e6526b52920eb28f06a4c0c539d807e4e72ca2d49929da554aba2c7cd0d7e1f7cba259438d3212e49e059418d4a4b1aa8fc9072a3d64fe2549734b27b010ca348444b277010c849593782ee64dac9cc00129410bd601a82f49a6756bc6995937a2ca2204b12593580a6647a2cec8ef0b391f760cb87dcb26763142625501809a5402c98c09325f564be0118170b25b150c2a09310ae5f12c4142972eb257193c335592984260b0411858b7843662dac93c65b22c14e3e1f9938eb24b0dc496059238e92472ca42592180be11ec01e936f0116461487e845cb23f5cc4a769400b01b00f4c06591d84fa646e06c916cb233220c4928090b22f5004a7697b2b22b12acc89c0cb25fd644606d9546a5cb12a4972590f807a11ec02f808cb21b3514c85c22d1ffd62ce0c881891e3922a60e288a8affb208cc595449894e512207ec4b12ff9039607280fca69b06749a6547b81ce51eaa18c755286116761ed859caa3712c4a8d54298a7650a2394c7150e5104d602d8134b0170054c0557718d4a5dc2aadc1252ab563a609898e8ad8f06b4b6353438bee4d0a360c4250d810866a038218a8ff00bca3f513d88e644f2b32c0392cc952062519480b2131e8c2525699827a51b2a9ad48d2d322204a9a59079a6e450ac82d11b294d640e0e094f0b203039c0ce853f037a05aaa78c04729e2))))) (q (q (q (ReplayFast.packedGroup 6 0x19244cc954e8ddb1bbc5eb8bd32e522f422d4c3e905e6211c0f7841906a644c4d3983b5073a2e745ea85a91026167c0fc8c9c8b5369cc1ba83e905e6211c0f7841906620d4c209839d19060edc652874f22622e741da8bd501e60c1446b896715620d3c6188325064e1ce43d287a334e2328c2cb86d9101a1bcc90881e703c602943648ca1017205bc06d91b1002e02322cbc7a30f4a0bcc423891d0b5269ba0f7da73076a0e740f786ed0b2e304c0f58bd4971709ec38f459785e6165a5c1c3530f091bb6d39839d05e60fa4423913103de2e742cbc35323f507be1f4884705e644c45c588110dde63244099a73076e0ed41ce837508261064198834f03de1bb4d3a859703d628ba376c6ed185230346428c71190231fc08e874304260f74324882729361dca376c6ed17ae2f4c5d38bd1175e2f045d68649104e672c4cb94848ddb1d24079830511ae1bb46178c07184a085cce546ed8e9203cc18288d7239630446398213339507be4f88b830b2e07bc5cc45978dda165c0528fd901ad2e2ed39839d05e60fa4423841317160ce41a28b9297171e8c3d2873934e60ed41ce837505e60fa4423841317161064192834f34e269d4d3b89f10bb2175cb56880d0e3d69de0f58c0d180e30448e5c74901e619248e55a75978a2f4c5d78c0f8c92263a5c5da73076a0e7460781ef170607cc5d341ef83f207bc5c54c0fb4e60e741da8bd1181e07ac5cc5729975e209c3249728b4e7211cb074bad842a085c5d65995823a59f25d9ca5b14a22ecccca5a718dde332431e8427096669be25286c90e3d472e8e5954eb4db526caa74413868e0ebc2095a6b8cde12028f9d1f32fd569a60c681931b9556e6adc8610a567518c959593d895264f2d33c5e90c7210ac0145a659e021312a08c3d104260ceca085a638b8a6962d30c6990e0a1be2ce8c4ab019645d2bd2c7112f494d7e2e299d126bd697e153922ab37f69248a5599d8436609ab2dc0352cb54fe63f296e127f266faa87d50f3339697666f8ce1105232b2d2dc4a72e6a13ac278976700be11ec01e8537298e1cfad2cd57f2cb5695e253803d08fe598422186010c1213ac97587d10af5239688d868d11ca003c8a05a558d3e09ecb7055c7ab8e5eb2d29c27b0d3e4534d2498d882fb05f47b04ce9894e14d429b9311088213c424d84a325d618ac2f5801f08b5339e49282672b3132ce6738ce9105232cad28c7092a751a8697584eb0d425542d27c3270646079ad26c0f906092cfe3a38583167d692e3f299beb49314d424d8070b2875274ca15a47b1aa02bad22c3e307ca0992d21c4a109260a14d20c90b0da568fe48582853325648e19c9922921b1f1c3e9927c92171f3c3f0927c8ab7242c8a8890d12f606643de855b347b123435a45bb8a421ed42dd5a3b84160accb9b5a3984fa1a7c25e82b72e6e098400f802701924da4d0b48a3835e632a07fc0dd0a4e13849c9890512164464451915101fd5b16258803f033a5b14d1480d8b46f11ac9075a35834609fc2d95a33895e02bab2cc5a32cb168c623c84eb2c1168be10b86df21e568b61f381e6af5f084c16282308dcf1fd498686e7091a18642c6850508b91e3e1d497ae8bbb1d2c3c785dd0e6168ae05994ed241d4e16270841d0aae251c4a588e512121a2c9c2932eaa4749cc47495230ab168a6141921a92fb4544494952e92ef12acc06488b84da4a0c4bb897d2236222c8a080012cb5689e2c882890fe61bfad12c05f08fa0232d11c4a7301958ae01e962ab44316dcc995a1f88e254faa8fc0e7033a00fca8f4cf399e61b52d0ec4d50b421512d0dc19d2c916866a4c94ed25f1685e34f84b10949210e4218810b42b0ed420a5a139316582ad08c22d08ea5a52957d2af098950be2318905121256a449385b72aa52db630e8b6ca7f3128c9fc942eb2db1734cb65a0f8f2e078a319c24d187901a6034863308b5683613e973690db11bc43653cb8e224f2ad05c4b104fa65e2d04c29312ee25f44bd800b128a235449590f5059620942624d6981a235a2d03c12702995f7625e97dcb40b1a6438497ca9ad345b46b4917a825f04bc0615a0389524b942779734b40312a402197ab28525062cffc48b2c41612e021869f26f212a430384452f561b4436a84ef0cc61f3cc2559fd87a615b689499f28ac315b42b059fb86a61e0acfcc35310b6489aaa6c7ab02c65532b56c4ad233e5ab42cb59f7882a5bcc1f1816cb36366c406d59f58e8e132c4b04bbb97762e429b3c3f126cd609e1f89826b3e71d3c1c683028e5b1d6cbac44e78e4a1cb42735991814606ea4dcc58b07c26644b818941137167c63ae834d062967be3a28776b3db047c0a156358ea658d411a54bf899e52faa56c3ad295967ae3a6830511be21d449b89ad09ce1cb43e159e9b2de46fc36956af848a5ababf3c4db2fcd5e9e14281af0fca5e9acf3c1af2ce1679600b816a8ad315a427c49218d1a24829bfc5210b724dfacf1d45b31222272cf0c065096e5eeacefc4b700ca5884331845eae5703348b656f58c8a3ffab61c0532e5544562f69114ace70a4cb61458988e25a52005c977128a25f446a911b052643d48a080b705965b4c1ea800b0b125bd43ca9672b3bb446c14990f5228202dc16596d30f1a0f5400585892dea59cacedc5510f8567664f299d790462782ceac6471625) (q (ReplayFast.packedGroup 6 0x2b120e8c0312d2a089c1158031343e10d421b80530122473ca9e8923124e4844147911b122221f4c2d897103a248fa66ad9cb117608c2668c7d10af9330e21390a6997b12842498281348132ee3b484fe995740ec249801b289932961128137010d328e2138425090125a6212842708ab1154bea417f95922a8c1bb8ab281ff05fc01b80fe814300d40b984a10926099c1e08969014132862129082870f284c5538387159132762549418814f00ec068819d014d08ee11d97989933047c1a291b30ee9325e19391ea97af017c73b434b86960ddc1c68bd6991b125caec4c858a722f7a641c533084a13c427592b299031a7c1b3827b325e098a63dc02704c531ce48489272aa531c6012816b075205c2635c36704f655d262ac5c51d55314602981cd0166502c9464c418aea04342bd4c3183264922617c5cb134930a62389794984b548c4924b9b9736063c0c9818b1ba1306642799fa98274194134903a9823650c2548444981f31546638c510c9633aa09cc26d2ce60a4c0008138981b447490a4473805e13842399582980f11e49ad4bfb8d8e212c3f64bf986aa66725fbc7430f1a676a5f3c0f70b512f561a782ef23f52f4e40d878d2a952ece32799a087670ecc429834705be615a395c6b30e96193cb8d899f133225944ae85fb0e565c72005c00b307d2e9e3d087ee97472a2c4148a88973762ccd348e16848f523c11c405b80b6091a5c1ce1b1d8d2cf609283f50b3e078c8ca942b0ba92b7e3a3877695bb0d043a2864f0eed24de1a082352a3a50c247bc743104e1dd216bc3e505ae10623aec74f06065474c9445d391ee174c5c145dd90b247f22e9c7410eba1d646468ccb0ba60d642ee8cab126e310419a8add22c618fc66a866119a20854cdc8c7b15be03c40a6814b173601ac45d956295bf0cd4183963511ae01ac5cd8150926f24dc56ec5dd11ee32aa49bd16b19a917763ae8c8d0eae335c19999f30ba617748b18937188219ec66a493791ae259c49b8c190ba617748b1875719ae1d7464683330eb2332c39b8cd50cc23344b3d8215089667f4b0d8121197924de2e985dd22c618fc3ae8c8d06660d643ac8ccb024a5e4c0a880f100d624dc59e8c40926f2e9cb1a45dd8ba60d6449b80f10bba5e4c60c45dd8bba07d466149378eae335c3ae8c8d071a0ccc40c875b197667ac3ad8cbb0eae335c2a68cc30bbb215c66a45d38eba32343ac8ccb0eb632ec3ab8cd70e821cdc56e8adf174603dc2e98cab2a8a235c46f887503fa07c48c48937198630645e88cbd0996047c28585dd2c6d174e47b875d191a1d6c65d8ba301ee1d5c66b87410e6e2ecc655954511ae237c8c4893703fa07c46618c1917a232f4265811f0a1658dc2c085470ba52f46098913697671d746468ba30eb632ec07b875719ae0d4c8b88bd10b5223744b28bd5176630641f38cd505d210625d9cbd3076a2eca5eac63f0eb2332c3ab8cd70e8231ac35985fb0bb63344330943697a72e8c0f58be697a30dd41c18c9707c610522eec5dd0a424f0c2c84b618ade2f2a59ec355167a2d825e5c851236d2f062b98616977b05841f694ac9767583c5b04b9b823604945cd9192975f06ccb3281de91ef216466a47c191ee1f025d6c347075e10425d3c20f0426609c63d4b3d824a2cf25cec3570d9d2e6e1ee8c188ea70cec2ed82150ea60c0c46b88dd12ce259445f92110bf608c4bd7868d058e4c14bf286b8973308543258234972714cc2bd4a1fabce027a4f8c85d2c1d1bce3ad99fa8ddb0c844a0850e8d93507c06445a9866e5c422cbc0f901ea27ba052da7304f202920f7cffb01733d8469b8e86814b0bcc42380a534e6035c5c586f51fb10296d3983b5073a211c1f482f308320c9c2cb80b902d268b401285a50de6029406b40b98b2e1bd41f482f3108e10641a78331064e07bc8989a73076e0ed41ce8413017216a440985a50b3e169c95b89f1143e0294364872301b64a84c02808d172611fc92b8023021e1bb25c9c34f011a118423f92570046043c710964d1e49287e37a86ef0de615ec012801b084a043c5c98a1f141228644f38a0d175a283c324811f07ae69b25c9cdc7050a62e47708f2702ea3e2a4f8c3e9108e0bccd39839d076a44c420c83270b2e16a4409859f0b4a0d4c4f886f31402288c0fc8b0893e3165c37780b907d2211c179841334e60e741da913108320c9c2d488130dea4adc1ba80a50d921c8c06d92a1300a01ac31f8353069e0cc4046866f08fe495c011810f0dda2fec5de8bf9175a2f2c3d1c75328e51bb6b748e208b531bd43d2880d1725165e1f482f3108e10641a9834f064a44c4d3983b7076a0e74209891d102258042cb85810b4a169c39987390f46009400d849334e205bc087857b338a16a45508a0114462c9c57c8aed01e61d3cc1194128b530dd45d9871f0d8a0a146e38a0f17ee263a0f7c84707d20bcc0f78419064a16a437a80bb057916a62d481ef07d20bcc4238419069e0cc4193913134e60edc1da839d06ea104c37687a513e224745c9c1e302de2e3e011925693e30bcc1f4884703de106419287390f4a1e8cd3885a9069e0cc48989a73076a0e741ba8413101a165c5248aad13e22a3c8e58a108ddb204c408859f0dde1bb45c98b8f181e2e6a376c6ed178a07e463f46ed8dde1d2437680f303f20c146168c9911b2) (ReplayFast.packedGroup 6 0x4652aa2d8971bed547617484a1004e0b7c12f511d8856109c88e54ad9a56276aa4dca5b15b6655458a4ed394e22c443598b2298a7314c58846398856109c192834f0c723b4aa47c07f0942009c12f826333761bd41d08353286d5136212801b0042109c22ad7cd08a950dea1b944d161a206c585544d9042209c5955437964e2ca440e8b08a85f0e6c131529380a64a4aa0fc425084e120aa0cc8e114410c6e0358482847310ac21386f121fd08ce11c831b04654f0e55b93c30ce63742a09d3c31ba219cc56b53c38cde19b473b5305a60a2cac4128b0aa60b20ac40f8b0ca5f74ecc551513da27a2c9c4168b0a99571284249842b084a32ac36652b7868a67ba2b4c7610ad147ae594881f164d474e03f913d1052207cb008b28a39701fc5648ac71036209c56596011579471e24f8025034a05aa8e1c3a1076e098a8d9c087090546c652b834f158944f6414882b161144de500882913e544763778634a15710ac2138ac123a6292a850c5990a29422e3228a56a0ef1e6c93e4fd9958e190455f4f9f866667ca7c9d88b23865aea778c4a109322f541a799b90e05190e32199d515a5190e3218ef09f172b343218ae69eab19243258ad89e9b153450d4f3d884a109c04184849e634fcc6fb4ba395b22b6c40d8ae094f72e8c53d4ebf9d7e296a695cd2b13893c9e215842519553bc63208ad89da72c8458c864914ad3ad675a8b1c9d7f292c4148a589d6b2c6c4148ac09cef2adc56c882915b539b65928b2110462b1270bc4a1093e0d4c8e384149ba32c8c59088291589367e5838b23104e2c826bdc5b724093346250802704ee098a650cb25103e2c8a639c04d227901fe21390a700fe3904212908318e641940c7993098e701fc72084a1093e124c24c8cd1194200d423191351b3e35ecb6384db0b6e31cc21a4d9f994244d48624cd1884a420c89a8463006a024c24f8493085610a4bb992fb09b605cc0c48cd11e99362628a89d49af7127c249842b085243143e88d7a98e3075c24f8c709a5719244f04cc3893e1264b6f85b499571d643094a63875a098a52fca9107062a9a168c56b020e13ea03fc4250036109c03f903b05a250fcd1494750506033452f90771b023ad42358a631e62516c09e8f933012422c01798f094c754440ce908b29de3e4a52fc07f2076006c168943f019a0a0ca3a84272142298c75f8d170062013452f890f121221fc49393ed2afa39b4a888ed294c701fc81d82d128ea109c8508a631b1200c452f8905121e242488d887f124e48fc9f881f32c25298e03f903b05a251d4141801b3452298c52f8031006e34aca88819d1b3e3504780957c94c7109c8508053323e127c24c8905121e2424a17911b10fe249c6d294992aa607ccaf84a5f80fe40ec16894750506006ca1f842721421aac25084930856109421b84350bda1d449c386d10e260bc41798dd10c6a12148328ab7149a2b541fd82150bb61914a8a42d180fe40ec65580d105a212842128027084e297c53190771b023ad4235804d1985298e213807f207632ac06890a114be0b44250802704be0b8416e8e931aae00c4c3d4a5f80fe09d481d437986f2298c1bf8a9086f30de41bb8a5e98f7128463d4cd799ae297c5518385151d335e66b8a61072a2aca66bc37f070629d2655c07f19550b46249801b0042126406680c5015602a4168825304fe273c4e6906506fa0ddc4f189cb0fda1d8c0d583169987097c144953c80ff32842138ff9057e335c661871f0db21c8c00d84631cee4194b688cd719860afc391871f0db2118c73b90652f7a248c488892b11a6037c2508493004e006c03f8e17348e3aac24f802504ce028c1ce80a5059605bc14496bb0c32198c2bf8a151da605ec73e4eab8926006c05583b5015101fe66b8cc3057e1c8c38f86d908c639dc8328493084a006c03f80ab015227441e083bb2d4619f433c89e3139627644e2992b13c101fe66182bf08c6037c06c8eab1de2293403f89f503e207f4ca28e929de35ef4491911b057e037c7784eab857e330c06f80d919ae1c8cbde8923223619f404085d91d563bc6162911f1d953aae4f481fd14a139de15f837507fa105c70bcab7236219f43318679157e292c5608ac72d964842661c01b27c6385c6618cd72f7a248c4888925120e0afc6e8841720ca0ff42318ab7139e128424980a314c63aac56486d51cee0e542f6866f01e22a44bbf843313121d9c904800100621d3456389f319321142755c9cf014612840138eab033a4c22755d00d2b423c1a70bccc319ae0afc6e8841720ca0ff44e784a1004e385c05181a503564c2473bca632f7a248c4888463156e12842498ac90daa0e542f6866f15225dfc4c496fb000200dc5638a4b08a619247aa4e1780364f8a6e8c01b084e5a2cbad972f055a068cd1f85ed1c2e37448558f3d1d7e567c06590a09c2f118cbde977f006200dc7a68d2b1de2032c7808e6c99af385cd218cd69c2f385c56b82bf0942009c66b89df1942037c06c80830102295c4ff8e77014629c416398d5158939de249801b004a02bc51081eb03ee28f4562839d192e662270bc425084e277c66b8e1720ee11ac6c080cb1d6a386c0d781a3211633ac7c94e1b8926006cb5f4e17857e124c00d842708c6037c75f96bf1ba306bc0d190ab1f3e33ae78096bc99af0afc832841707fa))) (q (ReplayFast.packedGroup 6 0x20ac1619305333a2a0451c916b14a20d84187c30f0c1a2bfa1b0c2c500fe667431f867915a23c7439689f9023a01b4a08430f94a24474b7a8b00858703e4082836122d603e40828a9706c20c3c306838f30f65e6447a863f0cc20b0c5418a5306761d749d98a9a85871d2c35982c3085e285254bc42508521d6c2b696cb09f10b0e5268a7d05862b5250aca7f149e2ba4161c2c30676084c2ed951491eb03e41b0830f020a1834c3d9799003600842139163131202344648d83071e2b845268a7d1526447419d875d0c8a2b52464ca3b03e227ea306c66d1e4d0d86082807f144232845438a3d0ada2a745758af702420d8458887592eb207c44ff4361af3210bc56b91e314ae4ecc19d821333fa2a7a187c0f9020a5e642128027003610a4010802530f60c3cb658a0b142a1834cd2842f2f26285a187c0f9020a61ec010849901925e642b6830f06c20d5c33d88c913a610bc4ec48c9a3aa0bc405199930e450c3e532830f13a10d862b6979906c2271c4e9842f13b21836362860c8adb1094214856b2f250d86c3d9799003600842b682eb06c220a6213924c8adb5e6400d802101ae03640518361811a1cb4bac8a670eb210bc53642d5947610bc51a429d8856109c56a902f1499041603f882907ee008424c8a231ba247ac14e810515621e9cc6480c905aa29cc4f0830f85d6028c06b42d58942009cb994105853a01fc1fb88290942009c1ae879306fa0d8489b82d506760ccc75f8aa1020a0c3c13142d580fe23241ae83f71ba215b447a8a7305aa10145c5901a91eb1284013826704c515b64648a3f07a60fdc6e8842b0932109c53d89e10ada29cc16195cd11e623d44668a97041e085c31e8eb4952f256c0e38298919328fc1e991eb07ee374424c86d90dde1bd475a8a7b042e27842b68a7305865734464829a8adb0bac05199b086c301fc414829d03e228fa14ec07f23d644f41fb8dd11052109c1fa91d32a96167cce78cc90db21bd45588af91d6a29ec63a879306fa085c54b856d00fe0fdc6e8913d23d6167c1fa8cc91d6a085c232812502aa079c1b080b12faa23d40a488cd1d7e0b1414e4a9780fe20a4aa58ab123a61bd463a8427339e2be459e807f1052085c1be856d94020cf408f856c81f301fc41480f9152e3cd40fb8a009e6b05cc03f8a97227a47accc4882908ca07b451f4a9782e6006c0128a970e5a4ecc08b4a9782e6006c01298dc8adb256c479918e88cb0fd4cac435587ea5ce207cc0f908ca3cd403f882933b60d542b68aa086ab05cc03f913d23d666241fb8dd1072220a421584250852109c199971111ae07dc89b91e115f213fc39998c914f60f4454b8ebf205e0d5475a9473042e464a79ac17300fe20a424f84930afa3d24576446581f205cccd099db08ca3cd433c8aeb1e93154c77e4f3582e66684ced807f10563cd42ec8ad09e6b01fc41585d91e3b5e6403f999d15ca19b42178afe9dd75e641ab867b1bab2c442178aea88cb119407c817333420e44bcc807f0036109c651992908de3d2478f8dd50f6a0ab4859446581f205cccd099db2f3210942138f1d1dd63cd47a48465090264a68b181f713e93bae0b99799084e608c2a9818515d62bc4c3d9989159a3b8c2328eea9e3b03e49d981733342676c1c884271e3a608c2a9818515d62bc4330867933122a745748acd1dc611345714f1d82e666841fb9799084e3cd478e83cb315b099cc7c40f981f24ecc03f913d0ada176265dc7690a0115b60b9849f092610942148cba81f305cc03f882907ee127c249842b084a10a421380f90af615f4cd08dd123d62a84cc4833301e644dc8f08af909fe1cccc648a7b07a22a5c75f902f06aa3ad410b856d28e7046c0a64a9787a20ccc1098f9f11ae464c08d8121147e0fd4cab40f9872205cc03f882b084e64a4cf799db33d6165c07c9989153a61ec8b18a970cc2154c0c08ae3159a2ba42268f5e81f32a6407c8ae4952f165cbcc842730f65d648b1874122d618fc330947301f22a5c84e5473884e2a545668a4f15d20cccc56821500d651cacf7c829084a2a8407c84fb15d9165e2cb8a9501e627dacf5caeb01f22a7acedc42509f564a621284fb325167569828acb1592207455e5897b12e2b12ce2c75720ed668624f8493084a10a42be875b09fd6676591882b160d4b6e3b0907696132c2496d55838942009cac15989893e00940b7954b02d547ae8f5882910462caa65dccbb0af964be3b08425085213e2c94caf101f22a92306c42b084a1d64336860cb1e30b8412f58b3960e20b4590563b858a58ea584d8b3161a208c58458b3905a20945945897964a2094583588b885610a43e8587b884a109c33c8480b0b70fcc37a9968953b10a421390a0952f10a42138a99154a2a74549844d21422a5ac02c7670c295f96250802731921e9c13157d58042126406180c50dea5802be6c2eb13c55e662128fdeaf271d6c27c574f885610943ac8614ae530f04131571d8856109430a56cb80fe127c2498425003610a40128a250afa20a4511872d27661d6cb5fc10f09fd5ab65908b2510362c8ab51c821164159ce24f875b338959960ce819f03421054b7983e32fad5936249801b01520b9c0575637873a0992755c49300363aac05582e9082d58d62129544abb31284ba755838dea0992abaca251446209c50d554b8b3e) (q (ReplayFast.packedGroup 6 0x5ab4a1b84a1084a006c2148499004a109c32c866f0eca2c745d184ff09f215ac087835123c266e457d8a8b0e0619b2265c329064a0bcc20c433d84622c9c03f87f32d5a5e642128427067a132cd35865906ad132e2158427205e296c58a842f0c9e2b6c3318ffe867b01fc11887f32d5a5e642128427067a132c58a842f15b619f424044cb846201fc3f996ad2f3210942139a6b0ce20d5ebf78ba2867b2c74551807f04621fccb568425084e296c19e9a6b174657dc1188b270e925f6c4cf88bf06722e6219ecb1d14b62c9c3248aa30e920ce42128427162a0cf4342848300d646b4ab14231af3201fc1ab82310c4a0c3c57593b30e4e2a8c3aa9171292a18fc58a842f09962b6a393c07f046218941878aeb0e9a0d5cbcc9171292a18fc6ea8ad70997478c333807f16461e3454f8b1114ae2c6419a85db0e4e5b7c57b84cb10ee235c4af83030f6e17ea393ca9f09b6006c012811513fe1c9607b8efa8c4b2c8c40e8b0684630d5c3c4860d04622c541ab83532f322b6c217922715dd08c6306835706a61fcc03f84a10932109c40e823115fe61ec9d98ad30c4a458ccdc96df0cc22a0c3818af50cda2c3a312c60d153661ec569830f15ce006c010802513f6045407b91710cf60234529806d1a3d08c61ab878900fe20741ab835304620fcc312922715c918961ab83530fe6109c187862522c666e4b6f86612d7629fc5718ae90cdb1b7c2268ff68c4b0c3c287c9f7003600848b58a4f011a01b46a543f395a20c3c566423180fe20741ab97990852109c2178ad122e218fc330867b15aa293410a93b315260cd41188acf0a325b7ca1e811b13ea28cca1883e1225108c619a821500fe2074bcc842f15a21d2c3c684cb07e621d4461830304620dd415f896e87e7176c39843578fe603e4bcc807f33aa0c3c5628ab9041f1834c3d8abf085e2ada07cd79900fe0fdc07c87f3103e67548f58ca130f60c3c306810595b62bbc2178b1481f30fdc03f80f9165604146e88b2706ae2c54107863f0c82447475a420f81f22cac03f810507ee2c9c19f8357162a1d1410792d506c1083e07c8b2b00fe041489e83f7164e0cfc1ab8b1507e639dc54e8afb0e8a580452083d30242238c03f8dd10856109c107850d0c7a3afc75a867d042e1c8416d8a7a87e72c9c03f8429084e1934b1c89971346259c8c483612c0229041f78ab307e6428457d43f3824259f403f842b084e083c31e8eb5042e113453d850f0b025c1a1b0cdd10db21bd43778a7b1d6a085c87943578c4a01fc1fb810501f22cac6e8856d1d6a44f4593833f06ae0d8475f850d1cee0fcc37a88152c0216042cc8a4115f60f4c22681210dd9189603f83f7020a03e45958dd10ada3ad489e8b27067e0d5c1b08ebf0a1a39dc329979914f60b143928a7508e208dc31286d90cd9189646189a31176259c31287270eed1c96329833f2f5e194c19f88bb118623bc4d18777085610a4392874122224644559466d8d8a5f3438f456d8cb24472286cdd1042a084c75a823914f50d8603f8dd10856109c338902f1d6a0d8410b8a7b0dea5f9416d86c50e350d86593807f1cee37442158427205e3ad433883610c8e109cb6f856c86c32c9c03f8e771ba210ac213902f1d6a191c3388a0306c22bbc56f89a30a1a15b6af98afa8a1b109c2cc99cf232a2904cca8ab286c319c421584250eca184a1abc10500fe0fdc6e88425084e69aa082c0f9020a1834591410581f20414591430f884a006c21480250e5a1d6c913856d069a5afa082c0f916560b5458e8b152f3210ac214830f0cf619e452d8adb085e2bbc3ad9191020a2aca187c0f916560b5458e830f15b6478c19ecb152dea296a187cb152f3211842178aef0eb647f4a4d42d58cc24472161c6792e7d04163968a03067a01b497d8645042a0ddc3d140f980fe10ac213882b01f2041416182d514364c14cce91013192183458087330f4e2bfc8fe8aab14a20c3c1be833b042a191433c8ad11e3a1cb44fc806d0f462a641a6810d06290b5616180f9020a5e6454b835706c261ec11c8627153a0fcc37a98c92c022054399878b0f4e1604bac91fd0a1a0b541e98759149e2ba44fb866d15c51d662178a53161e27ec57a866d8676085408f844d0dd914365268acd15a627d45678aa915aa0cec10a874d023e132c1e7912c86c30d5c03f97990856109c6508aeb1622375454e91010e9a2b5c57b8b1923c6132c84585db27662a7c7cf88d711ba21dc4b287b10bf50d5e03f83f7085610a421383570eb24664bac860d19422bac52b89ff16322a748c8874d0676085457b8aaf0996047c1e7837d23260c8446b894123ae143454f844d28262622161c0f9020a01fcbcc82c306c22a5c33688f5194261ec306862691eb5e642508499084e2a74b0083550e661e2cbac8a1511ea466430686fc942b1264651987b0cce5cea47ac6d911ea2b5c5268acd15a62b3c377874d0996503456a48f59baa1bbc50a842f1506294c58789fb15ea0b1432588f4942b29fc5278ae913ee3e2c57182c511eb01b408f94108cdb5e641ab91e30c4e0d5439991fd23de3bac56b462795c22c5c2178af086c301fc4158427260a667454099cf15e645ac03f999d260a2944187833b04260b1431f86610cda19e45808aff15a23c74226872d0c4e27e44b888c32e250b0e07c810500fe) (ReplayFast.packedGroup 6 0x664cccb433d882e0dd417f842b084e0c9448c834713c2263c4e54321aa3a046a17fd7990036008421391fb05e6022c92689d08557046c118979906a60aac18782ff0c1a61ec31391fb05e60b5217fc11b06a608c417f841507d22c9217fc11b06a608c425080270f0a1ccc59283e917fe697c42142d593b2274421789d28557046c1a9823105aa2c945ff82ab05da277a155c11b05fe1d6ccfd863f0e5a0aac1a9823105aa2c945ff83e9082a32f41ba842b084e0c8454f833d2ce66854538971d0d0644044ff8a57150e0cdc3ae433d85aa046c1188b2506a60fa420a82ff0e5a1d6c1908429085646442508027003600940879a1504c50c86214842b0eb646442508027075e098a17fc2d505562b5c08d835304622c945ff83e9082a32f4ba78dd52f310aae08d835304620b545928bff07d2128424f84290932109c17f91712c361e14333873322f220442d686fd024a0aaa17fc11b06a6489c11882d5164a0fa420a801b004a0bfc54f83b1022267c217fc2d5093e124c2ba8b0705fe006c012811515d60cf44ff42d5823608c416a83210f12174a190c35323f60bcc3c489d085ab046c1a9846105aa0c84306811b04625e64250849f0c4e2a943ad866d33850c8608d99b90942009c1f491fb2456105216ac46102360d4ccdc860d04625e6419084db085e189c54183e923f62f5416a841505d2294c587837514da0cd4325875c8643118408d835333721834118979906421cb43138ae714fe0fa48fd8bd505aa10541748a4f15d20dd453383350c8a1d72190c11b06a666e4118838733f6177493e83210c7e385c50289ed13d20dd48fd83350eba0ba44f5438788c21d6c2874321866e046c1a999b90c1a08c4cfd85dd24fa18fc3308e1706ea0e1c1908b17150647ec3ae82e914d90e1e52e91fb06c30bcc4e24321866e01b43d1820f84260854542411b81f201fc08d85cb1579046e08d80f9158a0c3c55c820f2f31046e07c811b00fe2b1c41385d71579046e07c807f158e209c55e811b15220ce41188acb0b0216642cf8abb146204841908aa70f260e0c1b08387221e2ae42b585d8870f03e4563893b11b25c3a190c12101f22b1c03f8dd104622b2c21584290f4e46441f798c90db21bbc53d8eb507ba085c44d832112da2504aab910f157e1d9455c436181f228c4563811b1522284c8fa88f311b65c3a08dc23101f22b2c03f842b08524ecc5638743104e2af41b08a130a1a49f48c8878b154e0e1c3a68abb023616042cf8a3123ea04840f588f313e624f41ab910f1571046e07c8429085608c4565850d23222a9c9d98ac70e8601fc4138abd06c20e1c93e878b33123744bcc874f1462472c1fa846503c21b6437a86ef03c627cc0588a7b1d6a046c1a283d7042e23b42ea916f135a151c15f87c50d56037a3a7c0f927662b1c3a1807f104e2af41b08a13093e124c0f589f306ae15f42ea474d885208c407c8acb27662b1c3a1807f104e2af41b08a13084e1664ce790f9146207ac4f9450d81f24ecc563874300fe209c55e8361093e124c3b48cec86c303e403f82311596109421387311572143473b8a9d15761d34399876706aa2afc5188121090203e4563807f1ba208c4565863f0cfa3afc1a187771272265c2c0896706c2203a3a6cac71cee2a7455d8dd124fa1e2c651863f278619f43318abf1d7e3ad42ed834333ea5b22286c0f90e622ae4bcc842b00361184217850d157e1d9c6f34731884a10a4086856b1975143607c823115965e64250842b004e10a42178abf0ece49f48c88aa70a1a27cc90483bb04c5143603f8dd10ce23afc28680f9158e0d0c31f8425294628c48e5870532b90cf62a680f71e7d0c0e88484a1004e1e9c1ce98c904bd08c607c807f0fe608c4a1b96ad067a206c563873100fe206c393878d0e9a0f8c550874f0926006c012841708320dd41ce839f06a229cc0578a231402043c18180f310ea3bcc6e489ad032209b43e2474d80fe206c550878d0942127c013802515620f6c393841718f60ed4511816f0e9a29641a799b904c91d3664b83830e9e109c19a87591512084c3a6841907ce28fc8fa88f311b6256c0f59a4d0242280457691e115f11d361918351140203ccb8888d733961d348c94759866a0e0c1f2823933722c6c1a88215140203ccb8888d711de464c8fa874d823e28fc57c859b03c50c0e19883028e6308c407c807f067a206c56387f32d5a12840138347337219b4132472785e62782336c34707c60e6c20a433d80fe08c43f996ad01f22b2419e866d07621c9c20b466d80fe08c43f994370cda127c2498cec8cdb08c407c8ac900fe1fccb56866d0e4f0bcc4f1466d8fe603e4564833d0ed218941a384188c4b128424f83e333850d5e2128429130d0cf61188b2701f22b2403f87f32d5a10ac2138aa306720cf41a7902f163a0d5c31f86710cfa2c545d19639132e259cd1782d715150d5e03f82310fe6109cbcc8ca306ad0cf6118807f0fe65e6419e8ca31746109cbf7433d94b608c45938aa30e920ce407c8ac900fe1fccb568425084e18fc19e8b150c4a198c58e84830bb601acab188bb117a259c4ab9a2f242217ec54586d90d560b7c38f462594b62c545938749067250dc5d186852c7208e44cf8999151622fc46c8bb3060629d44f1837513e10cf619e8aef046203e4564807f0fe6)))) (q (q (ReplayFast.packedGroup 6 0x272c2ed83490bfa0b543b495d7062202241d1824904363b5a07cc0f902362b22118c11b04622caa042c085090d0b9622a89df0942009c1724455884a006c010842713c6046c4ef871708a9204621284270906628c4e847c58856109c1098215139244044ed4789885610943a0874b0e8618545894785945e0e0c516475d8b0a2bf23acc38d06fa2a3a3a7c3cf06fa101a3a6ca47071a292a396c4a3241918961f486248e4f1a7c6354687850a228a336c33b2f5d194e14096e6866f0cdc8eb42b380be3862031c2b300c5132e42e84ca8c9b00d421b464b903a669a31cc4af2b9117961e08b608bbb0d4c5ff45d3807e5fda2d4c2d911e1167e25494f68b331d5c60c456d873e5532287c4d52cb101a625a80688a1b0fa48c3411b8f5e046a16dc2db30b5119600c94aa885f11d4af44415896a4a8a209c22b2c4d0f5e2598d22870f12d48ae43618d1a4d0a1abc4972e810d5624a949e86a32174afe4321892e5202181c02f2ed10b462f296f88557107c89741eb83265f82095c9e30237046c03f82ab0256367c0f582f305a107ae0f5807f055604ac6cf94370236128401384170606523c1f78262860701fc155812b05a3009c00d8021004a278441396dc83d7046c03f82ab025650dc1f48d9f093e124c00d802505d25b64052841323f6105caba857b1d560d441ce810f02af05bc6e3412b8256046c0ab835105a2109c212848109060204755863f177e1184118979913ca47ec1548dfa82af04ac08d823102ae0c845028303082e0d541cf81ea86ab08c408d815706422814095830318f65b640f5c1eb144d0c860ab82d10256046c1aa83212db202944df81eb13810c8608d812b05a20d5419095d886ab2f54212801b0042109c1b0415785a204ac08d842500360084213815706aa2f541ab836185e646ca1abd989082e0c841cf998a86ab055c09582ab023608c45948a4306060f9c20b841906ea0d1c552835706aa62f431f898e86ab08c408d841700360d5415680d713c90d5e0eb85d682af04ac08d82312f32006c0128157140a290c1f38303192e105c20c81df01be0d541a382ad144e2a9408780f32dd2373a1aac231023610641a78a5d064a105c1558b2905a2128424f84930852109cb6c839f0f5a1b548e695b31ffe192458f430385e627920abc2d10256046c212801b0042109c5ea815706060c84cc5415785e6021c24289c30e1a5802095c11b0462008459283e9153a0d5457b8361057e0e1c54f866d2a922abc51099892c9a055c4ff8345023e07ac51e96010b3e1b6409580b1248e0ac41768a8714ae084ca544157893e124c1ab84650afa28f4b7581571bc90e1e1688425084e120c1c389ff05a202044ef438786aa0ce41688231164a046c1f48387082a0dd41eb88d91332553c31f8ca287af1094b888be701e203cc575988f14410e1e1aa836102360d1c2058a9f1fa60e54538960f13bd0d8608d823105562c941f480f9082e10641ba834723622a7c8d3863f0c710d561558b20867b037c06c42d78942009c17f42d185560b4416b8b2085ff0b9c12f42d7823608c415582d1164a0fa407c97990856006c01084270e862b5c17f82bf067a10541ba82d714ae0d0c3298777132e23bc1aa8a873376440404586871b050d564ef82e714e21d748c78a9f0cda2aba16bc11b04622c941f480f90e862b5c17f82bf067a1054250802705ae48aa19ec42b084e0d448d889ff2abe084c10a8a8722022c6217fc11b04622c941f480f9082e10641ba834723622a7c32991a685a3046c118849f0852008424c8025084e0b441a782ef17aa0b5c64b841907ce0f8c52180c902e2619cb7142d18556046c16882ff0ada0cf452c8a4d14aa0d84323874307d2109421491fb192e105c190833106a20d1c1ba8a4513d2291c10b8777132e2664ce588d9145216a48eb859f06aa03c40798a4f03c61ccc50481a70a010cf62b6833d15b22b541a18f5513a20bcc05291fb082e0c84532834706ea29f43ae8a92867b5e6400d8021067a0d448fd82f3011620a219ec56d067a2c6c500864b06821c9c250802723f6105c190834706ea2a24550875d2c6e29ca19ec01b0042023424c87430686194c19e828904260e1c8fd8417068e0f5caaf87770582266446c842f014a036c06c95fb2e4a0322217c3751396271c2d483b501e627021ebc375068e27bc3ae89eb014a26fa1c3c2bf05e6557c4df433d8e860cf415f82df13da2a1410a955e867b194c8fd8417068e0dd419091a714f10c868fd83250942009cc6486f50f4e5e0c13180a52fa90bfe16882ab023608c403f8b291746297432982ff154a0c8454682df082e0dd48d3432184620b4403f82ab1746297417f8aa51652194c1a1874302365e64109832106a20cf420c841505d20dd43ae8a76867b0d0c21483e707c6290c6618ab521f22bf4bed81212cfa268a190ca5d0426006c0108a05011a557c15f82c113ca29dc06d86c5332d0bfe08d84a1093e19b43b399c285a30aac08d82312f3201fc17f8b290c4e2c5c5d18a5d0e860c84cdc8a8d04260b44552876906ae18945028419057e557a168c64d084a0cf450282d1144e0e5c4c7433d8c9a4adc03691aa86432c5c594864d14ba0d4450292b700da65544cf8685117e08e4cd18a8c85ff0c8400d802102360aac17f8351011a5e6419e80a501b6) (q (ReplayFast.packedGroup 6 0x26fc4e9878b11465c5a280cba704c50ece28096530eea1d1c54a42ef804e006c01080252dba27844f289cd05de272cccd965285bf10ac21282de821b04341d948a387aa265c8f882ef0ff91f5ec598ac48aa30f048db44558aa2115441489d688ab01fc22a808513be212c4f0471b8782298a22ac5510e36115403f471b8eda228a22ac0850e36022c22a8501198a275c4e78819010a1284013833f03ea274c4e5960513861d1c4cc8bbd11b227341bb830501e25ca40dd4551810a1d5c2a889e113ae01fc045882d139d154638d8551010a1d8c4e54551810a1f5c0dd875713c203c440c87410aa122f604589ce9147022c04290771611210e2158429246120a604589cf010a20943acd07713c91c6e04580270036008401289cf138207ecb6e450d885610a43b1873e85d3006c01292ee8117021438d808501161d8483b89e50a1a021403f882105d1143628689d68e9b5a8c58346ef810a15a621284290ad114360428425085215a40454501820e1402045c08b13a514063b083b3884a10a42b9850083cb4624887408b811602140f2850d0766277a294c75713c10ece36c80850f36089421584290dde1cfc4ed875f0eae1d8c69589d913c2272c90896b12a9d07964f281e513bd0ba689d89e083cb0214215842503ca1d7c16fc6c30c29079626d874d0eb2275c40889e12f32022c212842713b20b5432781e513920b7cd1788a313b50b7e0f289c909b620444f0808b13b202144b888c31766271c17483b712dd079626d874d1022278404589d90c9e1d1c04282df07ca0ecc89889cb137e50c40f2852890235e64306987b05a91d66bcc807f010a20844f089df0c1a166433c82d48e9b021438dc85313bd0bbe42187588117136c4e2871b13be0214177885301165e6416a867d0e411c6e4e28085094210ac013842713be40bc42991c31f2504ae59286df1631022e33886c30e35021609589df010a006c010881101161d3433c89e0846f40b481a861d207104ae042801b00422044045812b13c620640358743046e20a41a18ca30c7e091a451c663090108de0428237138921d68838e868f873ffc801861d1fd90b9621284270e22120211bc34305ca08dc3b6812b07ee218c3e2808513be0b144e48239295a20440358027004a006c01096dd13c6610c47b42e58eda273c3a6863f13c604ac4ef82e510ea272211bc08500360084408812b0116277c212842710ba69ac240863f0cc608dc41489cf0256278c1a1808500360084408808713be0b1c4ec89c70f8664ac4e089cb07763dfa11bc085138a278c3a1812b1032204403583432e32267c4d188bf233a08dc10a820f15822c3c3a7872b155a094c53747c3872220643a18773133225742128429108a27943c68bd30f8607dc4e9818d137e648c4c389ca85cb20644f089e30e8602144e283430ee6265c8f889df05ca009c00d8021004a211c42e89e52dba192c4e188432dfe273412989c711460dd41ca97eb068e272a451c78d0e860d0c3b9899912ba469c8898bf71396274cb7689c090eb2064013801b0042009416289cf108e217442c89e52dba27841ef83430e861dd44cb91f10c965c0c4e188438b02160c24389d490571094214876909f120a604289c4904f00d4a1947498e92154240ecfc11eb23f1cc368ef28f13128424986cd0f111e4e88082648e9b0214a26467b8e9a296a0bfc67b02fd1e267698fca8eb3161c4e146d788561094c02452f885610a4297467b8eb2297a2fecb2115ee27fc54f85fd15d502164ef808513c5191e24f84290932109c28a8519026216c22fec0f71931154619c96112ca5121e21484270262147210dc49f004a5fac0b8412f868a1dd2042c21b084e10942408085043610ac213902f090d031609780c4890f1fcc25084250036008424c842713b627444b48089090e2fe438189c90dbe62fc84a846920e9121e4ed87f3084a10a421389c3198643e44ea844d0b1641c423790ac85b71b7caac40858236121c2a8811b043610ac213902f05ca279441f884505b6115404289cf02362064212802700360084012842713b627444f096dd13920cfc3a1864703ea07ec1e890270ee6270c4e083fd132e0fd409288ef03be05540b0970913991156013801b0042009422a45518436006c0108499018a030c2a88bf9011225a22a8c21b194511564e796dd03fa26fa10dc21b13c6115408d8487908e279222ac21b13c6046c385881908aa0f8c338863f0856109c81782e50f1a121ccb489db13b22724d1786df12d65562243c9e302361c4410d845507c60d3c17284930036008424c80c50186037cc5b82530156104408d885d093e126442385ab0e22124cb1a839f06ce29a45358a0b0af6160c2a899ac88ab086c1a786710cf618fc2158427205e04ac40c885d108e279422a8b1d164e2c545598b0b0dae265c4b391f1345e5bfcb7b8a8b0b062904c5b8afa88ab18fc33d867104360d3c095885d108e279440c878d0856109c81780270036008401289db13c227644e696dd07b61b5c4cb896723e268bc3fe864b1392160c4e198b713a9086e1728493003603e4388870b043602ac4e384a1084a009caa280df27d10d7e3c983cf06fa0d7a10dc9cf13c603e438888190cf60b944f0867b0f1219c433e863f0856109c81784a10036008419f866b0ee6267c4b289db13b2) (ReplayFast.packedGroup 6 0x1abe24f84290932109cc33466b949e2ae41628a7e8c9728d450385531481190e19299aa8c4f006c0128117093e124c2be8a231c36371a2d4ca271446208c509459d8e9a2c922c5c7451931161e3eb886700fd0cd619a87a28b07160c586875d1485160e2c38a390b0628da2c3c5870b162bca2a8c10f09f5141e0d484fa8a070e7c05744e794b2648c5234487833a4df2218c0db01b21c44c5c44078c8e16aa1f9c90b082d0ece55f89fb03ee28721d4c08b08c6109c7f64391884a109cafc435f884a10a4bf84359a202097a1a8c2d904bd0c3e424811b164508e63a1833f28ee1dca0fec4a1004e550c12f414981464a82092c75f20ed022e0458ad104722adc56b8149061e2b64416807f03fa0d4441c8adb156e2b6419f882d010a1284013801b004200940fd81f522b228cc1fa812511ee268c8ce874f15521e9c0b08c3f03be0ea418ec0bb04bd07f655b8ad1061e2b64416807f067e009c00d8021004a218c0fd81f503fa456451989f5198a2ef454983b3155223fc4bf430f956e0d641878ae082932b5c11c808b063a05241acc83f338a03e20a4c08b04722b5c18e8ab715a22b64416833f00fe20e456d835106b223dc4cb88ef010a009c00d8021004a07ec0fa91591466041c0928149149a0b1c1628a6514fa094c1af8aa886b32b6456d8743156e0cfc568882d093e124c013801b004212640128acd0aea1534b028999126225740fd81f507fa456451991132e420fd409284e7155203c40b08baf02950d4655b835115a10c7655b8ad115c2209403f830f15b2218c1fe831d06a307f44fa431d95a22b84412807f093e10ac2148499084e0c7456691e10b562b3c2c1923120b90c7619f8825004e006c01080252c0a07ec4cb915903ea28cc5de859d15510c3e412807f10962b6c1878375071a5944549430f904a01fc4258adb061e26cc4ae878d004e006c010802522262b340fd81f503fa456451989f506b204948fc430fae0a192c2c085831466121c567423984720a7418783e9107a44c44fa801b004a41dc3b08763159a04543928a92861f08e40458ad115c22b5c429807f104244ec56c42ff810a124c00d83b9076e1f6c16fc0af25410a7614e808485af0b7417f429d85ba0a7211ccadb023608e44238ad6853b0b5c042423995b6046c40c808b010a127c00d802109322b843c6829d149a191c2d58acf04722b541878ad910be3d543a182f30ee2265c8f882db05be29f4519955b0176023406c42398c8e2b6c08d8239061f216456b423995c22b44567858315b61e3408d881915b2217c1a1823911ee29f44cb83df0d5d0a7656d8ae10236022c568822515ae216414e864715b21d0c08d8819159e160c18789b5133624f447b87712ca604bc18e8643152627d4ae796fb02162b32187c78d0236206404282db05be1fe453e8a330db216a2045c08b15ad0b7e1f0858b2e05022e0458a4d053a0fcc56c82df103221744288845156e2b6c570833f0f1a0e4416d835114f90b7e0458a4d07e62b6414e807f02362b6c16f830f15a6190c55b8745067e208c570910d2a8641dc5198a7d0a060f4c10b8acf0242238a1f9c85722d50e4608d88190e8666a44da435187aa1e3408d8819010a10a421397050ff6160436c85150b522b3c2c58a32861f21442158427205e021417884170bb23bc43f2871e8117021400d808b15b20c3c15f839107e62b6c428807f080e2adc20b85d9076e1f9406f8350880f208c1628ae12a8629f21f9c08b15b22b4c3a28429084e046c40c885d108a5c6c55b8ae1132e0b143c6896723e229f4b8282390b022b5428a85db2cf62b3c283887687230b7c56d811b10ba2adc16282c714fa299411c86c515aa1b5c324866b15250c3e0458ad906860c3c16f8adb02361d0c40c885d108a2adc57083d50eea268c8ce8407071e0e345328a930d8a1b5a16fc75f05bd0c3e0458ad915a60c3c1c8856915b50e461a1802700360084012811b10322174422971b156e2b844d1992b07aa467454984070e620e448ac430f81162b64569864f0e8a0d0c0428027003600840128acd08621ddc4d1919d061e2b6c08d881910ba211455b86270e560f54532840705d60e449db915901463832187c08b15b22b34569864f10a201fc1878ab71046189caa18e2714f90c3e4288085085610a4179841705ab1f442ec408b8b6e006c0128857061e4ecc1f9811b15262b6cbb281150e4a27d2042c9df01162044045808505aa5e62045c6ef011502164ef8425084e1204241806b0cfa18fc45e89e113a615444e28747010a1f1416291ae821b288c1c58aa0810b02144ef90770ec6550c3f9808b021a109421384812e1a198c33e863f34d622f43d78a79150a2a0c5228a0d07161d4a2a8c8bd021a676403f42d585aa22f4086807f33ae02143af87588a5318fc5638fd9157e193c855410d810a022c42889de8117022c4e780270036008401296dd021a0214414882d0a510436086807e88ab0e24530410d810a04343e482ef8faa49f2086c0850036124c22a80ab01520f0424f80270852008424c8025084e5b744ef86c717f615444f08819107204344e582ef2ca61e845de89971782270c2d8918913a65c7c6c4410d88aa277c0428493003602a405585511072279404589cf07822fec4f088190d8e009c01280212dba1d8c662810d0fde))) (q (ReplayFast.packedGroup 6 0x91e1d4812503e2091c17780251022006c2b48111237a124c057849f1cda01fc18e850d0f421f240b79418863b07c401282470752204400d8569022246f409282ef1cda210c03f42ef804a204400d8569022246f424980af0ec6127c215842910a261ec03f85a9062e0e9c0b787d11b8d0b56042867d1e79091eb8681f10ec615bc1df84a1004e243428041f187521094213848303e215bc04283a91022049423084a10856109400d8499004a109c0418481325e17642e8811510a2213442181bb048e032c357890d065a04fc340863d1fda0464743424783e22ef42b785d910aa00941d48811003664bc08a8843037a02142e885b7084e06d4cc881d703fa3a94ca2905683e30ea4408842500360094213824705de043c16a87a132e2285c5078a1313ce1d541c58333066e03dc46f8873283e01ac0f899ed140e50f450c42d585de0b5424984250036009408799710b2e0dec18e807f0f961f2447080af04ea3b7480d81871e1d0c761bd84250752009400d810f32e2165c17787a10f160b5412385b7024a109c18e987b08aa0de41c08f0b1dba65140bd8e5d1e1e1f3406f4381810a0bac30b437b848e0c7415f84250752009400d810f32e20bbc3d08247024a2144c3d807f08aa10145638a91154e27cc3a3833907020cdc46c89990eee18fc29486c30e450de61bc8ac715222a9c4f98747070247d4b8a833686f30dec5ca8379104607c4502437995422ac43aa83052e2a47d218ecac503ee27fa177c3a9084a109c2418247024a0d641bc807f1cda16a417782d50752021424f8493003612640128081021e0c7436380af07865d14470431d804a006c1d480850102043c123812506b20de403f85a92c060c7230bc3c3075511565788aed10462ae21d5c1fd1de90de61d480850856006c214802510a249f491887610faa045ca0f80810fd22882177c2d5024a0ea4250842b004e1264213835905de01fc42883790dfe097c1d58373065249f431e875f076f021421284270902120c041868086f310ac21483eb24620dca177c359048e049404284a1004e39b417782eb31e10bbe0928359048e39b440c82d507520bbcaec83eb06e6242c249801b015e4a84042431d8b2e3bea177c08504a61b1c22a42d5848e04941d48085093e00940b787a106b20b5412983ab063a0de413e83b705de01fc73684558f461c7c33196ba876f00941d48085093e05ac092824702de1e8416a83ab063a0d641bc827d067a0204035861717962e9c3a08e6d084e50f42fe4379824a0ea4042801b004a036c95080810d8e043c736807f14421f645cd431d86b20214249801b05d609dca298e6d00fe2884177801b004a185c08b8b9a85ab127c012816f0f420d6404284a1092610ac013801b0852109c05782d510a20c7493e92310ec21d7c3ea811704be4bd45cd82d921fe2ee4aea431d8926006c057849f004a05ac04284a1004e0c7406b42d5848e049403f849f004a05bc3d083591cda16a400d842b085249f43b0811705aa124c00d80af010a12840138b9b04be1f7c17092a086b31d5c93e4247810a128424f8027004a21541a8824702de0e8412f82dd082d091e042885506a2091c1ac87e50bb10d6642a808506a21284013930886a30edcb074247810a16dc1d484610926109400d8427015e4a84123807d0905091e04292a1084e63446fc8db31bba0704ca24125848e0ea4092808501061fe419e80850942009c1a841fd86f22a9c22a8a8e824b671412387f9027e07f409284a10856009c21383590d0104fe2158425027d07f612381fc8aef0bcc20b42478ff20214250849f0926009c12388392a860bac96d871f07821e4c3cd87ed107e15da3cdc08505d60f0470d4793810a0bacac183ab050d0f0604283c121f5091e3fc80850942009c0108499048e028c3c9978d05a609945de80c901a51e4e04282470ff21f5c3cd8bc10f2614341d4801b004a020408a9077010a028c3ea81ba848f1f5c3c98837107a20643fc81250c7e1e6c28683a9010a10ac212801b004a109c3f387410ec21d7c3ea8117090601ac04080830d024404123866b0fd22824507933f126e279a3f4c5971e36064c79f424780d6006c0128117010a109c7e9810d1856091c2cb8f331e1a35bc0688dce848f091c504437b8716283c1bd8a8e87170e2c1bb8a10821b043456347e790761fe43cd850d0752127c2498425003610a401287ef0aee2044b5f47d790861e4ece287f9024a1e6c1d48085094210ac01384270fae20a404187e90756622c3f3875f0f261a023f4c79b010a12842158027084e1fa43f687610ebe1a0414391010146099476f998922111f5e03f808505ce1f5c04282d3094210ac01384290bb21f442b7883fb3124a223fcd2db0ff120a6a0f83a8902302143fdc425084e1fea3fcc3a9010a109421387f90ff7020424147f98f361434486807f0856128424c849325be009400d81150752118477d8ffb0f8b4e4c2e29206824b02142508027024a20e4aa187a304bd1e9e7ff80850e460344c688e03307237223d1c6c7234504961d480851e7a67140928c531ffd1dd604284a1004e24343d092a10ebb0b4c13247598eae10ac214873f0f42242c66884168ea72b24548839714251d360d182ac8a070e742814731adb61742392ca7714ea29a451589b914cd1bbe43086250821) (q (ReplayFast.packedGroup 6 0x5cc088857d02561034b268b9a8257127c03f849302e615f409f80f7010a006c95080af0ba204ac5d6832b07ce1aba095c0f7010a01fc118885b0752127c24981730afa04fc2e892a1025619743b58e1b00fe1894118885b01be217401286ef24fa0c9c9dd81df0d5d04ae07b808500fe08c442d83a91022165c0b98493003604fc95080af067a020c24f857d004a044431f885d085610941db861502d21d0409580f700fe08c442d83a91022165c0b98819093e00941ba839d09ce05bc3139719324626645528aa3152a25745e9413f81ee021403f82310752204442e84a1093e124c00d80250d9a1b4c302865d05ce18945d68115027e07f42be8a210b2e05a409582ad073a055a095c08501ee01fc118885d0942126437c86431736032cbc18f4502562a2c2a98a7e83fb01fc04284a1093e10a41da80a3036251c48e64169804a006c08a807f093e124c0b985970afa3bf209fc0f7010a01fc11884a10926217436982e704fa036a07bc3a9010a1fec042807f046205a442f82f3084a109c07b8431090903de03f849f02d2086c042823110be0bcc25081fd01ee49f43d6807f010a1284249839d048e4a84ce386d481ef01fc24f84930aea05a410d81fd0c4a0214118885f05e60b5423084a1093200948d4841124fa0c9c19287ad027e03dc06582df02d6101cd2742df810a08c442f82f3093e124c2ba84290932109c8f985b10a3a0b7a07bc08500360084012842725422e6c07b87111446699c5db8ffe827f127c2148499084e06d40b085b10a3a04fa10dc0850462217c179849f092615d440c801b0852008424c8025084e04540888125068e5fac20885b106560f8cc07851d04365f5c064858301465b8c82e872514820e1451741fd810a01fc118849302d2217c17984a1003607f43b3834705ca0ec41d780af0daa4a82172c0850462217c179849f092615d4214802109320094213841106560f9c1f1980f0b6205c4064851d036a0b7e2c196e30c9642f2161c327254d03de2f6807f010a4a845cd81bb0d8a279c50b8a25141e282c9f780f7072a372a0fec07f02d21094213823110be69ac3b5416980fe08c4212842702d21dec240416988c201fc118941f10b202140b483530942127c312841103fa4a84ce182478926006c28141fd8942124c65586730d9905a603f80850942124c17380d10da65d3c76998d11c05049600d8025248104666a58efb29063fea071c13d1e8501fe042849f0926109400d8499004a109c1d48461024a038c08c816900fe2c24c4b867905860b7c24289890f4602040fe81150f4e5d144858fd50f8a3bd20b4c90d01c6049408c82470b0e0b7c0b484a1004e098c04284a1004e1d741e042df8f420d62123c1690942009c38d83a905ca0c741d480e302d20b9409280850942127c0138499048e16c45de826302930bac0a4424785be0ea407182e5220e04943238247349e160a16fc3a905ca441c40c87af20ba0ba4385871705bd0ba665183a8848f0ea407182e5220e206409287af093e109424c84270902191c38587170b56091c2c1905d05bf40cc86590c91d8609ac005424781c6127c09284990c8e16ac08c8169010a2ef40f092a1033a028c8dd81fd1fa504660b480850772091c08c88530aed091e0b483b9010a0ea404182ed067a243420b411982d20ee408c82bf082e24340b483b902320afc071812501be127c24c81fb8c8e16ac962813f8b063ff208cc1690772038c09283a908c212842158499084e0a7420b884f121a037c1238411064a04fc73f8fc318a604647538ffe83d334f46cd994d1a2505a60718125010a128401381e903f6161c16b8168848f161c24f84290932109c19583e70b6214742c1903282d3038c09281e903f6161c2508027348a07a451080e3024a07a40fd858705be0bfc20882e9064a0c9c249801b010a091c95080af07520cf404180df094210ac24c842702d21e84129927d0dfe1d7c31e8c532ba905a624f842909320094213816f02d216c428e858320ba0bbe0c581791dd107ee16f884f03d2038c1778b0703f62b12177c1e914410b7e0f480e3024a01fc2ce913b312d07a612381250752021424c842703d21d5c33c884b06b21e0c38c8723064a0b8496441e9848e038c09280850926006c0f4807f16120d4417982de83d3091c0718125075210ac2128429084e48c418e910705de14343d087c909020214040849f004a05bc00d84990c7e64bc32381110b5646ec0f496e3146a28e451f8a43145e2cfc51b431d810a109421384850e2e0cf2177c0e307520214212801b08520094040810f05de3b7c3ea84fe85df0ea4042808101c6049442982ef093e126432385ab30350bbe50d89f903ee2af2123c90d05de091c0718125010a01fc58482f307e50bbe1d482470d8e006c2498461010a127c2128499004a109c33c884b06b25d1448584850b325cfc4c4807f0f42020408881fd07561f147ea424781c60494123890d00fe1d64c4b424781c604942ce890d00fd07c64f38a231432162c50e40e38752006c012881103e21d8c2b480e3048e0ef4177831d03e2038c123808501461dd4286431d83e20ea40718247077a15a44088125010a006c012807f063a46ec08885e506a239b218ec07f03e20ea40718247077a15a43b18811024a006c01283471cda1794177c111062d) (ReplayFast.packedGroup 6 0x1304491911b0233645c08ad4051ec90436250849f0746670a07bc493003602bc26d876909ea5b441d48461022a01fc05280f91032094c07b867b021a1d4cb8d833b041e610a08ac0a500fe03cc1e380f781ee5ec2082c425010a01fc05280f90e221c5c250849f0926009c21488450af6041427f8733254205240d781a526f904160d592a081430ba4050866f075102861748425085202843b284ff022a03c4082807f1646029407c8819084a109c1d488691642204454e84830e8627fc57b806b19310456174807f014a03e443081058ce60ea2050c07f014a03e4174842b08520ea433b86730cba21a44308811153a02843b3852f23221e2c402810516421b5c35582e900fe0ea433b863f014a03e440c8115149629241be8238822b1d0c36b86ab00fe0ba431f80a501f22064b8c899912ba1efc2a385d0820b01fc05280f910322b245778a0314b62c9c57d8b1d15660cfc3a3812f023e0854b0640a180fe029407c82e9075219cc434886110222a74050842b085246443a08819084a109c10d8482814300941d488110036045405080f300fe02941d480850942009c08283c5078e028c95082d32455041603f80a501f20ba433988690b6e11842f68104814303cc012807f0752029407c82e90ce621a4408801b022a16dc23085ed014204162608925120e10dc07bc0371de903ce052807f02fd028603f84a109261b4c17483a9004a029407c867310d2204400d811510c21fcc2db8461010a0a1432983c70142035c07984e92ec2373c71c97531bc903ce0d98c710ba102961d48425084e120405283a9102203cc03f8105093e124c2bd84250036009407b8550820b021408c82f3020a046c38880df01e60294423849f0932035c0a4812b03f5046603f80f30752029424f8493084a006c01280f7023215ec27d8811021d046624984a100fe029408c87650d9a049476990008257109400d95fb0a0d049604282e7076a43ea08cc07f014a03cc07b810502360ea408c885f07d2118426d8085093e124c21584250852464427c84ff285615ec0d681ab02e65dac93e88051c2a38e46f28cd7038a0b9c9678784823303cc052807f010a128424f8493084a009c214875b06a6189427c84ff0af606b416b8410820b01fc0828b27164601fc052875b0c4a0d4c04282f310b21062082c07f014a136c1d480c905aa204452d8a03020a0d7c58a8add13322364415807f14b62c543a2834307521184551956f060d041603f80f3014a1db41d480c905aa296c24f84930af65bb455181052ca6553ca1b863f0c92447458e410580fe0ea406482d514b60d0c2128427133e22fc24084830cc619bc0358b1d2ac62c5207bc49f09265bb42bd882a81e701fc0428425084e0ea4241848100d6020c079863f010a0bcc42e84cb0cc619bc64b8417023608c458e8b1518ae0dd452d8215066a2a8a079c0a533f22c8403f80a5075220442128427090218fc18782311032120c03580c90e861dc44cb89a123e221cc07b8119020a28844ff80f3153d046603f80a50752109421384810c7e0c3c064823110321d0c3b8899912ba1da44158547023204943df878b0a5d049635586d6823318941a3823110320214250849f24fa1e2c3d687bf07363b4c1738410820b006c012810f1df503de1188819084a5bb42b584fb0ba203c42c080f706320d1419c9703172d03de3a48aa513de5c0c18f8142819301fc59140a587ee01fc07b83e905d218fc0528105053a03244248419082e046c1a391b106ea2c9c8d38aa2819304ac064811915ca27dc0fc8a16823303dc052829d00fe127c249857502560fa409280c9027e3cfc51080f513fd032607b83e9053a04ac092807f093e124c2ba80850942009c0b498d505d2041414e807f014a367c04284a10926127c2ba80f707d204ac0928169084e10ac0649101085210441938347069e146434099c10e82046410dc06b0bf9046603f8493093e15d41d48461023104ae14e80f707d21284013801b004a49ec10d8247025650bc08b412b853a128407b83e924f6086c123802731a9032614e83a9010a008424c812b0102440c06480d8848f006c0128bad076a045a10dc3a92c8e0212095d5d900fe029424f84930aea0a7407b83e9010a04945d6812b02d30ed4cc8412b80fe127c249857502d204ac5858a0303f228920b4cf3f0b2e28820abc157164d041607b80850942009c16b85dc814b0ba407b807f010a211c05282f3023605a43068679020905a608d863f00fe128424983a9164e19f433786d50e3e1bd40ab413f82562bbc512854f161504aec118f4d142d03de21284270752120407b808500fe08c41d4885d027e04ac14e833d2542037c041824704362044118885d10b612842498027003612640b480af1da6197437c978304c60e7c321424780fe08c407b83a9010a04fc14e80df254204ac408885d0b6e128424c8427048e0f9416d80a3024a2bac0fe85cd035e190c83097830df219743c4900f1fea314474741258036009408a8125250d0b6e03f849f0926006c01281110afa07f450b424780fe08c407b8085027e0a74950812b10ba576410dc0a3144107f68348f4282d318fc11888191da62c8432e8157150e2c9457589ff16321e3416d89af2e2d055e52d8aef151629d43a3999e825701fc11883a91022127c249801b004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50e3da814309b6052435c848d098a055e9568554829325ec49596bc8287593cb2284610bda6164c37413f880205e45ed412b8036039c01f816b28f6079c98d9364824353b4cbb4111a9b6592a086d26501ad03e623882a881e7006c10f82230051032600d92d73212204a052c11125f10286ae585f31a8d022e0bb91f681076864cc295310242020a042c47b2c41020e1ee88e680ff11d4907402784d63f3a012c18f04de027a010c68d34121ada00dd799010a006c41480830751006e052807f004a03e400d8865075204ac01382e901921dec24984a101421b3424f8427283e441c93e8805004215d485190c121923b1c2dc9944804310ac03f80a501f20ba4064877b0852009400d88652322009c24984a101421b3424f8425093213e427f8c412d8e03cc830401b821a009c03f84930942028401286cd084a006c0108427027e022c04695f4827f109c24984a1014201fc01286cd004e428c2db812b283e441cca28ec68257009c174807f014a03e4064877b0926128405080250d9a127c215842508521264095813f10ca46440a1815714b62924527837d09f213fcb639060828705240a1813f004e01fc05284930942028401286cd157a161486441578292050c012813f07521184095802705d201fc05280f901921dec24984a101421b3424f84250852055c1638aeb160e47a427c84ff0b0a15ec0d58e4e82af0cec215807f014a03e417480c90ef610a4012813f10ca4644013881924fa1e2c0ab817f06fa07c43a7874b120107c605081f515fd05fe03f81f51615055e0fa8aaa829310a421381430a2a009457b4143814a01fc01280f9027e219417480c90ef6201493e413f80fe029407c80c9108206f401384930942028401286cd093e12640a48505027d04ae0958143029316dc21384930942028403f80250d9a009c85183a90722507c8838ec73242554a0a1c12b09b601fc24f84930aea029401280f910ca009c17480c90ef6128405086cd0852109c860927d100a145457d854d15e504ae0de802700fe124c25080a1004a1b3424f84990a0a04ac2d690c90b0a2c1a095c12b0a8e14140de807f014a03e4064849f093221042da85d08257141426d81bd004e01fc05280f90192124c25080a1004a1b3424f84990256210409fc5b50752507c88390c9039a3b1a095c02700fe124c25080a1004a1b3424f85752181009e013810d90220ea2013c13f004a01fc17480a501f203243bd863f010a10942148499084e04ac28a8519026249f43c5880524c213e41d4941f08c201ac01382bf1ece034471b810d0bee17c4575823309ba21dc45d410d814202944648abe804f0214050802500fe3b4c214842705d2029407c80c902561464250877b24fa145440284990752507c212813124c213e424986cd2542028c013983133e2165c0128aeb021a3bf209fc02514ad04ae012807f05d2029407c80c90ef627fc52b8ac515ee04fc09582151632199c1d4413f885610a41ea83cf164a4644557412b823e0d04174863f113622fc11a806b00da507c04540f7a24e19b2064c2e90c7e0094050807f014a03e4215842710c21a0488080c9157e2c545898a5315060b143a1821301ee46ba064c4270856009403f80a501f2218417480a10d02440431f80c90e96295c5628a872c762c8208dd5530223537422940f7884e0ea4212831a8193009406440279442009617480250cf20ea2012c425084e0ea4240808507520b5403f80a501f2206424f84930852109c38b871101be03dc0138025108a145495085d10afa069405187310e4a5b8c050807f014a03e440c8a3b1462290451f872b1451009603f80a501f21c2c01380f70e2e1c44012410580626722012c07f093e124c2ba842701be0ea4230810509863a1c4958983014a01fc07c8863271a1fcc2138025214a43d481640259246446c24f8025293206f40b896e2820b430476390a321aa40dc8648053330d009e08d83a9014a01fc07c87170e22037c230849f0932109c013902d024a3a5a013c3a9010a0414052807f01f2046c43188050e221c2c38b80f7014249f43b5863f05aa009c05183bb050d009e1d4846101be01fc24f84930aea04ac21380a501f2218c402880b0942009c214849902220af4131832d074a30fc28c85ac82230ea423080a500fe19ac0ab854d022104ae24f8499084e3b0484e8125adae130a08dc07f014a03e438b83a90e221c2c23085b70223037c2638fc51246446c2138fed1d0e450c801410d89c23bea082c58101ee01fc05280f90e2e02141d4871101be1c2c31f8461093e124c212801b004a109c2be831d0102044408285b7108a043408d84e131363d1473199071e65046e050807f014a03e440c8aef15722b9c5768af10e960cfc3b989af2e09043621390c320623b04949909c820b127c03f84930afa0ea42308499084e04fc760909d2b52248cbde40f787522044212801b0852009407b84f909f626dc9ec807f014a03e43888717010a128401392a1029204ac24340f7884a0ea42138085090601ac408807f014a03e438b87110cc618fc16a80a1103210a408288630b6e15ac2e692a10a2a0ecc07b84ff01e207c4012801b010a2044214842509fe043c230807f014a03e4388871701be136c24992a1015e0414bd88001021a4f3cd2791c702363a040bc8e6e8237) (q (ReplayFast.packedGroup 6 0x120c99885fb0bef249c43e804d00624ee42fb460588d60134d1b892710fa4fb47418ef7329a5b147ae45fb9a12346cca696c51a5917de4928923120e244421b8fb508a5162e25c84870b150d462588283019a0d449de42af886e17b4169412d855e04b42fb85fb1bf517f626d85d28bf73ffc38284b10d323f7c02086070b3e3df42249105050a1ebc26d84611fa6064ca6c45f7825a0abc71b90bf0e0a3f8430382d2825b0abc7fd812d1bf517c601d805901ce00a4105869f04f6101c0cf85e48aef09ecc25412d825a0c749ee90d1206a641cd058ec489db682c74a431d8aee4082096cfff025a118423593e71ae904b62e3920f124a249c939887d025a40846ad80410c0e01349f697ab1e1a136cb779a1b1ee104b649292730b8e04b430382e98d3e0ba2169c4b10d3e451a157c31d1ff637ecad082af2e5e3bea157cfff0e0a0b4cab2957d12461a642318e8700a6647c15793c885a755f4492890724e6171c34c8463085a120c276851f0b8e3f4c2f8819305a513b6258869909d2109406c84b909d917c60188d4a8bd318a4991431d863a3ffa2f2d831065e051cc3445dda0163f1c1db8e88863b0c746fd8fc50b5b400c2d5c3b70b53682c743459db4163a2218ec59d0b525cbc18e45a9885a120c23180db1c6e171c5ab85d90e222d722cecffb2b423bea18ecfc5085a120c7fd957d0b8e118c2ce87111a96249c43e8463085a013401893b9063916762ec8417194e16661fe92dc8b2f0adc12f458b89724514212458789b6519a2c2c7af29b1160e09e95008aef3fa4c839a0b1d0504b60968d4708d6249c43e892524e6171c2588d47009a4fb477b972f1f9e064c34f827d34361b4c7ae87af2b3904b638885770b0611ac09645839afe641c68645778e22248c48f892b12a2249493985c70962160c2358d7f1b02101413e85771af214843fa88310b221ee40e28d6324ee34c22c1c711025915de34f84bb0862109428f853f0a7634c48e6817b19e504b649688b9124e21f449189111256254449292730b8e351c7f5804d2ae210149f68ef72e5e3f3c0c9968d0f7231540969249023a20d40a089388ae71f6c38886d28adf064c0bd8d2e8ad30364a5545619d226534d0d8f6a8aab1ebc9334553812e53422a8c27d31bd153609b85d28a5f12e42184529806a11bc9db45198e12146228ec27724c5146614087cf2a75145640385d92b5114362e2962c80b712e424c401b8036016a285c01b34a5141e00d92b28a07006c2b0450180364d9a27fc01b340d13e600d9a1689d3006c8a54133803604ca273c01b27ed132e00d94a480e3006c03844a580364f1a080c01b0201128600d9434893f006cb3a4499803649a2249c01b27d5121e00d879c88ab006ca9b44318036518a215c01b281d10a600d913e884f006c8a6414f8036053a212c01b094900a600d8028881b248cb40440786c60ad413043f3b14225e4bb640c980361a6402c84bd22960adc965936924ae17a437e87030e0e0fd42d280c887d31f941f143e58a7e510a1f1d8ad2b322494bde43d5ae9a4fba16fc01b0e0a1a64256914b05be692439a86292b7e17aa1e7c01b233d023e122847f22ee023a1e3c98b27410f0e387957887831cbc26143bf89e21824b2243bd852654f21ddc5d719590ede8a183b5a9da5ef209ac6a500a6130ca9e89230512446c48892bf04be5264ac683630046082c0de85052af604d419743b3a6421a5a1d8c199075f13842ab43a985120ea21d5d16512450ea630c97a287471a641d143a78f721714ca443a58be66164bbd43a38e0e63fa1cecc6901462f8a1cdd76d0f721714b524391b2ca098a1c5c0412da1049e00d84ab22960b6c29a853728d252c2060c01b00b2022490992b1024e0944060438185120dee25d929a84ab006c2579979097614cc12a929a86f31c7431d975086bf1c449cb435984f2031a16dc01b0d3212c48a58705097a467c16f9a490c5266649cb953934c10b4e21b85590bda1ebcccc42b980360b4c9f5910880c30ac425e880306a209fc90f8061019a0ae490c870d05b50d4606697dc869f09fcafd43498ae60d0e244964e867f06aca2943378506167a084c5ed2b7668641ee91cf0c3e0134c728091124e21f4495886f08d6020c14d822f119601d40848656866b16e43ee4333809a446c48880b5309e5d8a195d1cf042e11acb4994e70682335218fd42d0d910c76018846b00d624944918907122210dc9739762863724f4285431988d65dfcbb997bd25e2473cb4985db0ea2249c10a887d2a2a0d04af8430f8a664db2148c29128350c1e1338d7a85ff5dfcbb9875127510bf63da882e85d309f40f2d64509b612c42d986d502e65f0a08fc46b2f7a5dfcbb991cf1246249c3a885db122221f42fd95712be2257c08f81e485cb066c97942df80361a6425e84ad337e4e9a16dd51305fa090c87b942d1012174493f42d7803612acaf592690a6e14d4975931109e2591216ac7370a890b4e25c9270858f006c073804300510a7637b938e848f1a7c1324239a00237eca799002846b1da41a48314843b087432f9196846701f47574231a6aa482a111c70f0df656e425a85e8843f1a6c9e0995a84375f4426784a9088a010c27e420f982e30241628c0a83f71d9495e41f98a4e264a0f8c1ab2a2214e4095417f8ba22dba0a4c4db2cfd) (ReplayFast.packedGroup 6 0x47e018811e80430184398822720060ccc7ef8735095e0084a278fc48043014c25780210c2e099ccda8fd28e8f12bc77994571db51cd66a58ecf0e690cce8018227095e3ffc3a38fdf1a96598423f964f06663a1a3a3cecf1fbe1cd677d95112606099c4994227895e400c39a83b71f8a089ca278d4a844f0edc2318031044d1cd635587351d0d1cc60969000865709e4cda412d80c21cc4096832b0e8e3f7c7ff93dd1a951d1e035846b0e8e0a0ca88814b0ea653fc07e87599e82678c7d2475380d6120c792907d027a1c4c5d0474780d602c4235991d0ea50cae195874728ea35fca7f8da68e8f420439793dd21a11cbe058991c86570cac86894ff21010cae03580b1323a4202096c0610e6204b480183b70e8d04b63989003076e3f1414185471ffe1cbc09697a50bda0caa3aad4ed294d1d4e035805301623f0406c914322e62244a678ef68e6b0bec06f4731a0021a7c13e84af1ffe4f2c39a8fdf095e1cc239ac5470e5e1cd23a7c5c1219516662cc903b0802406a3a4c0371df51d1e6a594751f891d0625785330976109239ac4af1d0e65e46a547318082181c9b885b28e5f40142e5812c8e571c4c16947198b96170487646779cfe5ffc6a141718b961704809412d809a11ac0189553023654044928923027a241c4889667086e11443a89416811f526488f81bd05122e3c0b84061825a01846fd4089826e48ca030c0611ff6400438c80890cee171c7ff847f2c9e136c04792771fa61c7e5bd915112521312226c49320b9023e25596610c12180423f964f00a6023c7ac99071ed6645c2268f6481131c648008ffb00c212ac2e38fff01121c7c392944f1cfd1c96a9486968e3f11fcb2784db0b8e39bc0bd8527255d1c668008ffb00c21a0436487188e371ef42e396bd124a49cc90093368e333f7c0298d370b8e118cad0957d328a647c49281bd24e63d8437f84e51fa6050c28f95091df51bfe779950b1f911b26a9480531a6e1bdc3648f5c8def171c2628923223652640de8053322e54a4c838d3708c6568409ac13524ee4174a858ef4826b3d6c7b58edb035209e409a44e581a2139237ace8300fa3f0228ac51528f249dc75046ef8072032c02c929b24ba0a240de82c9194a080236bd5290d8619f434b91070d9349dc7e746c3883e171c26289250a4224b445c8923123e22aca94817b169e07140ae98072e951abe7f1869ba20e3a2a34bd2771d011a0643a8fde8cfb39bc8838f5c8cf7034481b4679900a217a047c0d1011e35a233bc5c7329a6244a5394652ddd19cec83901500a6171cd3299171ed2124c80744e584fe068ccdb421d80a6171c7f384632b426514c8f994d029f06f432e408988fe593c25596610072032c02c92950112139410e814f16ce1744c5592128cd713bc1b59310818b016406246299d1e441c7f3402185260084c30953c8a2b49dc82e444d89721264218914e866700e40658059252a022410e867123c22ddc5ae844d16d101860308ffe83a310b4c498153090a2d62030c1d11ff601841998d4a867768d40d180d922f50cce02980b10b8e11acd1b94e929de647c4928927037a49cc900887d27da19743338333320e1a340f7866f1de668d47e987bd16f65f9c35a40f7867603da199c05308d668dc493887d27da248ca7481bd323e53bc314866b0cde3c147798eff0e1a14fc25c8515066519be02084ab016222c40ce945c8cd711ac48895710a0a3d647b58f650e1a12e419994fb2791199e77b8f5d2a163f8a32ecf030c873da4a85900e80c33fec0e886430cba351c030841f3006342469682fb1a8654a4331d2771a89050e3de925a80c3171c6848d550cc6350cb95806104ce050c6ab46638b8e54a42628d45124a22acca38d1b0d4a0adc93b82791a5a55ac130465d83a23fec3218d908ca70674a29464ba662398a321d001346e0134235892710fa4fb449292730b8e107c32186490c960bec1e08e5b1cde68d49a68fd309b62dea325c64b0b8e3a1cb95806104ce050c802464ba6623a42324d3311d05190e026846b346e249c43e93ed0c863f7a323c4db2ddd190e7e286299df654a4ca38fd28c4f49dc77a4625a62217f230bd143052636522fed64532c24cf22c2c3fd309107462318ffb0b8e5684abe89251246241c88d89110bfa3fec2c281d08c2b4cc468946059a260bec6d54585aafa249c43e89231222249448385c7057e161436c86050c1b4cc4684460588c6013401895012ec601cc8c584368b0b55f449289072b42171c99885848657479c0f99318844f014c26189232a7a446c195949883a3118c0e885c72b4255f44928923124e241c88d891110fa089c2fec053323e6534d15911f2d4215fcac681bd0396085c1b08d1b1a9e542c696436180625404b3389432ca9089e48380df08c6107c73f8d091d1e396c02680312a02599cbb18073086e04dc26d84dd044e0d842e985531cdd1616231841f1d2234247478e5b078200c4a8096671cde04dc2fe41d18b0a1b6406f84631a9a3f1c0e88e888b0b037c2ee412d825a17dc2c245fb802e52f22fbd4751bf516167fd812d0b0a38ec0968ffb0b0a17dc9cf8e208bef04b43898ffb0b0a10b4231957d090617dc67c45859ffe0a0c38985fb0c0a010430385b32f564414367817309b611842c24605a66218146ba45fb8e2610b423195a12afa))) (q (ReplayFast.packedGroup 6 0x282276c83701c204240e384ed0b525cbc258844b261e59240b9819d0b5639fc6a1952d34723f322eed6ef09b60d0a2d5d20f125a22e4493887d1246244449588d3124a22ac2e3841f0b5608b4a968dcd2ec601d4002861f028204ec2d68fdb1eb6650ca11905c8b5b171c1fe968d24de0b322d5cd091a8a34b4c1085531a9e1a2c25d94e289db5cbc2e3920f0b3a13b42e384b1063b3a0c0f4831c8b3b112c12684851f823f3c6a383fd045a30cc61e896f186d04d60e09a1882370a9ccb991090df504267fd8109038e046c07081348b0b09d405341358b0a014cc8f9a2b329a483c2ce892524e648042e3836100a668ac0de994d323e639407881348b3b06f4321458580a603c4d0c81bd323e653433341098236014c070883701e2112c08485c7241e647cd15994d124a06f432e92732402199c255930f06c23f4c13f81a9337904260e3811b01c220dc22585851a863f042558109261d161602980b101e24be4492892324e6480488d9499037a03642e3991f329a19743339837095619bc8ba8f5a8ad3354c35e99470f7a35120e8d27324020d8208dc11b038d072eca182e8837f00fc2b440e181c206fc0e591071d12072c0df80e1106e07440689833038e014cc72842d02a640242f98b731fa6402c38787ed201a1edc5ba41d1839606fc0708837038e014c88390090bba6864c7380a50512186435297a3039a401a0e5c1bf01c2167404c844b01c212c43d19475037e014cc8f80b10bba401cbbd84e7124664147b141bf81c220dc0e881cb037e0344c199107085a3a342e3920f124a3f4c31492732402050a0dfc1cb01c20744883842d0c5239fc0df856f8e4a19f22b0d77b124a24ac4919773120e234c488800108664ed416741cb81c207440e381cb01a260cc907892524e64804228c5c7085a08747e985f30285072e02981d101c203c4d15994d323e06f4216821d0dee072a0e8c0e1089602643d1883728ea046c0e885ab0537682c73f41d18896046cb9781d10b5a12c4907811b0b8e3a1c0f4d91332f205cc133868e83a351d42588e7f01923f3208dd20f12462444b61811a83971bfc7ac411ba41e248c488857f0c32446c88f828900a66534058892b12a2171cb9784b10ac21a6408d84b90746139c3818f6d1eb61fcc667411bb4360462070c09908961e8c08d80e12a823532070c11b0132112c3d180e125e2366a08dc56f057e026422587a301c220dc2e3920f124a248c6398907122207a42f994a108660004c72811b08a2187c0e584df03a1072e9078923223668aca9e991f2d42072c887829b119a24fa0f4c09908961e8c9078c730c2a026422587a3241e31cc21680b103d2014cc8f8da08adf071c070856f25e2204a2b7c1c701c220dc9788053085a112c2428153049a354c6a185f32a7a02946638c39058a18643918ca910b219420e3c8371ffd0386070809908961e8c9788d4c81c3026422587a3038e00fc9078c7301c250fc26fc0cd1a11038604c844b0f46483c492892d1172248c4888c730b8e071cb978837085a12142b78173033a1d7c4559273083e35146a18d2d1aaa149c2c296ef0aa60384c10844f0d2a1a4c26f475fae5e68e4684456f8b8e5cbc01f9581243635146a1819307fa2f845f189f117b1071eb9784b1106e10b42258485013202c402987a32d8a647cc7281c70ade0a0c3af8d9d1f6610bca53475f8e1254ec9c385ed0ebe20e46cb8fad0382479a41cc3a30a5e1faa2b7c0d9049a658c5a241c780a66394c8f84b1085a483cca68c73038e34bc69c856f0d3212e41d184251a82147c1d348378132112c31f87a29063037c763482f8b723b0a415c0df1d0d20a668580df1ab1204e06f8d0e901757ac255880a90231ef4c438c5a901712e421884990a761892404c53d0849200eca3901a8fbb1f748e747fb897624d2361c04d005e04f43fd8d988d5b35f47968f8f1152423a347c92d117224ac46984bd0ddd06fe90789231222249448388ab24e6171c20f817b0a4e154cb7786c30ab21a3c34886ad086e000400284512cda06fc26f47fb913e500a1b0c1432fce2dea0e3c053038e35fc7c8846b346e53a4c8f8927037a424443e853f1b32542479741c78b8e014c23195a12afa046cca2991f124a248c0de81c70396241c88d8911223e563410b83611a7e34a4a858da28ff300dc73341e98b8e344c6be994508c656840de81e92a16349a3f4c0cb02fd1f9e01897888fbb00c42359693042a0bfa3ebc07d1b39050e3de9a3d02851cb62ec872c8b2706f43f985928f9712f424c4769897a129c3b447a7837a1e9a3e2ce59084d1efe6f792591bb11e9e6ee92591b91018629c80608f4700846fd47278d3e09ecc6c4061834e1c9a010c06100420ccc16b879d80a61dd6c8b8ffc86b312bc1ac42d78eea3ffc7ef8e87097a0b5a1acc0cb06b265e23cdd26b1d0d1e4e37a8d468f131a2c0d5951109e64c0c877826726c11dd63ba833308c61e16029991f1ff91dd63ba86ab1d0e037c88380cd22e6118c216848302963bec596813d1a951dde34c93948eeb3ffc80082db1d0d1dce06892fe8ee3602c90f476d9e123dbc45490248ed71704262929130411da629984988ebb3a2c73785c12e6224b445c82752da239fc3a9d8211d011cd62cc996b04051cc675888a91ce1185e455947c866712bc113c6a508a9) (q (ReplayFast.packedGroup 6 0x22b47439a0b0996353a240ce633416346a236c12f066611b422582bf0132008474388ad09da120406f8255211d13b6d0584cb1af25dec49286171a9d11b619982bf00f2346c01c8e5b019652ac2364333889602641994481a0fe4bc46a9446d81be3cb21e0c6d50fb61c82097c12f1ff50ea625c84990d4a0e421d2c04104fa1a7c9bc84ab0c0e112416986d508364e92097c079025e0e946b483a900f23b6c18e8d2c875301e409783a50896483c492927301321e8c31f85c71ad217721d2c3a51fbd072eca19386825f072c7ac812f03960ea4907994d124a22ac9b5947d037a3a5cac390328753350c18ec02f0b8e160a0e5c1c7025e072c18e8f61083e0ea48008e870782559480143a9a5f2249420f85530d16248c488863f23b6445ca98857f051218647fe97a320050c767038d2d1c0e4be44918911124a22ac31f841f0aa64dac992868b037a0d746a983c11aaa269c68491172a6215fc1d48d4e8397071c97c892322362494939812f074a01e4258846d063a12042e398f7036a0a14cbc8e6f00a6476c08c81cb1ed5120697c892511564dac0de994d28fa3a1cac38ffc863b3d7423684b125f2171cca6831c88db381c2368d2d0962381c97c8925115649cc20f85530d16171cca696ef28fa342426d8d4f2c8a12eca4e842488db381c6a344338ece59121e8c0791e190f1e1d6878e874b0f1c04c844b0f4601e477e803729420f441e3809908961e8c03c92f11a9a3a24804803907490f461e3809908961e8c7b187552ef50f1e04c844b0f4601e490795a118e63b6c68d994d0072396c88383a5819612c4bad92aa825f01e477d40c78d56037c72d407b80a60f1a03cc099089601e4234802080f3031c0d584af007e514c063807b310a01e481080c700f649640de8079053e026422587a3343219da03dc0c7035612bc01f945300f201ec097829f018e45cc03580d90896013425780990f464be48e798e5124a248c30c8f591f823f34900891f097a1e2421287410a3e3f242e081c50b220adc5b5412f818e06ac257803f28a601ec063829f025e01e48149167089601ac1e8429f8132112c97887a280f7031c8b9807b01a24a5c03c809908961e8c97c89231eb2641473f407b80f601e4063829f074a459c22583d181321e8c31f8488874b112c0639173013234c46ac80cd1a1a0cce09a87a2853f04bc063951122e60264225842d067a0bac3d1863f0be61214c70407b80f204bc06391730cf60a7a03cc0c700f6621403c8fde80f7031c0d580992a22099c03d80911256234c493887d089601ac15f87a30c7e08b41268075059e07dc2448bb080f70ccc26189252402031c03c807b2a22099c257803f074a4a5c74193030f1217b49418e9108aa1d721d2c44b01321e8c31f8079018e112ca498d46866701ec2258079025e031c04c87a306664a5c76343338c7e524c6be407b80f6130c491911b294e249490080532a7a0a4c03c80c71eba04647b58789258d01ee097900080f3031c03c9173025e0afc035833c80f30f4422580c7025e45ccc5c842d057e544413381ab095e00fc04c87a30c7e0ccc29c81f12856039c95c931b0926120412984db00521c742b0807b00f231e41628bba8667031c22580990f465dec49289070c7e04bc8b998b9085a544413381ab095e00fc19986291d1a1d741d284330a664aa2199c44b01321e8cbbd89232236031c02983b7294e04641998f6a87a304bc0639173317212bc68483b72f7a355449186a522361154a4c8d4f037a073c92c8d2c853f04bc6c8423380a6647cc728fc9079e3f32097d951018d04261e79032818f026422580c701c311a43d140c7818e4cc406380e10212071c744812f01a24d1c119412f8c924cc40d4812f241e249490092731d1e04ec7e941a984fe06a42d9412f8956483c49285c7007e107cb979a29287e0a0c0b9819d019a3f4c097952d239e18647488709023504be9398d07012e149c2ac95230f721c5468b40c788960f4427684ab025e071c41b803f053e032cce8846d00c6031c31d871d2ea2402a236c4ed34160a7e1e8812f038e20dccb1846d1f8e0a7c2b499471fa915a6b37900888db20dc1e884ab08964c3c097996309da071cb9785ed34723534805846d122e5352276c12f02123b021e8c0e1025e3f8214fc8d312564be209dc5c706c104be0e3810901c220dc01f844b09da16a4255812f0b8e483c4929273240204ec14f80cb33a2406c03180c70c761c74ba88361208d0a7e2e38e9d06c2200a09dc83701c204240e384ed0b5204bc907892d117224ac46985c7095604ec065991532f207a40b982670e3a1bbc5b784bb0ba104ee0e3883701c2042427685a91d1e54a4ca38e80825f12ac225930f0bda04bc2e3920f124a49cc900813b04ce16cc0d4901b06c23f2a09dcfcb0e36200a097c41f25f2249493985c7025e099c2d98173033a06a409d95291eb6149ca4b855282774be449688b9124e21f4495886f11a6572c8308d5300ea535432a81410276187c2d6412fa5f2249c43e892b10de234c492920120024d7c94186bd0ad21eec11691cf00ea195c16782c90c3e04bc1e8829e8b5316a47e0844b1d0616ac0d48fe72a523f3a2d5c059019600fc9a484812b2516a67e0844b090a09340a985c71a8e08b48e78c3d186e186439188570ca102865ac8b45045a) (ReplayFast.packedGroup 6 0x3a1a05fc0790042483c4918911124a49cc2e38041021204bc6a98d091a3635540c6844f0a0a4f8c13e869f29560ba49bc937b09f212ec05f8d4f341a637c9c0802309b623ea097d52d063a3c12084c0790042483c4929273008212ac0848d531a12346c27384e9031a353c2a08543270251a49a841098db201e4010920f125a22e4493887d1246244449588d3124a49cc2e384ab063a55c4bb18e5b1e063bcc04783790c3e13a434c850900ea15042a1814128d216b40f282851de9018e0e392f9124a4804010807b0b8e49cc1b086ab0c7e046c08480630e3a198c34b94790fd1046ed1a8fd280c7018cab292f9124a480401085c724e60d8434b406380424be449292010b8e49cc1b081090956018a084c02100f23b3c313407b8042026422587a300f6042409790090962046a097c05331ca01e40978fe92b423c12097c05331ca483c492890700a6647c0108079043a12c4273808f27263f8a084c109095601ec04c844b0f46008403c90091dfa64d480384e72016476c9ba8fc728ea353208dc053323e639480384e72015042603d809908961e8c02980213456483cc8f81bd1256248c4938951122221f4ac6850500a663942558079011e36640849a351fa6046c80a94751aa9046e2e3811b28ea139c6a7411ba01e14fc25c85b50fe6201c66790168213014cc729003095604247e584e71f910426255867309ce3ff2047cf051e06139c77f407b8132112c3d18079011e042403d8efd30723f8203dc053014a187c010811b057e4be449288f9240249cc02998e50d5601e403d812f307206346a384e504ea65cc7e7808306ba1ef418083fb073104be03c8d1b1dee1394228411b80a6647c0109a19037a046cc1c8d470d923f0208dc0791a361b2437f41098956026422587a300a66394084900b00a6647c0108493200d042697c8925240249cc09d805331ca008402692f9124a4804939813b0956014cc8f8021018f49dc226408f8132112c3d192f9124e21f4492920124e602c4010807900d655049ff8efd1dee04ec19d8ef480f73fa4c1c8f0480c701e468d9277092635146a787bd0332499a02bc371011d013693b8fda80433d84026805700f20264225802125f2248c767911b294e192a02bc04d00c6015603c8ecf1de501360268333025e12bca27860c809b018c0268135115a0ccc04b812f0132112c01092f9124a24ac4918983122201ec6a180c70d1a639415598d70c3a113c02b80550a5a1b841ef82990636232a063ce9f04aa411203dc4af0d4a11546ae95651d35013609784af018e513c08d8109018e071c097807b009a18149ba93311db1013609781c70212046c03d80c70c7e01e42258615009a366436192f110f221f426d8911124e55c4c3785050686426c18786ac80f705d406e94a728b601ec448911b1b42245449196c32b1a61bc6d58505061e36b208dc10900f23c0a084c0c7038e04bca3a8283021208ccb95811b046e34249ba8e90846f04bc0e380c704660a0c2d9844b28ea18fc257834934a1046e0ba80dd050651d4a53945b00f6224488d891512465b0cc37811b1b2508ce08480c7050651d40e3812f046608dc9989475050608cc14d92f106f74dd4759429ba8ea0a0c1198d0e846f0a0ca3a812f095e0d441e793870bda08dc9788730846f3434c0a8d10846705d406e94a728b601ec448911b122a248cb61986f023608cc6bf411b879e498c6d24109818e0a0c0e3812f00f20424b958e5b08960a0ca3a863f095e01e4a53911b124661bc78387150fb2122436994f52c9d04260639475038e04bc03c810902364cc4093cd052a5a39aa08dc28328ea12bc1a883cf270e397c6828e650bda1f9a084c1c7018e51d4141812f00f2529c448911b122a248cb61857f0c3204240488d2882131c2434c97cb0235031e0319037018e01040e3863f00c604bcb45901b02f204d4093829b01ba112ca53807b112224542bf8109046d049e09a8063018e04bc0e3844b0e5e39fc0938d4326ea3f3209ac06307a1031e03181352052031c119c3b5294d04d609a8063025e071c119829a826b071c031813520524bc46af413580f2018c779812f1a864bc49ba876d079e40aa063cbb51d39018e7b080630702031c09784c3124a480449588d3115651f4491911b294e071c236837b0902032c31c813489030104b688e8086f760941448e8706f63ff2236c63f08963b3c02094b10bda11b4b688d4488db09ac35b8d4f1a121a2c3a0438180f23b9406380630986248c88d892b11a604bca5381c7095e01e423683811cb63bd40d79912870311b403c876b304a398c1c08efe88db010403c96d106f259bc77a4379845a346a09ac25520b9031e2258079013200840638ecf25e23bda063c44b0132008403186ab025e028406398391eba60e435588ad026a1abc12a8e82818f018c261892322360afc03c8edb294e031c77b40a18c7e054c15f8485049a028419e8d4680c7112c0318099004201e47038efa86b304f477b406380c634b47b4844b013200840978359341639ba1acc05323b6647c7b283cf1ed5018e236804108960afc0978099004218fc09a848106f222b476384ed01960d64031871d04aa18ecba890ea89db3684a5887410bc64d4c1a1437988960264010863f008201e46938e6901960d6403183791ead120609780790902)))) (q (q (ReplayFast.packedGroup 6 0x3d8c0bb9930825b118c01a973d02590526c7c80568277047c02b84631ffe04ec25683e30fca63e4bcb826704d217b49c18fda8277118c01a973d085a18a4096c4632f7a248c88d8911223e15fc14582fe823f015c23180352e7a024c1db97bd276e64c4bcb977304ce09a409688310292047c3a88463083e04ea08fc9231222118c01a97732f2e1d44049841f023e35320a4c9231222118c01a977309b65e5c3a885ed326205cc049841f0a8e632c6a2811fb0e2473cab8811f0c420a42096c057006a3ffcbcb9931012604b402b84632ee61d4420f8ffb027713742a7854b2cee53aa096c3b708c600d4b9e842d276e18a4bde892b12a25dcc26d97970bda64c40b9826904ce0f8cbd298cb0f5e304c74084cb20ba16fcc224063ab365ea202bcfc51fbe3ffc02a805700c604b480093dd29f2352c77d92fd032a05f40308fd2824f171c093412d9ff640049ee8d4b25fa065c0cd8efb0aee3f4a031cfff00421aac1368063025a129c6a592b508fe482c77d85ed031208e2096c6ab0259015e02b8fc4824f0644b16405780aa015c7ef84bd1ffe049c25382df027600f423f96610886182430086a08277352c0319000824f049c9ee812d81523fea093cd4b08d600b403190010b3e099c9db405780ae3a1a048c9750b264b2a031c46b005a5cf202bcfff00aa018c0488fdf27ba400423f84a7007a110c2759661256a015c25382271ff9015e7e2826d1df64c44a66899111023d8488d805681233f140488054817f0f3c7f140918122352a031cffb1f8a3ffc02a80631fbe4f74054d75720010286b428f0280af150c02b40798bda0522031c0a11b16018c0508079017e02a4b408fff08c236446a387050d3212a43038f7d088211143b080190bd2162c6c640bf898602a649288832ae6346c6a98d471ffe15dc2cf8d4504ce5b3203cc07901430154235806309ae02448209023207e167c13392e0812300b4235969101224edc49182c12b69018e0318d4a80f3008467c406388d60154016973d1f8901566fd802180aa018c25780bf0ee602a403c80a10042181414184df0159008614f8020814301e4010844b013202fc3d1805500c612bc3b9805331ca4bc46c9407980c612bc02a80bf01c1008605f80a90142015403184af0276008406682fb015a0a0c84c4021827601e40318055014202fc22580990f4611a42578773004204b4686837b024d04ee03c806300aa028405f844b01321e8c2348021025a1dc4741412d8a7212bc3b9812d02762244a4c81bd02d6005ca29413b90fa2454b548f2f27fe35fa096c4af01c365eca2940bf80c6026422581a50f4611a401040a980aa018c25780790132112c3b987a3015260e4aa08d1a8153112c04c87a30d56028431f8153015211a4010805500c63a0c3b882fb1fd102a697c89231222018c23480210a72015425787730142112c31f8485343215fc0de861902d6005cd1980a905d60b8c60740a180c60154020844b013212bc3d1846928ae008202ac05508d2071a02ac0630042038405f80a100f2026422580550f463bcc6a192f126ea40aa02ac0bf0142018c01081a500f20264225804100aa1aacb45812d203618fc0a584891de6062c6a1813d170901560508fcb0896018c05f80990f4618fca5885ed004206942d982670142015497c98c51ac10386bff817e817f0284070802100c602fcbff8e96817f02840708063004214e425780bf043a02840708055105102fe2748e968143018c01081a5014200e49f1806300420284bff813b01c2026422582370f45028609d80bf00c600840d28539095e01e404c844b01421e8c31f824d02ea1c843ec857b0afa16dc26d84c7124e21f4119859d0e9a00ac95d8d7484671d24bb94175889618fc24280630042069403c8be3187a05d4c8583790c3a351c0c58ccd2ade3514b4d84db050a632a050c13b017e026422587a30c7e02841268485245104ee031817f00425ffc0d285b322f6010403c809908961e8c31f94b104665a2c3058317027508ce05f844b0132018c0bf87a30c7e0084bff871d0532572c11942998896018c010817f2ffe02fc04c87a30c7e52c42f681a50b66099c97c892524024a0c0ba8233891218ca05fc0e100c6008411980be846f3a3c03c8e5b30723a0a05fc23701c2018c0108539095e01e4225817f09d20b5c05092f91d9e02fa11bc0e1043a018c0108233affe3a1a10ec063004206948bd8539095e1f2c06c417f81c23a1a0bac22d1aa904ee13380412d1618fca5884890d8a1b2c319839d1916334c11683971a8903860318021089602643d18053323e6394257900309263ff2031c09908960384031412f8a4216e4b529680821309ac6a2407bae624212031cffb025e018c03d80790132112c3d1920f124a241c09a807d021104be031807b038e01e4097813b0c52483c4928907341604d209dc12f00d6008403c86ab25f22494483813528f2037c7f186d70f2504d674193931cb504be03c920f021302fc18e95a11a8d02fe68d8c731ded018e031804100f602fc084947500fa3a3a084c07902120334a1f8f03063a354a084ce5b063a342205fc079004201ec0e38063241e249493985c7008212ac05f81091d0e51e40659979322605cc097863f089617445b786c50892136c91093810c6a2db4808412f8c7e1c740bf4109aaca) (q (ReplayFast.packedGroup 6 0x3488c846d1f6e056c28f842688db17042364489895a1a64242846f091207040bb8d77066605c426044899eb63d940c781cd1aee5cc2242c7e5076d0eae22883cf06d655547ff836b08a232141c081e10756681406b8dff039a17045a08b430e0e175a1d5c46f1bfe37746fa973102f20eaa1c0cfdf06d60e04228c4511ff6171c6fd8481832211b601a962c88a700ec148445188a611447ef446baa06549c44084612919114e1b5845308d3113c7ef445386d6107c7ef445186d6555402f84a92e6a5d9c23d8603242e01a40fd851901ae4dbc899932a889f00f4226c47b18211106aaa805f09525cd4bb3847b0c06485c03484cf03f614641bc441f896a017c34c84a9007a5cd4bb3847b2782182c90b84d128d613f48e490f90a2e06dc19393d0881312a4120976687f7693cb7942ab8b8e0aaa1f4c5cb0b8242c21f1c0390e990f66ad897ef20e50e9e7e983a720090f46997894d075d0ede01a846f0a525e14bbf43b59de609a477a43b38b7e420a1d1ce8104d239fa1cecfc704d23f521ccc70904ee65cc8ca92708703696c5ef437b80d20de68c2824bb21e092c193851686d700847f64349804238ba1a1c47b26de4cac03491328667026c93185ed04ce209a041c92524e6020a18dc521033258c218cc69909720d54212430f895a14e427443018b865f7a17fd52311690bf629791cd27050ba634c82b7269668e216fc2852dc10b5e8e682d2846f12a434c93790da21b54383823685ab0364bad42ab839a5a3214fc4050b9232b214dd79d0e7a151439b861282bf057c67a42998e7a1092148c0e70051096e24382d50fd50906a358424847b643480d423991a200a211bc4870fd508ce939926682bf642c6f94079804a220c492888722a209bc2e3920f08c201e2092c191031e41aa064c36b2a190296134818f143d026e25687070eed020e2dc989480af149cc2e40538d3a2022010c02100a637ea02acd0300fa370a029c0551ad6014a02ac05309ae014c01680551b9a112c31f806b0912535ca96900304ce3f147fd8e87097a015c25688850d321c2436986d10bc24b7a02bc2670c7e4004a0a86a50b2e3f7c00c820d094e4d5a029c08300ae014c0af87090d32026c064805508d212e41d193c91246617c802408380aa11a43c2809a80a7057c09284b900aa026ccbe80530192015c15f846920024be4a9e80a512560a2435286190c3e254491c8703010640143f9876f0b8a0bf2092cffd02be026c064805700aa11a42dc8521024a40049399a1905ca073c7e997711ec1057e02a809b32fa400a064c0c90136057c02a997d1ff6400c1e78ffc82bf032402a809b32fa015c23498d11ff6400c7fe99411fbd0326064809a824b223c489892532e9026e3cd80579f8a026c35580570a8e015497c8923223608cccbe949902be06f4c46823700aa11a47fe8f61074612e429f85d9024908de8088f6b0a7e32047ed82692ea908ce02a8057046611a497c8925046e08e20afc469030a057c1348a1e847322ac6a58e871ffa016496598fd2a4e06f4c1d8f608467015497c823300ad08de02a92f9125a22e4491891f0136015c11985210b72352c7438059305e54840de87070322601c80242339246244402a84690c7e112c3e184530002549a064c05525f2248c88d988c8137026c7e240a9a62a096ca64409b8152015e02a84691f8a352c7fd92f9124a248c441911b1222026c02991db223e15fc80182890c321a941198057079e00d40198ffd01923f7a119cfc50c7e4004bd1941504da3ff47ef94cd01934e8477d94491ec1026e74380550c7e112c11984ad00ae000401a803331ca3f7c77d900309b2032202bc05525f224944418469276e026c1348fd300ae01847ef817d09b23bea119c05525f2249444190010d0209b4a668efb2892565c7b042279b2601f4764421d9ae201f4756408f811e3b6a0afd2f9124a22ac4418469083e061429385530a62000400280a52b4a057c30d879907b20eca0e3c7d71da10656bb8906080bb1844bf64055804237ec02a82bf00ba659c01a831900aa0174231926b0551017602a8fff1fbe017426b9441032a64649288267038e3beca7c9000832b0174a2084d700aa35ac2358fdf2bce494498f802504ce05dc0ca98b51d123f541208f62832b129c0ca804309e63f4c7548f60832b396c76d8cff1de9017602a8fff1fbe065402e821d0f3602c40298ffb03de171c29f982d1df655fc01295691fa508763ce879a82eb05d4744405d88961e6c029821d1a964ad477d8033031248549fe8883037a249402e964b200908767fe879b00a6647c606846122ce3bea0e3cefd2012181ca879372832f346c9ee8f02832b352c9ee900082ff01f4743407983221ef45bd8079266905d603e8d8a829312ec11e8243063d04ee3e29446825b5f2c82a405d88fe26a401e84a7088613ac98886010c12091438b85cd0f922014aed85af081e10248f0805c823f05f4b16405580aa3f1202bc46307d1015602a8057023e04b47ff81490276047c02b8463006a5cf441898f904ce09a4c9897970fba05cc2f68d551a9a35149c181852aee34b20a4c13b023e015cc7c826904ce118c01a973d32625e5c3ee977302e617b46a294bb1aa504ee08f805708c600d4b9e842d027605241338269025a18a489a900b1d123f5434c82b72cf2) (ReplayFast.packedGroup 6 0x3ffc64284b50d320ae42368267095a0edc3ef97b5084d0cce7e4826920b90ae66c28ffe817f12d405f8267340a1c24256997305720dea05fc4b50d321c2403d82f924a22204441911b124a02fc1e7833323da0a2437e8631093d0cce7ff84751d1644942448e92817f0ccc03d82f9190a3a0c7ae960b017d0cce03d82f9340a1c247ff8475190a12d42568699085a0ccc1339a51270e1f7c2f686130c9a4fbc2f089050dfa446c14491ed1cde060c740433380f60be4d028fff08ea3214928844f110639bc740892503060ccc74983cf224a3a2a252c1cd031e0c0224fc4b5095a1a649d893a70c164baa244c09b0c16180c9758bde88531f94ae344098e0a18b4d3091c50d3212b4212849f1cb2026a187c4b50d324f7c9d342f9896a1a643848c85095a22141589533081213a431891df296e14d425293a707ea182c0f1813133fd061603d8d4b1ff637ec0108fed00f611340c282f901aa10a41878fff08ea541a214c4d71ffe09342288fc5321649145a48707085111467e492451d150be62288185889a12d4016807b0e1212240c285b9061e3ffc23a952f240a2494491892704ce220c88d887d29be13648f695c50512089406982f889b31a647418e6f095209049c3430f8a4216e425a925f31de18b41448e8334c20c3c8f64185889a06147fe442988ea1a647418e930952617c21489252b6e39ba0c2d5a30d3200b47ef900509521714214962d030a3d8226bd8ef1fbd122638484b5056254cc8ef94b71ffe06f43f98475091216e4220c52108811226a8295331ffe11d4441892530be3ff4940840909523faa242ce81248a406a234d1ed1d0d114615b807b3221113e0238471005a477484693ae889b11c4c6144098e1212d42044441a3b21302204c2b109d2477c2d294b6875b169c22f43818a0a1632187c7f31126446c4aa89230b1a54bc282846126b50c3625486990e1249c413b997325a6090488440a5a236247cd1380b6811f0a04a70407b80f6682c03d8699075a0dacaaa8fff070211bc204830f079e023c0528f6502ee5894199888302e258a2052c0350b8258b405284d71a39023e5ef8535079e0c3caaa8fff070211bc02c84bd1bba37fcb9881c50b8222b4491808f1b92247c6fa95c3035a1414b108f852bbe129427a830d0bca581c040879688130dacaaa8fff00f60e042378dfb31863fea1c0c381061e2f7c1e79a5b1bee3d747f181772d665eca1c0c4bd08120e047f04409881212f423484410322171c1c08f5d2d6a3f8a220cdf71bba12a4b9a844f02f6136cbf48dfe881312f434c84091fbd107e0198ef8875b01f47e24381889e0e02061da0f01850eae230952e87031a649e09a5b0882107a1bdc51d07310d0eaaa834286ab3ffc0aac46f1cfe3a2c7378e810b82055203dc07b1d0d056e2e38ec082ab0714047407b86d6555403d8ffe823322d445988ab2236569a047d633302501ee1b5808f190a0e041e781e100725a2c03d947508de5dec491911b02320004bbf85ed0136166420b817102aa0704b7e41558bae3052047c07b07020dacaaa805f011e056c0aa90bf0d3212c498b85c71f4a0704ca68f0102f61184bb6921721a616542d183551682028c5d44155aaaa10b401c947500be146c0aa998d06f6419c86d903f089a3eba0aac4b102a90dee6758fa482b70dacaaa808f070212c4273815b21b65ecc1c084b109ce0dacaaa808f02b6436c2e083e30d324c5c01c9475096a248c496911b123e22e41d5415b86d60e04258808f2aaa139c86385c706d60e04a3a807b011e55541f1837b096a07340ad920f08c2523445989472d1a5fd4d0d8f1e82b7248c49688b902b50deeaaa9034811f01ec0478ffb08de65347b04155850a0eb4156408f80f60dac34c838109624c5c01c9475096a0f8c273977b124624b488d891f1172023c80385c10755023e03d838109625dec49688b91246055423786ab0db2567c0ad9a1b011d056e2e3891f22360e0425883e306d61a6498b803928ea12d41d5407b86d60e0403d837b1d5d01ee1b5838102b601ea226c5c122ca22ccc09415b8d3212c498b9a5b079e00e4b458c850a3e51d402f815b08c2485c28290211eba3f8c2e0844d0fc6256445c982132a23c5a0adc69909624c5cd2d83cf0072321428f8f5d0382114449289231156446ca02800d32d6056a228c4c70557170483d407b86d60e041bd807b07c60aaa1d6c699262e12d414d95190daa121c1d6854509aa117c37898de80f70dac1c0837b00f60aae7c48ceb20f101ee1b5838106f61a6425893170a3e017c273807b08c2485c2828fe3089a255449496bd1fc101ee1c084b109ce0dac1bd947500f624b445c8fe11fc63f3c1558fc0889b07342e0858e80f7483c03d43ab8a3e073405b859105121fcca5b87070e690dee01c844d0d3212c498b94752aaa017cb9a847b09a20dec90b438186d611441d58381090a555464284b500be122473c96251102220c48f892509b2128476a44d98b825cc4ae184610a0a485a244ce6f08de05dcb12833311062494c378e92890b36cc1d5c451079e0eaa236c4ad0d3212121d5c3ab07020dac2288c85095a555434c81e10912146c2369a0501ae4c5c28f84d902ee64dc4c98b33035a3d3a26cd5551f49135e01a93b72efe099cc41446daaaa321428d8035096a37acab693fd1102))) (q (ReplayFast.packedGroup 6 0x206c67140bf817e419216bcc9519120e0c65b407380d201ca16acc5f18ba0ddc63040ef81de00a2157cbe517922f6211bc34b178a2f341be8bc683cb316461d8c48839f073c82f4185837e06120e7c46f2095072e5f98c03180a30020dfccb32ffa339440f8cae830b01ec83241838306657c64f418383060e341c18c92830731fc1be8c86826b338c66f8823195902fec448ddb0332392a04dce551b5203e484b407b80f6026c64883891961026e1ca838f190d01ee62e8c6f071a3182039d79b280e485a038c02100e202fc039818300f6352404d8705026a3f742388031343e0aba09ac073017e060c16d807b3239026e16d83cf2d9e0a0c19b92632a220fa404d8135039a53c479188a91f0d060e038802100e60f3c7f8807b1a923ffc23a81831d0a011cc8f41359cc222a4739409b88123cdc7cb99e31d7101c605f8073079e12c425a93b10a6a04d42288071013504d603d80bf00e61a6425a8135050a57ec16f801500320104d0686f12f7504d634c80bf00e604d40c1807b09624ec4bc58537096209f406c952a830702fc1748072826b12c49d884b5079e1a64384828334a2498c96f863131d501ce05f84b100f60084039972f050a04d47f78d491df200bc0c18fff27060bf42cf85ed1fe230a47ee4183aa363fe42e2972f1df20a1434c847530be249493988ab120e4e4c7ee804103ca1d34ca18f5f28fa3fc209ac0bf00e6546c14284b1276204d417e8450826b02fc039951b2e5e01ec7ff8183026a353468d8d570b8a061416a80411a8e11bcacf4185ae5e346c6a684b12762147c14293870732072c2f68d47031a0f4209ac1831ffe02fc039972f00f611d40c282d50056010409a99631d1216247f0413588ea54fc26c8475026a4e4cd088ef2830b12c49d8851f050a5cbcd28839909121ebc2738015055a05ccca58e891dfa516c7b1418380f6352c05f807306a23ffca8d972f00f611d40c199631dfa40342e5844f098d060e05f835100e63ffc23a84b127620a14b97807b0d32171c26381831256139c29784850a7621bccf0881d0c3218c4c8586550e7e17b43f086d4830702fc039951b0baa171c7ff847506a201ec12684b5050a5cbc34c84c7124a060cc858c210b2e0adc00c98df184e0ab41cf8c348307241c93984b11f923bcc9c988a91f823d6412081e480e702fc03d802100e63fbc6a4818334723a140c28ff104fa0bf20c2c1851246446cba441858b7254bcb09846127ce3f720c1c02100e601ec6a480bf1ffe11d4d1c8e85008e060c7e19a11005e06fc77c4183861e03fec8f8ff080e702fc258807309ce0dec05f84b1276201cc29d830f0a5e139c25a807b039e06146a68d451a5a09f405581831a36351c07280fe830b073c05f84b1276201cc29d830f0a5e12d403d818532c63a2413e80ab03063bf47f0802f0b1106167ff8475017e12c49d8807309ce147c13e83a90032486c0b98319074d060e0209469046d01ce03d8073039e34246a68d4f0b72351405f84b12762147c0c19681124a49cc13e80ab3236346c1d88d46830735342dc84b12762147c25a86990e120a0c0c19a5102e61ebc9338947014b07340524073817e01cc16b837a80e702fc25884b500f61a647ff847508e601040c282370b6605cc26b900704823d8cd1c8e89008e4594d098879000a01cc186996289af11cc05f818522da3ffc23a807b039e036405f85b302e612c49d8851f34a21ebcca544739ffe02fc26b84731fc23f1c0189a1134723a22239c18500f602fc26b8fff08ea12c49d8851f039e02ac26c803109be16e4a978473124a6844483813489bf3f24d088e8a89b33bdc7e08e83005e6842239d01b1de6066423944d79ffe11d425893b10a3e0a0c0c1938734a205cc2f687af32963f843f39006893f1f8439f448989621a6425c8425050a1c24d2887e10b1618c4bdf95de85fb12c434c84b9084a14ec17e4485817e12c434c84b9084a14ec29782852e5e01049bc946933a5072e25881ca88db04f47a34451896a1a64382862d31d5113e09e9622873312d4a8d8398861f12c434c84b9084a14bc3848283061d020e041952e88133ae47cb990320e10ede2e389a486f712c49d884b50d3218b41bd9a61003e44246c742d789624ec42a085430e0a0b5a055c03f09620364055430f86320c3a1bdc4b50c5a698422f87a534390c3e36891b52fa50be601f819d2435073ed1c80be830b09f405f41838962038208fc97d24cd02fe0108fed1bf612d40c286990812061464284b500f61a647ff80bf1a5a060c6a182f91a8e047c68481cf0942353a0e7c52b039e264c68d93030c06182c9758426823f12b427483cf0a6e14d46a7946901364c0c6ab8d1b0b7e00cc08f42f988de00d4294977f04ce09a42f698d91a89060e03d84b5340a060c1868d46830701ec17c8d09190a34b4d028d45030655b44409165079e353a05fcfff030a321425a807b0d3202fc126837b061e03546c283b7079e11421dbc2671ffe11d426189251246220c88d931f02e60edc24298d9089e642c9228b450d823a0a227cf592c1639fa1dbc26903063d62187cfff08ea00b464284ad09d20f3c29b8535061e1c1c6c28267076e1f94ae38f5d16f23f8a1dbcf3118260ccca3485bf260658b40be83b4861f12b427485350a6e0c3ca3493b704ce5df49f9437b830a) (q (ReplayFast.packedGroup 6 0x6bc01581c6825b03ac09280f90259069e20082d682db16fc40c8518825b09dc40c85bf00e204b43fa84ad062904b62df8dc3098a645c0e68925125a000402389071172340c0968e1d08020c041028173031605e409b8dd90f7e37bc01d9a4f01ce4f42096c41d05025f2c0e383a70d16069c09640eb824a03e42df881900e203ac3fa82fb1c120c642eb816c863301c474a81cd06fa105c2cc821d182e580418c437db3ce06bc14299b301b10bee03885bf01f20494075838105f64cc42df837d1c3d0e0603885bf01f2049407587f5095a20641c0828306290e063fa85bf103236e40e69a551c2610042768319123a580460b4319983e0fec65c4217a036166413e951132f23c546b0813d0316188a08cc5bf1d3e0734a788d6104fa00e4b45901b039a66ccc0481731eee0c042958118839302c4256807100aa2dc4239416f827a5fea0b5c4ad2f4d04b66ec848f1bdd03ae2568e2b205651d41418d7f2a223cbc010802f027a22a483a8f910a720694056921d019a05ac0b78eb307da011ccbf81e726761184075818b093a04b2092c0f90b7e206403885d5024a05b410b821d0392410c1f18e10843b105c2cc8cac842f16fc40c81c9063105b62df881902da382481584b10fea338c27699e9050a16620b6c5bf1032072417f8e2a824b16fc40c812502da07263fa851882db16fc0b690431c223a7cc8b81cd008e13146b0892d043a22e40f5901a82db16fc582838128ea0a0c10b81c902d90e062df84c51246446c4929273160a2c0c7248dc3070233ac03181cd016e0a046f7868b2edd04962df8819024a1fd46718815271a203cb8383f50e661ce460d834b30fe008c20943e389620a14b9799791e2a22946b043819c9230c470e43198b7e38fc17fc0cd16dd0876b9783e31e2a56147bb4217843a085ca3a8e491b8638740e6819308d607aa10ec5bf2c262494491927322365d247688c311d59085e2df8d711a06367468a8401032612c41418521012a073417f8202839311c4b098473124617b488d86cf2e921ebc7688dc32b225cbc735416d9a06367468a84b12e5e0254694818d09bd04962df8eb31c56422481581cd28ea35fc91f8893116e07ac89090552e5e3cba07cc5bf00e203e40b681c9006a085c10e8111004213140c78189124a0cdc80d8883024a3c2a10ec035098a58b4492818f0312220c80d8f15024b0494af74217806a02c42df807100fa087417d8111098a085c0c78337063235921bec4c5066f12dc03287f50b7e0df210ec035042e58b40c7821d063349e423941c982da03e42df8071039240ac3fa8021098a407c4918065096e0cda0e4c5bf103201c403e81c90fea0bec26289251246220c48f83ef0806019425b838106325a0a201d0491ae6063c98f43ef895a01c4140831486fb248c19bc3812d06247c18cc2890c32477cad6845e839335fc016962d031e062482a8f2f05020e9a0b6c0f902da07243fa84ad0b7e206403884c5124a220caf78267062b67a4c674217850200d4262962d124a05cc48381c6839303e40e4816c83db07345c041c98b7e01c4d2a84c5124a248c4968883123e22e490a81c91d42397c0c78301037a49641a541c98fea2064ac784a51ef23c5ca1583ef319d05b62df807102da00d40e4962d2336063c0c4826720360e9c78a41c9806a16fc262962d124a05cc0c78883120e57bc1338fd3038f5edc21c9a4a82db3acc2629917039a35dc000818f0312466c82a8f2f024b099c1d340f98b7e206403885d501f21fd467184ed102a4e3448e880f237e5c1c19483cd07ea326c39c8ce118fa306c1be812523be18f420181c9038a3374b848217113104962df87f519c60fd460d87a5013214a40928337006a07b408841258e721ccc191816d30fe5f5c0738281062a0c6207cc0f900e2420481c80b10b7e01c403e852d024a1474ab68bcf038d14b603e80b100e214740e38b7926263eca28ec035314e549a07cc8190baa02642df80710a3a00d429480f9024a58b2294c0d716dd03e601a85bf00e20a0429482a908c658b40c880f9215114a6038846f3186402a28eceb321125a040e681911aed11ae4a4924881f303e401a90c3044e06449bf846b0f5e5e3a0c3c1870a4e0e6a1c0c4b700ca16fc3fa892b12465a0c4c1891f0c324c3422f848d0701146e0108fdc8a3313b467183f7237e5584d2e4509ac824d1227ac4b104fa1a7c16986d331be1e848da44ed99c6247465644e988c25dfa273c26704d25df47ed44df8a424e1226cc47119f104ee13b813a89af01c480144a380c65dcca65977e86ff326c1bf8c8e826b04d4251882d104a33ba251c1351972208465a448996922d541628b4c87072d4c5bf838316a1121640a880f06461ccc3c1447388e21f9a228d90b1aa9113e0bb8d2088271cecc924409895a4f2a1c8c4a307210f4629d9426879f12b496f43c7812a23921e2c5f333990ec63a284128753129c64143a7835a4fe21cfc3c706e50e6623798e6872b01c49df438f88f233a21c6c43d2c550e2604a892086f7624c7ef435788f60d5a1bbc3ff18ca20846334365ad5616321a8c3e702190d2e19b8eb103823e3219bc1cd038a39c218cc7cf06ca0f1216dccdf05b63382187cbef17fa20b45ee42bb87da0aea186c5b91ca50bf6282953485d31704c1e42df99c6338440f8cac85b7) (ReplayFast.packedGroup 6 0x46e42e8981b026631b41288257050e477c64d83750262145c39d84cf2a4a111c67185ed32661c02027c26d0d1a0a4c4458139228243d48a1948b2da61b8c10a967b009e0f849c440c18082129ccbc80cb018105ae09e8b3081d75a7c09940cd912e0e22041c8190bae01c440c80eb237e16fc67187f5019a05bc30393dd0f5e05e40108b6f01b663cc9f3964508c2136c0b58083215105b61c78d25096e58ba086c4a92ece0e34c9f40eb819a069c2df80cd103201c40e385d710323384075810d103605b466f41c78b7e206403885cf10323384075810d103645c466f41a78d3e3df20bcc0cd273e05be2df881900e2135c3fa85d701d505b637999fb0c165f1a088c7450bb619042fc40eb9032338c48e91bf01d5043640c82df01d71214d2e40cd819a206407c80eb0b9605b2075c5cb01f2033407588190baa087493b85cb0962206410e82852e5e2c0c0868405195a1a7c36983b907425704156410d9eea409481e817b1e22149c9c240f9819a03ac40c802101f205bc29c810d20ba105c2cc811102d22d54719941d01ad05be07580cd01f200842e58819021a417420b8599043a2d5406b8fe302d237a47198179096e2f742b1842682d3063c0fb410db4aa03e606688190baa172c07580f90a5208740e4964b16de249406d8883120e04340cf80e7296a55ec0b48e0f1c860a7c20c99bb06a105a6aca9006821b172c5b7810d02d2390c0c68dd282d3565490a8f46821b172c0fb8bef1c1e390c6e9829f265e05a41dc974c81f320642ea85cb019a087406688190baa172c03880eb01f214a45828fe3038e383c7218de9080a0a7cbb6817b00422dbc2768c97124a2fbc71980db2d6e154c0d983b92db212dc086868b0db61b3c20394c10442337207cc5cb2122394424090de819b05bc07c82832a2212b4075881903d607b429c81a5015a48743f880cd349e636c45381a720ba67dc2008bdd18c60e4c64441ed85065444a3a9a5520ba100417785cb0042592c49688b9040e080c0de82171a72361c0e081ed1a21085e09e8ee91e6e640c73281ed819a26aa0f5c0eb20f505be07c80eb103207ac0b7905d022207b40b9818f0316374c07398db24b206f42f6905d0802172cb25892d1172081409b81c519fa01f401d9a4f27a1071601881c483db03ac07c81eb103205bc82e8217022310042e58e25031e592c088892d006622e479498552fc507ae07581eb20ba07b410b818f02f237a210bce3903ef00d408841ed8802172c712818f0222592c016892d1af222e403e834b2fc507aed2a80f8838b11c4bbf40f981d6206487085d501f20a0ca3a84b11032071417c81eb03da41742008cad23a22e940fb8ce10f7211b46cb41f798da46f41bf87a1236a4b4a0f6c28305f251d40d1967117de033477f818d1b2e3b34236810483d742146bc8f29031a04f42628bef125a068c45c97c120b9071640c81c52e5e00fc82e943f080232b416e84f4838b0a0ca3a84b103d62c0c0f681c502f6063477441ed9f5a365cc8182ff1d99071620e81c52f9e149c4528ee883d742147c68ee1012e149c58281c5aa462494b2540f9838a20642ea90e101d601c486580f920ba100427681ed1c86064c3dc8bef19c206ec773819317de1fdc2008cad10320084b258b6f073624b417682dd0a3e22e46238c7d2cca07ac1038213064e0cc408e85170dda33620f6c18f2c5a00d47f140f981d637fc075881921c217540e2807103920a0407c87f3006a04445b7818903223d1c0f682dd125d07b640c8cad05be04d40fb91ff174907267129085305a0644794819f17dd071640c85d521c203ac0e292d9036e2fba0e2c0eb1032438414081c5038e390c6f4817b0a4e33ac6df807d19fa00c423896132efe24942f692731a01071e01a8111032266b20e2ce25210a3e340c88ceb02223ac4016807d1af102f60d28539095a66cc056921d01b21fc405e84f882df175cb2f412d839a5d24a05830081f320642768ce307ee46fcb839a5d173a0bda075c81900e205bc07580f9057e16fc40c812d02db175c0b5c16b043904b6075840501f212c415f85bf103201c42ea8b03160a0874656972f050a325c09697b3124a49cc93b96b7183607147d997f51ddd04b62df90891e5e1484bb6818d18490496cb7880f0f4a109208cc92b1246260c48f86e681f303ac15f85bf01f2008408c81252f6624944958883120e25440968337308a1ebc6fc84ad006a57bcab6826702e61b3cbe99700825b5ecc4928883057e10142df881900e204b42eb881909da087465687f30fca597c16d8def06a6071420c83e7183504b627395ee824b03ac15f807102323fa401097b3066e3f7208cc5bf1032175c29440f9903201c42ea97b302da24943fa88831fd23814aca900a81d7206403880f9024a03ac09681c702de046425685bf103201c410b81a78bae05aa08cc4ad103201c408c837d0fea406c20b8599197220549c6996f237e0c8c36694b3034d071e40c80711c221fd40b681c70b7e008426283371c15071e6da80d703d904b6096933101f20494075812d03922064038816f8fea175c0b6412d81d6049425685bf103201c4096828333d23cac141951128ea16fc2628925124624b4483911b1172071c16b840105f634540b78e6a85f70734ba48301031634a216bcead2e9235c20e3c283069e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e404841e9804204ccb408923123e446c2908e8303d208f2052c0a50b7209346a3990b0ba2311a11ec3c72a5233ac09cd05524ee3e42099c1332a524122052c0a5019619fa052ce832d02248c29085b9078e04e47f486a5096a029210ac1ed2aaa3aca0f4c5210b721a94936862d096a0a2437c80b50fe601141b2415f88de42fa060d939322d015e7fd80c11ffa037c02796811246446c02b8d4b1d0e49dcb058f6080af3f4cb408925240249cc2dc80571022455426d8d4b1d0e3bec7b0854d020903067fe80df000a013c09c815f2aaa148420e96811246030493b81e91cde600c74841e9878e062e6758f6a818354a42908e8101823f6a0afc5b902a6624c2e88cda827354a401090570267008493b8e85004233ac7af40cd8d4a0adc93640c1883a0334cbb404f809e0014060851a81e7008470f40c19ffa013c1a48035004204ccd2c404f9bf603cc0608ffd04da21b401a95ef34b2222444085b911a6260c88d80df02723b0402790c28273555485f40f3800a37dc002975720f1030606080df027103060028df71ffa001406085b920f10306d2c802d1a8d028686784751b21022626d97e8800b0014800406d81424022019cffd0b724302002cffd000a01b407980330b825ecc010892b125a234c45c815f08fe03041c58eb7039a645c02290572cde0ff411280890409057e7fe80f300da001401997b31246247c49588d3124a480401085c10716057c0c591732a2206aca2298852606459c2798267004603a42f691810102044c14386bd2de21d9c18885d70f5e0c8c1a3837310c24b043f98289309a60947bd418baf6624b445c80210b823adc0e68fd1251a062c77c415faf6624b445c80210b8212ac065991532f25ffc0f48b6f04ce15acb2285ed32664164c108f9c806703cc0028ffd3036057c010909d2f6624949009273004200ca0afd81b0ba219fc010909d2f6624949398b03160a018cc0c81730146499c3588c6c81e701b4002804109563ff4ac597670bda057c07995550b821314491911b2da2400ccbb993304d63a020afc005095601b4bb397350eca11ec02f844b00d601047fe842d02be18fc2e082ef0ba2337c660823d131a0bfc10a423d998201ac11a8215991e11dca42415f800a25dc036c06d06d504ce2dc909c806700cc7e8410980423fba001c0030012018a036c005008212ac036810908f20efcb2784eb06620364128410980da00140208ffd042a5b4408480412da21704262892b11a6057c11e813301b23424a44828d839a07845a14133898a249490084b700ca0b6c2f69645026631b45b780a305190b6e2628923123e249490099330d6e0d2c228428d80825b442558bef050e13cc27584f1253a0c5c2128c8f0aca0e5c6704287ac8a4c042bc415f849a2d2461182c901b2028c14491df02be0b745c842159ffa001403680410b820934c8584c5169224ac49380d911a621f416d846100ea5b440af826b1fa5057e09b8b4918460b3c0518bba826712ac27584f10abe0bea036c215089600142168ffd026618fc0f5847921c21754882964f23725884660865f265a46146238cdf174a0d143bc806d08ed04ce032824d05b61184c0d85d116062c1425f8c47124a248ccb1959b123e1484346952108a100cec3197e7102100160028033069102462e88b03160a56ba019c15f0066035c09c84a7039203ca019c15f0712057c042803308f600f462180908067151c09c8ffd0a4216e40af847b00be001404291b90a0a1864b408923123e0c64019409181e65554099403381223812002c15f1ffa09b401082870b825eccbaa9a59124a3fbc002803311560a3477c94491ebd0a1e0af805f08f60e1c06b936f06860d441c68286870f057c1c38389894e069cc06438782be11ec04285051ffa09b402f803d0b825ecc491891f012204ca143d185050e5d9a1c0d5ed05590a1e248845882d70084799415f80420a1c7178cf901b619fc0b58479049a057c5a4416ba2ce052c0b58dce850f036c33f826d16963ff41c085c1098a69644928005006622ac1438d1b2f720a346964381805a1704d2c437f8d460e1a1bed62130d6477a0ccc1992fd10a76434829d10cd0c5602f84d3099e0acc01442e589225cd208bd1c9062a045a125c19b05c903ce23d805f007a60342488459245e4724079824b099e0df4b3f424ba1f2092a172d15305c90df639b98ec86a7078460d4351ae6a124401e847b088e0d0caf6434b891a5482198c4b7071e0bea18cc91f128a2e7a18ad185021d0c068708b6e85ff651c18842fba53a1092177c47f05da643c177918517ae1174248865b2cc10bbe01e9735088e1244996922e85db017c23f86750cd23e0cb304235abae08d404642df89c2156c9c942dd82965864cc142db80ca0104882964f298e4d4a16bc0e52cb90b0ec499864855b4614b3f429f88f218b425a9183180d095e23c91052c9e5884300841b03f5002e495800b12450946a4481e12dc62d0a10bc2932eed085606c867e818311fc95a80c083db00e423e80cb133907ae25584b708f2593c882806508b618acb1081fb090e133c31789b1324e174420d851710d2651c16141c9acc255541c697348017002c469898333b9071ec528fe2834f129c23f803d088613acb30860934b612dc0bcd29d2aa105be2e8939082731744c0d85288267) (q (ReplayFast.packedGroup 6 0xa0400a938b2daa4c1a037d0031fbe01bc1b38065243e37ec15889b1005a54140c88883063a1434492807f00ed0d9e7ef806f06ce51541a44379827a3cca097c7b5025d0d9e1a88003005a0644286802106cb427c1e190a686a301c4800431d8b722204441891f124a0eac1be41818b725de20b1d36b1bad01be0378fde825b432c8688d253276136c8378f4481074194041905c82373ffc07dc0fb0e1a12e423c8c070c5a144c28886a30df2471440690f726221a0a07dc70d08f226f41bf406f80de0376b438dfa80ef431c1e190d280df01bc03b85c7025a6534a2c8461111e593c939864680ef01bc6a88ec900ee008475b811b1d8a074473181a91d4901de03b831d1d6d01de08d8ec5027a171c06e8181005e149c03f8925125a49cc03b88ab117247942ac80fb264a081c7cf88fd12fd01be03781631f52084e0388fa682c7151cd1a816301e200bc10985c7063a04f41a8964308ea0d9485c83a52169084e096802f0082171c09e964308ea084c868909321a9058ed1a802102c60d44023836721725b1479d4367895601c48308f3903264d3426d84f709de519c21590ae82c70d9c0b190152d8a3d120b1c07102c601c4023847529d2647c0a74367818e3b64b628e6a86cb01c485143519d7a01c475d421380e2058e08d90ce825b3b24063c0711d8d01be037802102c6031c7ce8e731dc606a47bd8213025a3e644058f96818f031c0b181d106a5058e0108f9506a2031e7d291571f5101be02084ab346a01bc01080c702c60d94a29819d025a3cec2498f36825b064c096805086cb194c78c421383a23f4a0b1c6531cc1046e23c91050c02593c2558c07053e14bc0fd40c7808212ac0639453033a3c12063c4ab018d03de13a997301c2058c24c40c784ea1a94cb980e102c64c5a037c02f346a12ac2e3818d063a04f407b80c70f7a074475b80472c861184b2784db16f64f944a3894b07f2446c43e80b500de084c463866c818f04f47519059008e51b406340f7827a06342e3802f02361ef40e88365008e590c230964f09b62dec9f289471296253c1fc911b10fa22e4b5080b500de084c07b43659ffe455c74841d18b8e01fc0e8892486a73f4c0d48ee486a304f401785c708ea590c73a434b8d1a149c2628d33124a248c211842124e64ca42ac918d0f761ecca1240f7808e00bc09e93ff00de081c23a80f6801b063400643038a425e8202ec05d33c10a46386862d075a1bea025c27731bd0126b4f8290801b04f42e3908708ea2494493892d00ee21f445c947f27da01d4890820709c600340258049045e0f4c8958302868f09ec34f8572868b12c413d869f05a61b543ed82da86630d9c073819f2e4e55ec976430185b6175418040a980b2075c0548452864712ccc0e8bd68637008471842e588f6017c917845d297e0b9218ccba70c121d84223430d896610c217fc6650ce248bc2489766849748b4246824a85f70ef470242ed8b8a0c3216ec269276d0b6e39180710e410b0ec49986284a300f412842b78be62692129c4b304a6430a14ed2e92d710a360108f5e81df1164b4f80ee850f0ca48b04253894e0ea4221425185da45fa124c5b9063508f6254803d27ba11ecb9a97670c160c5427e420f865a0de2101c411053907a693b8352839311d4a7440518b7a1484b358051128e1a34bd04051839a1484b358193128e253c88d891f2f4222e4a0096a1016e1644348820300a255641ef895282ab06b4cc1400383221704baa962d025e1ac40014121a6de017c23d803d2aaa0724248838108b100160028fc481db14842dc824a803760847ae4005800a006c7ef40cd88c218648dc40ad9fae027a052c26d1bed015e01885888037006c800404f8b82015a00dc0df1d0e013c0568ffd0036037c19e80a50519006e00d882a811b00847424045ada207c40aa401b811a175c06f8ffd003617040e683528037001402780ad095e00840468ffd039a170402b991700025284bd98923223602dc14480ed0036555480c401b815a00e4027980901be07c40d28539000a12bc010808d1ffa07342e08057322e0004a5097b31246446c05b828901da011406690bb2da2006a076c153312642dc8788c1d0d4a1052046cffd009e02b4c8b800130f20cac06f97b3125a22e42e08057011a5554076906330423ea2046c1cd2f66248c88d80b7051224b445c9917000201142e0805701be0334010808d30a200e406f8539034a07c400d9808811b00847fb401ba636006c014802101be574c92b808d175611840409773171a03d477c40ed88fa017c01c8539034a602498d8029003647240768bd727c2117424e862b02425fcc1329a4f0a010486aaa837106da4e3439f823f0ef61f54d12927b10c10336b47828c815b3ff406f80ad1b763ff406680ad000a04820f3c047322d048695085c105ae13642628b5d1246120c88d81cd00ae5d2405b928b1a05033606f8ffd019a02b46dd40cda5423ff400280ad0b820b0c1a4955500ae38fa056c26d006a17048cd40a581be0cf42579489034a005c05694fd0fe2693c066832d049218e496280a4819b079cd16995301990236129836d047e083c93d808c819b0fc424440a584a61222048d17d28f660c40f3405782421312027d001000a015c83c8ffd00ae00140279681124602940f4851b0122033484040918a42) (ReplayFast.packedGroup 6 0x6f406e816508f201dcb1080e30b362e1a06ec925125a220c45c95052242373a05dc36b001a34640144089801a00442e3836b001a00a425b80892d0e38f2044c54709520a040299a0101ba136c277851f293a5eb4c9e87af08c2055c2614029801a00441b5800d0db200a404488c1037a38f40b08f428113151c25480772626371c0d980bb0bce044a014c54702c604444608043096e019413980292c42117c23c86112ebe08e2014c1bd0086151cc0d84b700ca04c48e481e30a2e040c0148407099e05cc24b93330111044608888c082c712dc03284a900ee058c460815182a235b40f141638502067c088917d0bce51aca8c40c382a2030a088c19f03a60442033c01100cd044625b806524aa0b1c081962108be11e43084067896e151c0338111118206f40b18165030a38f47a181f91f4d061623c9621026246e43178d250e26045c2678243285a145a0b1c1bd0a8e2e6c492888311564c7c09f81631bd905968438f411c7605862e38141827a468205dc4b700ca1b64c0d85d1166e02ec5e1815103c60ca41fa8bf50dbe05045f64151865a04c422f81418c6e33c414c413f819e4da4ac4411788f23494303946f0d1104460a5854703762e6c08841138a8e606c2e88bee822312dc2a388c103ae606c2e88b8701c6043e06781672b11037625480533402087ca8640678a8e019c97181b7008612dc15289811182037423c909323725884830862f0c5604c408181dd0a22166c2d3942d021e044427b950d258261dc18c82eb05ce2e247d390d70b8e04fa088c5470886111c24b865b0cb2097c13282e706320c3c43090d6821f04c408185a70a1e010c011809d09ee543494e8507087e043c13087ad05d61fb43bf998e821f008c09881030b4e166c02183190226043caae91030221044e1a698750223072c43190d68207010c8b484ef0a2d03764608981054a151c03392e3036e010c25b80650db203740ee81db022e5fb40149061014203a40b0811102a2044c27b81032a1a4b045d3987708620b9c21d82ae8227044ca59831126721ccc24b837304c9044615288c103ba058403280430db2045c01480e92fda260425b83250c6e46e422f850f022205020b0c73926b1050683080430a8e166c2d381412582099412e87330616125c17582e724fe08dc8da844882834b443d0987705d62fa208bc1dd008612dc032802304161844b4f831f08be143c288809d022313dc21d850681bb010c25b806501ba00a48e488d102ca27f422f40678db2019a06ec5470ba2606c02184b700ca2b0c308845f17da45a408b843d06265bc45f58b8717e20504088406780ca0b1c460820b041a075c0e992ed03aa019c0b08173019e151c2e8981b118206f44c082a5008612dc032808908f246e4b1085170e6e1cec27788170fde110c22384970cb61964130885f05ce06fc86b40898c22028422f84c10a0a24944918883123e4c7cbbc8e4e80cf039c02193bb2a1a0272006c36b01ba019c0448375067606a4b5e892524e6171c73a96ef09b6593c23c8ec5001a398a044c36b01ba019c04485c72d7a2494939920106c23a9205cc283095612cc0299a0109ee13bc9ea94690daa1b4438a937681130224c798ec68113022413a80b906fe3b1a05cc0410956514c0b980b909b60576bf48ec28173151c2e8882f008212aca2981b502e64d1c13a964f08c21304492927311563b0c93387af1d8e1a7c369871505e60b848af98df06ba44240ae81bf1cf9022602084ab28a6067476398f30d3e5b0402084ab28a605cc2a3882f0ba23b0c04480410956514c0b9934704ea1b64b27964508c202e490787af0466249205cc60b0d3e1b4c18b871505e60b843c098df271a0612033c0dd06d607241a980b9067609fc2d98173035211e4b2791050c02182426d97e90d1a011c36c8547083613f40fd84d106b612cc22b845921fa196400f80672ebe501c0ef840b0b6a0bdc3f9828911290d6e6a88fa28173072423c964f008212aca2991050c0218241ad804701710d6e26d81732fd209d435586d90a8e067418b814b083607ec9f082a330361c7c82e42a389660a8a1a9c0dd06b60cec0d48375008e3544b5e8381124e21f49f6835286b70dac06e81c90b8e5af4492927324020d847e941c989560d6c13f833b035216cc0b981c908f263cc882964f0c12180426d80470db2151c20d84fd28ce07ec26890c927c212cc212845708b21a2c30c90fd0cb2007c033975f03be0cbc2da840b0fe60bdc14480b528be1ba21b3d94d1ec907261ad81a906760dd40e48366870311d43ac4367814265347de800d1dd9072613f81a90082151c34f9379039212cc27c853b09fa5274b2241c9adc607241c0435b86ce1b6423c964f09b644143008609095663cc02380410a8e09d4a29817328ce43242598431071207ec0a58317036a4f84151c45908ae5b0400f8067265a43f4151832f06b6103c396438989de18921b3c0410956514c1b380a10712483c493887d27fe3c0a1c4c19d070f65347b44367808212aca29817304ea011c34f83672d821dd21c0c0471e825a64863436786ce0dfe020869f26f212ac25993c1086214ec8a4839086cf011c2a3981b06ce118423a964f0b0e431a1b3c0470982248c88d96e301650c76277942880ff4c7c4418925210e433a03bc71308f212a469290930c0e))) (q (ReplayFast.packedGroup 6 0x5e1c0c2400d9a960dac006804300d201dc7f084b500f612bc35280f708aa01ca03dc4af0356038203bc0fb2d4e12d403f8041069e12ac13a82a726ba1a9407b80e1093265cca8892c71fa6158c2b3856d221201dc03d822302e101fe03880fb095612d413a935d01ee1264cb9820d1d123d8c3d599e31dfa06a4a8685fd06e6183cb0c87672c7901a6021933100d101de18b84f1086501ce7ae8ef711523f8a034c043001a01a47ef810900423adc02084ab28ae01cc0b5802133c63e52034c043001a01a47ef402f805e3bda034c06900ee01fc0398ec701fa396c73788a901435e1c745407f80e601fc05c80a101fa0e0205cc073008212ac05c80fd1df6678c7b040c3827a3bea05cc0e30172515cb1f9362817300bc781407fa9fe400203bcec100ee01fc02384cd017212cc79f90c133c6044c7d0407f808e133403f80b9b23e42f203fc1a90172430203bd8f3218101a603481b280e70104255833e80d30104259806900e60d3c97b85332aa2010403b8461220a593c27895e080ef130c4918927223621f4743945927fe1d1a039c4cd0986249c43e80731d824ffc77e4073899a130c491911b1d12516491f99011ec501a600b8479220a1824300964f0d5601042558069346a5b0432986a904ea052c18b81fb00ed01a623c964f09b6441430084b309563b047d0889d01863cfa00ed64f09560694bf98b93298a53f4c74801d2c2d010e021802120da010c03f807120fe003403f8dfb0236010c83c80690556455c07280730916588415891df037a03a4098835923423bda098c2b123be04c428b84cf034245a400c977481d3480c9284073a0f617040744069801a01fc08d804320f20ac48ef8065097a60440ed829109166784034962100e6144407281550a6648ec2e58455251e420c375877d168d055615891df097a019414896210a222f44038815306f632fa074d2850981010e03f811b1bf6003402180e902aa07e408441558042427c5bc8f9481d31da40844043801a01fc6fd811b02fa01c415891df136202840f1819d005a48142608267124a220c98f8043031e0652021c1731a76313cba38065008613cc0aa93f522d20aec1f380e92bbe1f441e441e380e21da4860417d80fe046c0068dfb0412079c25381e31362087c23a8d850986099c137892511064c7c0be81770562477ccb98f5b1db60aec0aa421f9f4a2de486341e79362606c26684c7124a220c92881e72ee2067a104c7691ff5079e2668d350985046e08d802120da01fc6fd811b22ae03940f38e82823701fc6fd836b02363a1c23a802d0db256ec84394e72d2a248c1a08229223648fc1ee811d11cd07e625381e38a721f2a0eac047323e38e20c2c4b700ca2304bf693131ada1844b4b81e2830312dc46080cf26d2109a0b7ccff20c1050628882a51182097c2cd86a6827712dc389813a821f1f6438a806e811311d40f3407f9fbe0dac0fc800d021e05040c2807f03020224050819d09822494441931f02e612dc03288c102de3c8467f974682df010c279916927ea05bc22f41819c7a022625b8427011209dc214407f896e14ccaa88185094e0194bc382a511820ea4218929f0142075c0c0845f0c2238f4016978703aa5d1c03f41d5af0e14cc253930307ae50e49688575060e09720c2c017030a05b446081bd2532067407191a11e8506160b68e3c82a31c5c2e68973171105060878151022e061446081bd00220754230847522ce43a47a985c10281075601690110b822de490281b719fe3daa0c2c8c103ae00440c28883124a421c8684185a63e05dc7b541818a66129c288859b064215d43e89439260606c20b7d303050e23420a8c017022e1aac25b838f2aa21a2c23c91b90c5e588425388c10d5204c4a92851709d668c422185ed265a43f432c801900220544928888912f61aec3d785752dca175a0a8c2a504ce06dc17b840b2c29045e0088e3e821f087c0a88e37022e043c01690e321ba06045bc84751f6250ecb168f4b08ce082208bc1171c6e054486e90e502c6439c5bc8fb10e2e11e48dc862f054a23043c881d50efe103c0b741518466430208bc4792c4212dc032993b0e26045c0c2975c821f12a425b8065118202249cf810f02a108ce25b806511825fb49cf95890c225f6210fc01121850336444888313062494bbb80cd098507e61b5800d03663a1c6fd8ffb002e079c0f5c4751ffd079e9d184c2802f11e425384b3075210c42219609002e0f4498841c98966128471e41bb84de3f420dbc26f1fb506ce74381e71ff9067e1378fd4833b170486441818b8243720b2d93b096e0194163861108be14140c081bd01b626aa0b1c3372c95058670883371c1d055e12b84792c9e13bc8dc91050cb2196cb1085d10a2e07ac0028c9734b904fe2189310825f145c2e7832730ae06fa089c04127c609f434f84f926f24dea088c71d000a2064180410389521a7c13d9589329e52741e040dda3be56249b4850f2842091a061c4312a1900360068fc4817709f41bf4051832604bc0284029a23600a2044c4b7027e2302006c00d1a9501de9f082a28053073401483028013024c69980092c5901be34f93c480531b7405b400d9fbe01bc00693310051019e4d584b700ca030a014cfdf00de00341b58067001a00442e3836b001a00a4044814b0a8e02ec6e381b31182) (q (ReplayFast.packedGroup 6 0x11ca011cfab1c9a228404a40118042003404e800d0046017400880b51182075cba3809a816b004471e4023801a008c010809da14602267d583488047017400995ab001a008c13980b5002300c42388fab0022550471f80f5078638046178e548047017446081dd002656ac006842d011206b401180e9013a034ccf08611028267fa069c8c103b6077415290f704223e9c86b817703ed027646081dd004603a471e4023835a0a9425d8533313a1264011801904160c7c184840b013a15c41e54089801a022405acc4f1c7a026eab68883124a11c4261408980ba26041528581016200340188471085a3eac0088e3f01ea65cc7008153221210dc4ba890909160bc44938ccb187231dcc378fff04521ffa02ece8700ba0224009800d04ea54440238471323e00c404d813d27fe516cb21887b0b6e241c21a84db2a2e3d9204dc04708e2647c77f405d9d0e0034009808900ba0a0ca8884af0136069490e9253037a223409e869f2d8205aa04dc02108e25e1c799945b1f2901760448275001a004c044805d0026544429984af001a016e02d803108e2026c21a84db1e8a04f4a2d964330a63ea204dc905121e242488d887f124e48fcc1493f080bb017413a951101c60412044c013001a11c404d82a9011211c4c6882a92ef62494a69888304ce55b4acc87e5031e3a0204dcdbb0136004c00680d301c2011c238842d091603e402b81c5098608942f68923223602d414484ad00e209dc34f93ad0daa1844b8586511c7503e6256810e81c310b438980f91c821c4cc7d40d3801a034c0188cf71c79034e00680d30692455c71f40d380ba38f204dc013001a11c404d98d10552034c31f847132da12b40388533006210b4bc0977b29a62494133931d2b325c2c24582d716be1afc32786410a062d145ad84b3049d026e04d80e1002503fe0388e3e81c300840e48df8813700347d5803119ee003404d80211f560384702409b801a3eac6dd805d88e2130c491911b006252840238057020a54f491f811d06820a5c14a91c08027017499880131d0d02560188471056d004e7fd801300e20174006809b012a046c08b8471329a084a04dc00d1ff6004c02e80ff004211c404d91572b3e3be207fc0ff0135046e023847130361304a788925124e547cb7140ff808e0084238811b22ae03fa08dc02108e2045c8ab994d1ebd045e01884712a1606f4446923f026e223ca5c85d28027004c74340fd883a584c067892481f7567c73140f79cde033e9398527295e154a009cffb00ba003400980cf008e11c4acf994d241e647c7dd8925124e547c7a840cf808e003423880cf2b3e647c77f96c506cd033e0678047006211c407b977b124a249cbb9890710fa13847818387007e5d0a07bc0cf01f5004e006805d1ff611c407e801301ee045c23896c5329a3ea208bd59f1e8903de238959f329a53a47ab99011f7d0256238959f1e85004e006805d1ff603f42c08047012a00c4238841d01ee3ffcbbd842f12465dcc02b8105247e02d427084dd045e08a408e8289052e046cca6886b0026683207bc00d00ba3fec08b80fd08e254fc0188471086e17b43958471006203da08bc00d00ba3fec238953f022d046eca6814f29d1045e2388031086e17b407e872b08e26534a7481bd2a163e9a07ec0cf08e2567c6a894e91e0a64047b540fb812a00c4238841d0946403a07bc1fd0869033e04a803108e2107426198012ee60714492854924020f14c1f409bb126071202ec00d00ba026c238807131a1026e006805d013601c40188471019e37f42e380f701fa03ec72740fd806211c415b8071006211c472680fb9c025e5207bc34905621c342e3847123be18b40de86fb0fe6110471c40cf80e238f406780f7006211c471d85f3076d03de1a480f5897a0ac4032829123bd033e01084bd056201c47238e3100ca477c14895411c89026e02e8071001a026c0678e0301ea00c423894a11c9a624cbca40f58042038204dc05d001a033c07a80711c7a01c40188471085a0f0c70084371212249cc2f94a1013503d6010805d01c3455c71740cf80ba01c400680310636391ca5091571c89017607a80e1001a03dc22690c100ba0422047c48b2d3d017602e808f085a1c4c07c803108e2606cb0989251106241cab684370bda063c862872920b5023e2388713054a230406782773476075c0ee942d0292023c97193d707a903de07a80e1001a38dc71e802101ee37e402ec42d00b903de3898031004211c471785c72b3e483c6e7892524e6241c21b85ed01ee10b471c80f91c821ca413b8e150d9e064c2aa40f781ee0a04b4486cf1bca1ebc293817b0ab103de68c88c1019e09dc9eb86ce81eb400c070800d006211c420e8dfb01260aa4bbd97810bde17d449294d32ee6220cab680f5033613742a588e90d2a09c448d88c481eb11c4154977b124a220cab680312ee6248c88d98d11d1205cc26d810523da04dc07a82891dfa63349d640e1801a0384074cfab022d03860068fab1c7e00c4238841d0d1a130c6fe8db32efe5dcc4928095078a480447485490d7102ee0b981af0b32081a05cc0412d161a7c13e8113084e4de4adf839080ff058c002407b866e3f2203bc479096e129c22284430c1213ac1c7817880e712cc08980ba80d3129c4b18479002a110c952829e801b00347e240438302) (ReplayFast.packedGroup 6 0x118408280bf1a4a136cc9d811b1b7e36bc6db81991b79046e15f83a324a2220c49284c5105e3a2205fc607313212a4692993b0d3e12dc0618f7d0daa1c441338125017d045e096900a817f5884267946f0d3e12dc9e080c309b6045c71b851f2c42004400682bf05da13144929273017e155a08bd2511106249487084c4820b0044710805b0022003415f810527e64942082c883124a03f6262801120f216e40e3405b8d3e016c30398990022003407e8d2509b664ec0828dbf1b5e36dc1248dbc820b11e469284db095264ec25b962101864f04267946f1efa1c440928dfd0a3e5884008800d057e0bb4b1880bf817e04bcc8840fdb276025604a899481871d8425484b72c424f0424384cf2756151204ac2bf073a0ccc19a83b480b70044006805b011300446fb405b857e00b49f993b6807f00fc8004057a0a62654714403f896600fc23080432b12424cc9d86071a4a14ec29f853d002a06e447098990e7e11643b0875b006216542d0871103964012021c0111fbd00fe008800d057e036c01f84b32b1211e4c9d853f173606c459a403f8022003415f80db1e6200fc2618925110649440218db8807f0044006803f0e220afc79884c3124a220c9288e131c46378c0c38e2c807f004400682bf00623cc426189251106494471040318d3e12ccac4993b1a4a3df429d9656802712e400940119a96022401f847100220afc06f80fd067a030c018917300ae130c491911b247e06f4b7181a50a726794a4440578a6612bc02d4031812a11c40ea8095006211c4d0f8437008e160471e953d00ae0414261828b051e0b14495892312a2446c91f81bd1c7e240c08e822b0762390447681f3106a20cc4dd87b11001030e07e803f00220afc098811701be046c0614117857e037c06181170275030e06181048277011c0f74131802203f46fd8095806211c404a93b681f703ec76040ff895e126207ec011007e03f2044cd4b00220afc01f80df011103f615f882a81eb12dc0388727016a17b427491b8819f0a1425884b300a601c407184f9347614ec8e680bda2c2678205dc4b7237202d613d87270a1668ec8b0409d806a130c67393b6807f00fc6a5405d806a0b7201fc09d007e004402e82bf006211c4bb981c509b617b434380b501b203d205ac1c50bda11c4018977309b61a1c261892d117217b42568021057e1a7c265827d016a544405e87d926120fa400c9a3306f202ea02ec03f013a11c401081090b8e567c77c81c50bda12c4010827d2c92686c0b980fd1ebd00fe00882bf007e033c02e80ff01b2679a07fc05d019e00fc00882bf006211c406c9a1f086e17b407ac4ad0d3e09f423280b5017a4c2205ac69f31e9017602e80ff007e07142f68727016a033c008803f08e2130c4958951038a17b48d284ad057e1a7cbc3827d072a102436a87af1d023a2c74983ff0b7e610205ac0cf0022469405a40cf838a17b401f8727002200fc07a80ce81f3605c0ff40f5857e07142f680e1896e12b434f827d01c1033e25b8011038a17b401f84ad057e033c133869f01c30e5436a9899079d033e2388011098624ac469805d01c237d205ac05d1b7500fe7fd847100625dcc2708efb016a11c4261809d096207142f6892504ce00fc17c921b02e6099c20e8f610b8e033a05ac0b501ea03a400882bf01b201c402e8e3f006211c4bb984e1273a3c1207ac0b500224694760801108e200c4bb991a5016a017415f84e11b6609f40558e6281d301c486140b5816a00440e285ed00ba0afc6fd80e38d3e09ec25b84b1068a13e416986d53132677c3cf84d5093d02d605a8fd281a712dcaa391df01b609f427c936931bd02d62388011098624ac46981c50bda02d425b80710d3e0384258827d09f20b4c36a80e301a6477c0b398de81c71e7c03284b70722151412d84d50e225082070c2bf01b6551c069c289258502d6238803100220174261892b11a65dcc03284b7016a026c1fe84b10596014c14487fb23be4b442a840b588e20044018977309b650a40e285ed096e0afc038869f013a12c4d0d827d09f2592416980530daa0e44106873f0fa61d8c3ab85d9082e1c84b1e99df2c3216841cf82d506ee401204ec05d1bf5026e6e784e11c6d01761b5801100e2017404d809d29a60254748409d857e00c423884c3234a4edc49282672b321f941d1409b8022534c134826701360174238807109862494acc87e51fb5026e02e8011057e00c423884c3276e249413382692b321f943ec8c13066e5e1c82e405d8022017404484d6812b11c4261805712460b04c694089a34a3a1a02ec4d7012a02640498011057e1aac06d80891356074caa3828908e2130c4958983038a00c4bb98751124a10b420e981b0ba219fc5ab848b0c7e677c02e84c90a2d0256032809900220afc06d8ff3011311c426189251106541cb128f6280bb59dc47486e50dc61e542ed88ea8087075c4d540238b8e1c7a009c8070e161be2008cfc500ba4cc402e8013001a00c423880110996008401180f907d2584c4928883120e10d421b84db0bda0d24ab68173031e4f4c7e84023827601c4021401180ba004c0068471002200840118089215e38d45bc97311f362494441956d031e05ba011c00d0026017400880231c7a11c48649731124a220cab6818f20c22de467f8fa6804703a48ab80233126)))) (q (q (ReplayFast.packedGroup 6 0xff4ae84019801a017c259922f0c32004c2628925110624ac4c180192eaa565c00a868d0dc60a243fd8f62803300340098e37001a11ec25984c51256260c492927300be48bc30c8e3f0d1a64cc37185ed051259fc3fd84db2dde379200ace052eaa402a009c47b00be12cc22c8511245e12ac882964f0bc21d94218873e802305ec008400d801a352a008c68d012e0d2c0e19326801b0044006802b0032004c1368d84802737ec00a802b0032004c008800d045a11d415f824d0d56054c245837b187100560158011001a11d4116802d002a234cc57402d80825b44016802b00323f4c0e88ffa805b3fec0158011001a11d4116802d027a651c77d402dac46483a015c0131ffd006e8dc80ef04421fea00ac011001a0064b378fd28027004c021836b0036005423c91052c9e17b40169299053e3ff4008800d057e006406c814b22da45ec133856b0b8264cc0158b2e805b11e4b278015053e11e400d80151ffa593c26d91050bda00440068019057e0364c0d916d22f6099c0b999332fd2430a00dc043005a008400d8fec805b010c00a836b0956004400682bf00321aac03284b708f21164c0d91052c9e133c0ab84872621005600a8013802637ea00ac04306d6005c021804106d611e425584450c0212cc22180150022003400c82bf0d5603648b6917b04f20c345e0950d03f606d49e684572d82196412c83831fa50056021836b09660104255825708f2111418e813e802702641b5801900220034021802f002600549128881223600b480186a300d211a4d2c828921c21c2c9364015805e00c2009c011001a00bc00c8043006211e425992251102446c44488d304da00b4801862d180e448c288846905120054009919b247e1a8c381880d26224d042f5950d28de1a1411281f5059d00564b1801508f2129c22a84450d164452009c62d1d821a8cd3180131d9500c6008800d00324894440911b268a3a1a017c0190022003415f9911051200bc02189b1200500be066922480330dac00c8d4a805704f47a240198032400200dc04100ed0066015801b0022003400c82bf04fa646c008800d32160afc13e80ab005e0044072803280330044006801900e263ccbc3827d0d3e10247418fe31fd23fac2df85088033004400698f300e200647418fe11fc63fa42dc85088033004413e98f309621a7c259830d2d8213e428f853b0bfe4734c4c86d50e7e1f841c88019015e05cc0184033ad2a3aba00dc02b04fa01c4008800d057e12dcd1d84f90036038405c8e590179006e01584b709f209f4d1d806509621a7c0388011001a0afc00d990b049a00cc089804126f200fc39e85d1303618dc610845f09aa145c2a283270f16121c3d587a50f0e312c6168c4d03ca31241c283db231a1d0c3e0403f896e01c408180728067006c008800d057e00cc02380e5007d011e25b84f924ee0a6c071403f80220034c85827d057e034c144803f05f2130c495892711a621f4166807507fa04f478b403f896e13e413e8071011e0e42019c4b104fa1a7c0388011001a0afccf0830d2d82033c308937c803709f425884b709f263cc0198071002200347f08fe31fd25af42dc8163125a3fac45c83470bfe3f3c2a0801a806763cc25b84f90a3e12c413e869f0022003415f96c1019e14ec82685ff0063412c83c839b210500ae800802b00620044006803300e2011c0ac82fa806749147ff4031805600c46fd8e870d3e01c4008800d057e12dc03293c1321600cc29b853528d21c9c1ca826724a2222446982c905120372019c69f096e12a40388011001a0afc019827b0206036c18080670fb6090436a403380661a7c25b93c1095201c4008800d057e644418696c1293a14ec14482b506e63ffc8ad8267329e098c36a8721041a4e62019c1eb005a01c4008800d057e130c4ca8095124a248c134839d1106247c199853102ca3d6a018c02b011200440188e830022003403882bf0066122c05d4033a7e60ae2018d6871fc100ae008800d057e00cc05880d5200202c415f80710d3e3f7c23c90930c0e34942548019005609ec39386d52e6e098c3f080be80573f7c0188dfb2126181cc4c802b0952349434f807100ae00fc1af9a3109e21cfc3e686d504ce1c648cd40579a4a136cc9d805700e218fc08b4057808e0afc8a0888f11064944199839d20de0ed2018d093003200542548d25327611e434f978709660c34b6093c108b200c4470937d03721684a3787110d8e2cec802403f808e4504284888f1106494413382690812611a019c011007e00cc8008011001a0afc34f827b00ae016c23c90930c0e3494254801931321c9c36a973704c61f8406180bf87d6086c9f082bc80b7004475780111c4212dc2858057002202fc07e8925110600b402d40bf805a130c492888300b7540c7f0405784f61a7c25980430c0e12a49e09899061a1b5429d849e80670044019803f80e241fc4d880c6806700440068033007e015c2308ec72372186471e84b70022003415f95dd24a222244c1907f071e554434590d52616644202bc0bf1c0500fe01f80331d0e1a7c008800d057e12dc0b684271cb23cc41af8df7002249444418925098a0ecc0088fe2807f00cc008800d002e5e1cb0f8056806700fc02d8011001a38f4aee92511106249401984c4817f00b4aee93b680b700fc008800d00b6) (q (ReplayFast.packedGroup 6 0xc0158043001a01f4023819100be11ec76c90eb3056136cb9a849105fa1162023c47b0952482c3058603021a64fc02f835727ba00f413b8315008e1cfc22e918524660b64178804b0f4201ba021c02b001a01f40038043327e136c024819102b90126006993f09b660ac23d84a92416182c30181912d7a60b46758d771eca06f477f93ab01ce4fecd014043801a000c0358b83000e000cb5e89230052403a020c5c700d900ae00680671c7e001c006806700fa000c23d802b327e12a426d920b0c0601046df97e9031a05ec0c98daf1b6203246db4041ad7a248c0148e388057003403e8e4f1b8200a42064007800e003423d805f096611642888003002a4302003c0070b8e003423d805f096611642888513245e01f400184c5305a2494939801921fa48cc020969f22c20c940a68453193a00aa020c00d00d6181c0cb832300573a3c6758f68803312cc23d805f007a482cb3f84a909b63c0cb778f690646012200ac4a9047a014cc9e40078006003423d805f096611642888067000e327471e4009864a13fa003c00d08f6019c90584a91c79000e00c8007002a1aac00182e9098a249493992010046035c019800500122064821903d1d3217543fa81cd183657fc67140098d5600cc002800d08f6593c26d80090b764112011c04300190026355800d08f6441401985ed22720012001c00320160024001800700321aac006802b0d1a003423d805f048a48cc09b80230bda3a2480385c1039a113cb3491a11ec6067c77e992d2ad10026001800d00ce37f2001c019000e002402080032021010600680670d5611ec03585c71ca201540e6805100ca387464684c51246446c05b828900b648aa004c007008262ec0c880030b8e60b4004905d0a3e149c77f95691ec9019e23d80d1220a0e34b2740658b8e003423d805f00d6048412280d12466394402a8137004607340288e1d00ca080445b983480cb18243008173031a05ec6ec8def0cd64eac04840418032001c355800d2d7a2494491927324020104015405b88f60834b4f849129c9011e30893db22c100ae02f847b007a00acc0640418b8e1a34006805f08f6048412280d12466008c2f691390d6a050c3d780410e2e37141818e528083003409080d10d1a1aac2e882ef160a2c0cb968e531fca4172015c491245e03ac22c402380be11ec9a74007800e430c00c86ab004600ac003800d00d601040db82270b8e0644262982d19d635dc78283e51ed50106baa802b800e00340098e3e800f001c7fd4023801a004c06b802a800f1a340118041001a11ec259922f0c3216040c885c72d7a049cbaa8009124a24ac00382670a4a148c93989830dc61b8414483df00b659fc26d94870aba1ff435987bb1366177c4b040238032010402382670d1a0034259922f0c32004c91a84c51256260c37087f30dc60a24492927308f6017c22c851300b6482cb3f8023092a125c26d881904be0984a4385d90c2216c41f694c103be3e045cd405b88f6017c25984590a22144c91790fd0bc248cc02d9735092e097c130820b0c22196498882f706d20dbcb0e405b887e0c340fd40238c321a34262892b13061b8c144892524e6003423d920b2cfe125c26d825f00465bbc308824500b637c41088de080b7097c10582611f020db483287170475011e346800d096648bc30c8013246a131449589830dc62494900983f08f664cc2f6967f09b61ef493980412dde003423d920b092e37741448f811be90106006847b00be12cc22c8513245e004c00c80150d5600f406b85c726de4cacaf69213098a051cc398219241659fc49189dd092a041c5a7947b1672022c6ef4019802a1aac006807d2b16006401782e9098a00140b08041208a000c8214041801a01f417484c50d5601ec002403f805a530200cc00d00fa005400c8fc70d1a003423d91b90c3201f4ac5805f0b8e1314495892313061b8c14494c90ff606f401f808b264e3d6201fccfb1bbd0066006807d1f9a0056355800d057e006400a8047057e005402080190d56003423d91052c9e00cc2f684db000a172c01f8057a00e013c7444041802a006415f86ab001a0104023c0d70087048408840418032005415f86ab001a11ec882964f0bda136c01980051032172c2ea803f1da2437c0e681e9043900fe9af87b52eda099c49285b324e656f2019c00d08f6593c882805f0e3a0bfc32c9233230a117200ac0190d560afc0178005001a562c019826d002a058c1f990068067006435582bf005e0014006958b006639240b18e42805f003423d91b9010a017c38e9873005d00ce006847b23721864ac585c7098a24ac4918983123e381434686e305120df46ff4031a30a48ca017c659055a48ca00cc2bf0d560034009802b0032035a016c1dd056a477a015c00d007a11ec259801300be1164289922f26de4cacaf69213028e0944c39967f16e603c48858b7d0202042c08383cd03b21d141068b511672543419c92e3259a1e2c1b4830510e22d4a00cc00d00261aac00c8c43001a12cc009801904da48d4262892b130648bc30c805f1c7e1a34371828929921fec0de8cfb1bb9006600684b3007a11ec0098019246a5d5491786190b02094c01581892dd602a479f402b8d1a172c006805f013e53cc444888712f6234c4c188b7307e488c37086e30e9603e41ef878d2e06) (ReplayFast.packedGroup 6 0x6c2e3800700b212ec0108005007207b4a489479019649747c398ab018a06f40bd823f08c2021c9078137115d001e00685c70b02000c00c8007004e017c259955508fa116c30c8009042a54a426289230006003428a80111ce100260018ceb2a5213144958983042e04e2003c00d000636e40049555014a13140038e2a804f00840018132804b0054009800b1bf6048c7fd801fb126037c2e38fc5134a131c000892524020b0c7e9927703dd00560068dfb01a200e400f96af0026002c01385c70029008ec198fd2802b0094006802b1fa6139401180148057003403e87bd2b2205ac2c280231d0d009e00680d100725abc084402588c63fb2011d94d0519007e0098dfb00163fec0018153003a624c00680d11ffe3f4c23784e5306613ec00a994d335e2d8a00ec00d003a09d4053800d00d63ffc2378f61329a1e6a00ed8931ffe11bc16f8efa8037000c83c401380063f7a005c533002612e407f83490036001406f8013001a5554bc88e010015006e0068d67001a004c00283492aaa3804bc8800d00fa002e6dd977f0986000401b800b1245004e0098dfb2006003401c96d100360dac2598fc510560a4c1cc868d001a00e47ff847d2d3a186400e946104ce09acc048f5a8037000c006801b002e12cc0f6847d2d3a186400c80271d5e00761498217130a260c46a889712560b2c827948a8037003400b84b30032095400180271d5e000c0068293003611840e7969d304a18644678945042d006e00184c331c6493cc58892b0c8a234cc1290508033000c7e040178006146a009c00d1ace37ea005d11b016650143d34009800603ca002ce210007000c1a8800b000a5d5c0048fc4800b00341b5800300e200147fd400b801a0dac005958b1bf5002e1b58003001a12d491786312aaa11ec0048071007a0d0c11884ab01ad00260018351001a000c00b801b002e00247ff802100066274105801f00265dc415382730016003423f82450e1a0844919989f24ea04dc1fb840b065e05149cd841f1889005e006806b0f36005c00180092ee233ac7b040178c7e000c006807d00e2005c00c8017001a01f4046401780060024bb8801d001a000c038863f3446002c7b18177038235dc00b401d8016000c004977100423d7c0bb81c1318e35dc261401baaaa3ffa004cfd30016002403c800c8033688c76040099fa60034004800300e25554d11800b004a220c4928017ac961314862800d000601c4aaa9a230786606a004c00b0042000c00481bb20ae092c07685c506c90026010909d0016008400181bb0d4a4b1c0048021002e466c2309167083d005e0108a1f031e3f4200ac17f0019004e139836332e5002e00694511bf50016aaa9a228007400c010800500063fb2004c5c1213d000e00693dd0006129c01e847b00be512cd2d97352ece043400a94f509d6180c97287cd0016035c00b8009321e43f422e820f05c9002ebb38603021a5cd49ee8009321e0bc417186d2801311ec01e801300125c8c09483250c6e0b92004c45d00124582002c00b000a3fb200bc4a70966121c07784250f52007200ac4b700362b0a002c00d0006129cb9a9767071a00f4d118015034e035c00b96d1033a00cc0028819203a105c1dd4015801a000cd1184a72e6a5d9c1c685ed09d613c4d2d80150032005c94e82ef0066001440c84170bae04d49c691bf2e0e15ec051826080330034cda81af04ce6884d2b4015801a069c06b400b9fda0034001800b3445004eb4f94c30565002e001800b002a170400684a72e6a004c7fe4015898a24944419215001a512c77d400b801a000c253973500ce38f400588a1002712cc1d4400b801a0914c878137094e5cd423d976709d64c442f6807d32661314133892b125a260c45c80170d52461422e86190cb25ddc144826105ee0dc41fb96e30409000e001836a800f0fcc0054003801a00f423d8013002a4f7456180032016004c0018057000e000c81840158086000e009800d08f600f400a80190132001c00980030046035c0178005201e058c80a40198026003423d803d003200569ee8ac3001a11ec254920b0c16180c02f803d327e4f74086800701ae0c5439f8013002a126c01584db06ae171c262892524e65bbc9f1827d02e65fa42ae80310f5e1c8402082f91f45010611a8f650e9a0dc482e8183108e1eb2018c55d17de1ebc051978e8057004c2e840198b8e001c0098003001a006472b958b00663b640028ceb10323efc2ea92770439006600980070006003400c958b005e01fc72740198026000c2e38007098a24949398023001a11ec00c80d70512593c01984db000a5bbc40c81190baa087493b8fb88033004c00185c7000e003423d8023098a035c492964f006649cc26d80052dde20642ea821d18fa005424d801902e606342d9802b0256078473d8c1a805739a41498f1280335fa45f781a31f71005623d964f220a017c917845921fa00c2009c003002a430401581910b8e005400680070026000c023802d00825af4c169755124a099c93984b3245e603400c924b22c10106006847b00be12cc22c851329820102023c00d08f6017c25984590a2600f491780d726de4cacaf6921330e659fc0838b38805700ac00ac00d08f6017c25984590a220052015c00d0026000c71e4007801a001c023802b0087000c804402b800e))) (q (q (ReplayFast.packedGroup 6 0x3d4213905d1cb205a41af90cc802b006400280210022000400d98a900ba005404e401b8002132c0074019801a003c03e8001099640ca008c0190b020014010800f0016000c0068fdd08fa12dc00891b88033003c000800309963f8a007c00f000a006c00c8035024e3a22007c001000a006c00785c1003200d417a962d1cde063c0308e80801f000400d80a1006500160138031000a00bc006802700fa01640058001246a00dc2e884c5004224944919273123e38bc71b8e3908fa12dc5eb97f502c60df48dc85051b9e390415a862f2b862634388800f1bca19a41988202806f00bc0068027246a001402c800b098a0084492892b24e6260c7178e3708fa46e430c80070136373cb77818d075e3794246930b0ff5001600680270002682c00240078016003425b800717ad00be00680270002682c00680270016000401788a1098a248c48f8349096e2f5c2828e39084e570c29c8de4805f000426580278036000400c803702b600e4013802f1d2e3b0476184c5124a24b493988b92fea398cd0d972f0ea639d201cc01b006e056c00c841d00160004006802f007212c47608021098a3adc49284b317ae014c28891cd0d3e09f49f196c102e603da01bc01b0002003401b8027005e00e4b458e971d4a3b0c2e097b3125a22e4c1099811ce900de00097870067008400d8eb6804f006c000800d28ea36ea00ec00100e200c471f40118006003403e800100e23f8cbd98427016a249429c93f3110602b2005c0110026002c01a801d024e057c02e84c32ee6249426d88832c4a485400f8001001a3f547b185f11df9007e00d8e86803b0044009800b00420afc00e8027003d00760088013001600d415f8001013a4edcbbf87d90039002e00680370066004400982bf005e00ec000972f0036008413e82f91d6e002c1aa403b8026006caf280fb006700cc00680378002682c6fd4033805e004c00d95e500220afc000869f04fa54441ca87f91cb500c60009a0b001900be00d8dba8033006c00c402b800648da014c0e90001008e00080712479006e011801a804b0004038874e8047008c0098035024e00947fd40238052008c0084029800237ec258869f004a00847fd8fed19d65b047b0401180223f12005c001096613e429d84b1061a1a7cb60800d007252ac13e805f00e2000c0058391041a1844b4f873f08be02042ca85a30b420b44bcf82d30fa60b6a013c00100065e1c1ec4025802200247e28023809e3ff200fc03500023ffc237977b2f024edc49285ed04ce220cacc83952ada1f643f286bf031e020a00ec5ed04ce0b6ca23400980120daa00dc4d70001004600d8011002600d40938ffa80370004256810f0026004401a836b2f0e05c4b16818f02ee3f4c0308f60802b1f947e84011801a17dc000400f801a11f402f803b131a5024d12400b89621a7c9f196c103690026bc38001a0020034009910700023a1a003c513007d0006006836b00165554000800704da004c01a9a592cb62224469888122360024801400b8002620400940098526522c0fa82ca800f3f14006836b0002004cc409555048a00247b38461006a107400680b101263ff480199370b821a347b0919b00c609bc7fd80071fa50026006805f1ece118401a84b308b2116c28885130c5e18ac0938ffb001207dcb1690050b6e1c5c4b9829d02a100260c481771df60c8c7b0400796ca559c92182a10bf6693cc134001800237ec0078007001200540068021220e002cbd9892300220034883841d00061a34be2856f1d1100560108014802363047484007800e00046fd800f001a21d40108003001a0044bd98925115600640f692972ffe3e1ca3e8f228033000c75740158006003474181ed1fb90046001800d1d6207b483840098012003c001800d0dea441c73f400f801237ec000800b00220064007804f00420dd40069277002a55540138fee802b062c805400faf66248cc8b800f0042003400a868d00525f1493b8f7280330044006832b1bf50056b318fc28023002c0048001001a0dacaaa8011002a3f3480595291fb500562e084c51246013c0148fc680230034000836b2aaa001c6fd8009001602c42e081cd098a24b445c80111f9a3f6cc09981f1ed607c478240118012002c0278fc48017001c7fe40099bf6000400680d100725abc1b54001800e004c6fd8fff00020024006910708de0304c1c8e5b0016007c744400b801a00e402240019ffe002400691070002401c745800b20ba33ac93b8f64801754a47e44001801a441c00594a130725dec0008eff124607c488d811480171a6c00640099ffe003406891070022002400580230182396a005c46f006e578c48489272e610026008846f0012002c006806b018205d2005c19300150046237800d01a200e4008905d069e60cc803959f1dfd004600680d100223bfc8b9801d200d00460068d670be611bc16f900680171ef408f40099ace0032003c0150016009400380df0012004400c801b0966003423e805f08b61864aaa8e8719d654a4b5e892b1306085c0268fa880370084015801b30f900ae0108eb70b8e483c4929273240260dc010802799d65fe200dcceb2a525fe200cc011001200540058025000e037c006834900be12ccaaa847d08b61864b5e892b130636cc10b8e048023002c7fd4009802a3f12003c00d0006) (ReplayFast.packedGroup 3 0x64b1682f5031e62d47b183311fa900660028003006a049c00a800f0022005cb169007000e62d200bc005000600d4093800b002a003423e800f237218bcb108011000216dc2e5981b218a144c288802d0e2208fc197877f0d1247343e386788007003c006800b002a11f4b108505002201f40028001000600ac26289251246220c939891f242a005c7f08ef72f92570cbaa84db1eba17c49f9401780063f8c0038ef6802b00440028021002e00d4093909c8023001400880152f66249444195ef04ce00d42e0962d031e003c1b581630016000434f80f50812419200ac0150036003c25b800b000a004401a80010d3e)) (q (ReplayFast.packedGroup 2 0x1c00280090006008c000807100165a147a2400b8012000c014400980060024012800b06d6003423e801f237218acb1084b7000201c4256869f084e142c1e78e590a1e1b541af93a71356583c2eb81250cc206fc86c40058006007400f40038022003400780050016005423e91b90c5e000c01a8127002e) (ReplayFast.packedGroup 0 0x28003000201c4009800b2b2a220c49280072d02432a003c01f06d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42456 : (runProg 6 (evenMask 217) (s42456,get4 s42456 0) p42456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h39 h44 h56 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u16 := (R (R (R (R (R Z7404 u18 18) u44 44) u80 80) u82 82) u108 108)
  have u40 := (R (R (R (R (R Z7539 u18 18) u44 44) u82 82) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3237 u59 59),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R u1 Z3 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4112,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1622 16),Z5190,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2570,(R (R Z6955 u18 18) u82 82),Z2570,Z2570⟩⟩,⟨⟨Z185,Z3372,(R (R Z7752 u44 44) u108 108),Z185⟩,⟨Z1136,Z4396,Z1136,Z1136⟩,⟨(R (R Z1865 u104 104) u108 108),Z5593,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2695,(R (R Z7084 u18 18) u82 82),Z2695,Z2695⟩⟩,⟨⟨Z489,Z3619,Z489,Z489⟩,⟨Z1319,Z4656,Z1319,Z1319⟩,⟨Z2168,Z6728,Z2168,Z2168⟩,⟨Z2857,(R (R Z7211 u18 18) u82 82),Z2857,Z2857⟩⟩,⟨⟨Z678,Z3823,Z678,Z678⟩,⟨Z1506,(R (R Z4900 u8 8) u56 56),Z1506,Z1506⟩,⟨Z2382,Z6847,Z2382,Z2382⟩,⟨(R (R Z3099 u108 108) u123 123),Z7348,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3270,(R (R Z7645 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),(R Z4176 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5320,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2606,(R (R Z6994 u44 44) u108 108),Z2606,Z2606⟩⟩,⟨⟨(R Z272 u38 38),Z3415,(R (R Z7778 u44 44) u108 108),(R Z272 u38 38)⟩,⟨(R u85 Z1175 85),Z4460,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1899 101),Z5695,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z7118,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3670,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4712 u56 56),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2278 37),Z6758,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2910 u104 104),Z7245,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z704,Z3863,Z704,Z704⟩,⟨Z1530,(R Z5017 u56 56),Z1530,Z1530⟩,⟨Z2420,Z6875,Z2420,Z2420⟩,⟨(R u121 Z3138 121),(R (R Z7377 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3296,Z7675,(R u65 Z68 65)⟩,⟨Z1032,Z4248,Z1032,Z1032⟩,⟨Z1759,Z5381,Z1759,Z1759⟩,⟨Z2649,(R (R Z7021 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z347 u69 69),Z3514,(R (R Z7820 u44 44) u108 108),(R Z347 u69 69)⟩,⟨Z1202,Z4536,Z1202,Z1202⟩,⟨(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R Z5770 u56 56),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40)⟩,⟨Z2784,(R (R Z7152 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z582 16),Z3722,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1402 27),(R Z4777 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z6778,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2946,(R (R Z7274 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z726 16),(R Z3980 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1546,Z5103,Z1546,Z1546⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6898,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3180,(R (R Z7502 u18 18) u82 82),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3312,(R (R Z7715 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4324,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨Z2678,Z7044,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z417 1),Z3570,Z7836,(R u1 Z417 1)⟩,⟨Z1237,Z4588,Z1237,Z1237⟩,⟨Z2135,(R Z5848 u56 56),Z2135,Z2135⟩,⟨(R (R Z2827 u39 39) u56 56),Z7178,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z647,Z3776,Z647,Z647⟩,⟨(R Z1470 u25 25),(R Z4867 u8 8),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2358,Z6827,Z2358,Z2358⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7313 u18 18) u44 44) u82 82) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4040 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1572 27),Z5150,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6921,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3202,(R (R Z7525 u18 18) u82 82),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3246,(R (R Z7554 u18 18) u82 82),(R u1 Z7 1)⟩,⟨Z830,Z4128,Z830,Z830⟩,⟨Z1641,(R Z5204 u56 56),Z1641,Z1641⟩,⟨Z2581,Z6972,Z2581,Z2581⟩⟩,⟨⟨Z189,Z3378,Z7757,Z189⟩,⟨Z1148,Z4412,Z1148,Z1148⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5604 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2699,(R (R Z7089 u18 18) u82 82),Z2699,Z2699⟩⟩,⟨⟨Z500,Z3635,Z500,Z500⟩,⟨Z1345,Z4664,Z1345,Z1345⟩,⟨Z2188,(R (R Z6734 u18 18) u82 82),Z2188,Z2188⟩,⟨Z2889,Z7228,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z682 16),Z3833,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1511,(R Z4917 u56 56),Z1511,Z1511⟩,⟨Z2398,Z6855,Z2398,Z2398⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7355 u44 44) u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3277,Z7649,(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4192,Z999,Z999⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5340,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,Z6998,Z2621,Z2621⟩⟩,⟨⟨(R Z295 u69 69),Z3441,Z7785,(R Z295 u69 69)⟩,⟨Z1180,Z4476,Z1180,Z1180⟩,⟨(R u101 Z1937 101),Z5711,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7124,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3692,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z4728,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),Z6762,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2917 57),Z7252,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z714,Z3874,Z714,Z714⟩,⟨Z1534,Z5066,Z1534,Z1534⟩,⟨Z2428,Z6880,Z2428,Z2428⟩,⟨(R u121 Z3149 121),(R (R Z7381 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3300,Z7688,(R u1 Z90 1)⟩,⟨(R Z1036 u82 82),Z4268,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1763,Z5400,Z1763,Z1763⟩,⟨Z2656,Z7025,Z2656,Z2656⟩⟩,⟨⟨(R Z352 u69 69),Z3538,(R (R Z7824 u44 44) u108 108),(R Z352 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4548,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2064,Z5776,Z2064,Z2064⟩,⟨Z2795,(R (R Z7156 u44 44) u108 108),Z2795,Z2795⟩⟩,⟨⟨(R Z612 u80 80),Z3743,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1422 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,(R (R Z6797 u18 18) u82 82),Z2335,Z2335⟩,⟨(R u57 Z2950 57),Z7279,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z731 16),(R Z3996 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1550,Z5117,Z1550,Z1550⟩,⟨(R u16 Z2451 16),(R (R Z6903 u18 18) u82 82),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3187,(R (R Z7507 u18 18) u82 82),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3316,Z7720,(R u65 Z130 65)⟩,⟨Z1109,Z4340,Z1109,Z1109⟩,⟨(R u40 Z1824 40),(R Z5469 u56 56),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2682,Z7050,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3577,Z7844,(R u65 Z441 65)⟩,⟨Z1242,Z4604,Z1242,Z1242⟩,⟨(R Z2143 u44 44),Z5852,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2832 u39 39),Z7183,(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R Z665 u69 69),Z3786,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2367,Z6833,Z2367,Z2367⟩,⟨(R u121 Z2982 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z776,Z4060,Z776,Z776⟩,⟨(R u91 Z1586 91),(R Z5161 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),Z6927,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3206,(R (R Z7529 u18 18) u82 82),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u123 123),(R (R Z7559 u18 18) u82 82),(R u1 Z16 1)⟩,⟨(R u27 Z938 27),Z4144,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1653 u80 80),Z5253,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2590 u82 82),Z6980,(R Z2590 u82 82),(R Z2590 u82 82)⟩⟩,⟨⟨Z193,Z3385,Z7761,Z193⟩,⟨Z1157,Z4428,Z1157,Z1157⟩,⟨(R u101 Z1889 101),Z5636,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2708 37),(R (R Z7093 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4680 u56 56),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2207,Z6743,Z2207,Z2207⟩,⟨Z2896,Z7233,Z2896,Z2896⟩⟩,⟨⟨(R u16 Z686 16),Z3840,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1516,(R Z4948 u56 56),Z1516,Z1516⟩,⟨(R Z2406 u39 39),(R (R Z6866 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R u57 Z3111 57),Z7360,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3288 u56 56),(R (R Z7667 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z1011 u18 18),Z4212,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1732,Z5360,Z1732,Z1732⟩,⟨Z2632,Z7003,Z2632,Z2632⟩⟩,⟨⟨Z300,Z3449,Z7790,Z300⟩,⟨Z1184,Z4504,Z1184,Z1184⟩,⟨(R u101 Z1941 101),Z5736,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2762,Z7132,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z557 91),Z3708,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R (R Z4747 u8 8) u56 56),Z1394,Z1394⟩,⟨Z2299,Z6769,Z2299,Z2299⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7256,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z718 u80 80),Z3881,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1538,Z5078,Z1538,Z1538⟩,⟨Z2432,Z6885,Z2432,Z2432⟩,⟨Z3160,Z7385,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3304,Z7693,(R u1 Z100 1)⟩,⟨(R u85 Z1069 85),Z4288,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1787 u39 39),(R Z5404 u56 56),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2663,Z7029,Z2663,Z2663⟩⟩,⟨⟨Z391,Z3546,(R (R Z7828 u44 44) u108 108),Z391⟩,⟨Z1229,Z4564,Z1229,Z1229⟩,⟨(R u121 Z2096 121),Z5782,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2802,Z7161,Z2802,Z2802⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3750,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,(R (R Z6802 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u57 Z2954 57),Z7285,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z742,(R Z4012 u8 8),Z742,Z742⟩,⟨(R u27 Z1558 27),Z5131,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6911,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3194,(R (R Z7513 u18 18) u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3333,Z7736,(R Z163 u8 8)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4356 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u40 Z1831 40),Z5509,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2686,Z7058,Z2686,Z2686⟩⟩,⟨⟨Z459,Z3591,Z7851,Z459⟩,⟨Z1246,Z4620,Z1246,Z1246⟩,⟨Z2160,Z6714,Z2160,Z2160⟩,⟨Z2839,Z7187,Z2839,Z2839⟩⟩,⟨⟨(R Z670 u69 69),Z3792,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1493 85),(R Z4886 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2372,Z6837,Z2372,Z2372⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7336 u44 44) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z783 16),Z4076,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1596 91),Z5175,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,Z6931,Z2547,Z2547⟩,⟨Z3210,(R (R Z7534 u18 18) u82 82),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3264,(R (R Z7566 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4160,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1657 u80 80),Z5276,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2594,Z6988,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3401,Z7766,Z247⟩,⟨(R Z1169 u21 21),Z4444,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1894 101),Z5688,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),Z7112,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z511,Z3658,Z511,Z511⟩,⟨(R u27 Z1363 27),(R Z4696 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6748,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R Z2906 u104 104),Z7239,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z690,Z3859,Z690,Z690⟩,⟨Z1523,Z4995,Z1523,Z1523⟩,⟨Z2414,Z6870,Z2414,Z2414⟩,⟨(R u57 Z3123 57),Z7366,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3292,(R (R Z7671 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z1015 u18 18),Z4228,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1737 u38 38),Z5376,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2644 u123 123),(R (R Z7017 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z331,Z3475,Z7794,Z331⟩,⟨Z1193,Z4520,Z1193,Z1193⟩,⟨(R u101 Z1998 101),(R Z5749 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7140,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u16 Z566 16),Z3716,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u27 Z1398 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z6774,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2939 121),Z7262,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z722,Z3885,Z722,Z722⟩,⟨Z1542,Z5083,Z1542,Z1542⟩,⟨(R u40 Z2437 40),Z6891,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3174,Z7389,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3308,Z7703,(R u65 Z115 65)⟩,⟨(R u85 Z1077 85),Z4304,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨Z2674,Z7035,Z2674,Z2674⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3564,(R (R Z7832 u44 44) u108 108),(R (R Z404 u80 80) u104 104)⟩,⟨Z1233,Z4580,Z1233,Z1233⟩,⟨Z2112,(R Z5819 u56 56),Z2112,Z2112⟩,⟨Z2806,Z7170,Z2806,Z2806⟩⟩,⟨⟨Z639,Z3757,Z639,Z639⟩,⟨(R u91 Z1430 91),(R Z4862 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),Z6819,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z766,(R Z4028 u8 8),Z766,Z766⟩,⟨(R u27 Z1565 27),Z5138,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6915,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3198,(R (R Z7519 u18 18) u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z172,Z3351,(R (R Z7748 u44 44) u108 108),Z172⟩,⟨(R u85 Z1129 85),Z4372,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1847,(R Z5547 u56 56),Z1847,Z1847⟩,⟨Z2690,Z7064,Z2690,Z2690⟩⟩,⟨⟨Z478,Z3599,Z478,Z478⟩,⟨Z1250,Z4640,Z1250,Z1250⟩,⟨(R Z2164 u108 108),(R (R Z6724 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2853,(R (R Z7206 u18 18) u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z674 16),Z3811,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1502,(R Z4895 u8 8),Z1502,Z1502⟩,⟨Z2378,Z6843,Z2378,Z2378⟩,⟨(R (R Z3077 u44 44) u59 59),Z7343,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z790 16),Z4096,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1609 16),Z5180,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2562,(R (R Z6950 u18 18) u82 82),Z2562,Z2562⟩,⟨(R Z3232 u59 59),(R (R Z7538 u18 18) u82 82),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3239,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R u16 (R Z801 u8 8) 16),Z4116,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z5191,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2573,(R (R Z6956 u18 18) u82 82),Z2573,Z2573⟩⟩,⟨⟨Z186,Z3373,(R (R Z7753 u44 44) u108 108),Z186⟩,⟨Z1137,Z4400,Z1137,Z1137⟩,⟨(R (R Z1866 u104 104) u108 108),Z5595,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2696,(R (R Z7085 u18 18) u82 82),Z2696,Z2696⟩⟩,⟨⟨Z495,Z3620,Z495,Z495⟩,⟨(R (R Z1329 u18 18) u25 25),(R Z4657 u56 56),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R Z2169 u108 108),Z6729,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2858,(R (R Z7212 u18 18) u82 82),Z2858,Z2858⟩⟩,⟨⟨Z679,Z3824,Z679,Z679⟩,⟨Z1507,Z4909,Z1507,Z1507⟩,⟨Z2388,(R (R Z6849 u44 44) u108 108),Z2388,Z2388⟩,⟨(R Z3100 u123 123),Z7349,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3271,Z7646,(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4180,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5323 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2613,Z6995,Z2613,Z2613⟩⟩,⟨⟨Z287,Z3417,(R (R Z7779 u44 44) u108 108),Z287⟩,⟨(R u85 Z1176 85),Z4464,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),Z5699,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z7119,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3689,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),(R Z4716 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6759,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2911 u104 104),Z7248,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z705,Z3864,Z705,Z705⟩,⟨Z1531,Z5020,Z1531,Z1531⟩,⟨Z2421,Z6876,Z2421,Z2421⟩,⟨(R u121 Z3142 121),(R (R Z7378 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3297,Z7676,(R u65 Z70 65)⟩,⟨Z1033,Z4252,Z1033,Z1033⟩,⟨Z1760,Z5383,Z1760,Z1760⟩,⟨Z2650,Z7022,Z2650,Z2650⟩⟩,⟨⟨(R Z348 u69 69),Z3515,(R (R Z7821 u44 44) u108 108),(R Z348 u69 69)⟩,⟨Z1203,(R Z4539 u56 56),Z1203,Z1203⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z5773,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨Z2790,(R (R Z7153 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R Z589 u44 44),Z3724,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1403 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R (R Z6794 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2947 57),(R (R Z7275 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z727 16),(R Z3984 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1547,Z5108,Z1547,Z1547⟩,⟨(R u16 Z2445 16),Z6899,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3181,(R (R Z7503 u18 18) u82 82),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3313,(R (R Z7716 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4328,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u40 Z1819 40),(R Z5460 u56 56),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2679,(R (R Z7046 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨(R Z429 u25 25),Z3572,Z7837,(R Z429 u25 25)⟩,⟨Z1239,Z4592,Z1239,Z1239⟩,⟨Z2136,(R Z5849 u56 56),Z2136,Z2136⟩,⟨(R (R Z2829 u39 39) u56 56),Z7179,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z654,Z3778,Z654,Z654⟩,⟨(R u85 Z1475 85),(R Z4870 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2359,Z6829,Z2359,Z2359⟩,⟨(R u121 Z2979 121),(R (R Z7314 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4044 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1580 91),(R Z5153 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z6922,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3203,(R (R Z7526 u18 18) u82 82),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3247,(R (R Z7555 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4132,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1643,(R Z5231 u56 56),Z1643,Z1643⟩,⟨Z2584,Z6973,Z2584,Z2584⟩⟩,⟨⟨Z190,Z3380,Z7758,Z190⟩,⟨Z1154,Z4416,Z1154,Z1154⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5613 u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2700,(R (R Z7090 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z501,Z3637,Z501,Z501⟩,⟨Z1349,Z4668,Z1349,Z1349⟩,⟨(R (R Z2193 u44 44) u59 59),Z6736,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2890,Z7229,Z2890,Z2890⟩⟩,⟨⟨(R u16 Z683 16),Z3835,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1512,Z4925,Z1512,Z1512⟩,⟨Z2401,(R (R Z6863 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3105,Z7356,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3280,Z7650,Z35⟩,⟨Z1006,Z4196,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5341,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,Z6999,Z2623,Z2623⟩⟩,⟨⟨(R Z296 u69 69),Z3443,Z7786,(R Z296 u69 69)⟩,⟨Z1181,Z4488,Z1181,Z1181⟩,⟨(R u101 Z1938 101),Z5716,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2753,Z7125,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z550 91),Z3694,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z4732,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z6763,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2923 57),Z7253,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z715,Z3875,Z715,Z715⟩,⟨Z1535,(R Z5069 u56 56),Z1535,Z1535⟩,⟨Z2429,Z6881,Z2429,Z2429⟩,⟨(R u121 Z3150 121),(R (R Z7382 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3301,(R (R Z7690 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z1037 u82 82),Z4272,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2657,Z7026,Z2657,Z2657⟩⟩,⟨⟨Z380,Z3539,(R (R Z7825 u44 44) u108 108),Z380⟩,⟨(R (R Z1225 u8 8) u56 56),Z4552,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),Z5778,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2797,(R (R Z7157 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3745,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2336,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z2336,Z2336⟩,⟨(R u57 Z2951 57),Z7280,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4000 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1552,Z5124,Z1552,Z1552⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6906,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3188,(R (R Z7509 u18 18) u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z141,Z3317,Z7721,Z141⟩,⟨Z1110,Z4344,Z1110,Z1110⟩,⟨(R u40 Z1825 40),Z5472,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2683,Z7051,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z443 65),Z3578,Z7846,(R u65 Z443 65)⟩,⟨Z1243,(R Z4608 u56 56),Z1243,Z1243⟩,⟨Z2148,(R Z5853 u56 56),Z2148,Z2148⟩,⟨Z2833,Z7184,Z2833,Z2833⟩⟩,⟨⟨(R Z666 u69 69),Z3787,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,(R Z4883 u8 8),Z1483,Z1483⟩,⟨Z2368,Z6834,Z2368,Z2368⟩,⟨Z2998,(R (R Z7318 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u16 Z778 16),Z4064,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1590 91),Z5172,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z6928,Z2537,Z2537⟩,⟨Z3207,(R (R Z7530 u18 18) u82 82),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3260 u123 123),(R (R Z7560 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),Z4148,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z5255,Z1654,Z1654⟩,⟨(R Z2591 u82 82),Z6982,(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3386,Z7762,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z4432,Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z5656,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2712 37),(R (R Z7094 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z508,Z3644,Z508,Z508⟩,⟨(R Z1356 u89 89),Z4684,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2214,Z6745,Z2214,Z2214⟩,⟨Z2898,Z7235,Z2898,Z2898⟩⟩,⟨⟨(R u16 Z687 16),Z3841,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1517,Z4979,Z1517,Z1517⟩,⟨(R Z2407 u39 39),(R (R Z6867 u44 44) u108 108),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u57 Z3112 57),Z7361,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3289 u56 56),(R (R Z7668 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z1012 u18 18),Z4216,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1733 u38 38),Z5363,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2639,Z7004,Z2639,Z2639⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3469,Z7791,(R (R Z322 u8 8) u39 39)⟩,⟨(R u85 Z1186 85),Z4508,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1995 101),Z5737,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2771,Z7135,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z558 91),Z3710,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z4751 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z6770,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2931 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z719 u80 80),Z3882,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1539,Z5079,Z1539,Z1539⟩,⟨Z2433,(R (R Z6887 u18 18) u82 82),Z2433,Z2433⟩,⟨Z3166,Z7386,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3305,Z7694,(R u1 Z101 1)⟩,⟨(R u85 Z1070 85),Z4292,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1788 u39 39),Z5405,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,Z7030,Z2667,Z2667⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3550,(R (R Z7829 u44 44) u108 108),(R (R Z401 u80 80) u104 104)⟩,⟨Z1230,Z4568,Z1230,Z1230⟩,⟨(R u121 Z2100 121),(R Z5784 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2803,Z7162,Z2803,Z2803⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3752,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R (R Z6803 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u57 Z2955 57),Z7288,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,(R Z4016 u8 8),Z761,Z761⟩,⟨(R u27 Z1559 27),Z5133,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6912,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3195,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3337,Z7737,(R Z164 u8 8)⟩,⟨(R u85 Z1123 85),Z4360,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨Z2687,Z7059,Z2687,Z2687⟩⟩,⟨⟨Z471,Z3593,Z471,Z471⟩,⟨Z1247,Z4624,Z1247,Z1247⟩,⟨Z2161,Z6715,Z2161,Z2161⟩,⟨Z2840,(R (R Z7203 u18 18) u82 82),Z2840,Z2840⟩⟩,⟨⟨Z671,Z3799,Z671,Z671⟩,⟨(R Z1496 u89 89),(R (R Z4890 u8 8) u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2374,Z6839,Z2374,Z2374⟩,⟨(R Z3074 u59 59),Z7337,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R u16 Z784 16),Z4080,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1597 91),Z5176,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2553,(R (R Z6947 u18 18) u82 82),Z2553,Z2553⟩,⟨Z3211,(R (R Z7535 u18 18) u82 82),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3265,(R (R Z7636 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4164,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1658 u80 80),(R Z5294 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2597,Z6989,Z2597,Z2597⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3403,Z7767,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),Z4448,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1895 101),(R Z5689 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),Z7113,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨(R u27 Z1364 27),Z4700,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6750 u18 18) u82 82),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2907,(R (R Z7241 u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨Z691,Z3860,Z691,Z691⟩,⟨Z1527,Z4997,Z1527,Z1527⟩,⟨Z2415,Z6871,Z2415,Z2415⟩,⟨(R u121 Z3132 121),Z7367,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3293,(R (R Z7672 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1021,Z4232,Z1021,Z1021⟩,⟨Z1749,Z5377,Z1749,Z1749⟩,⟨(R Z2645 u123 123),(R (R Z7018 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z334,Z3508,Z7796,Z334⟩,⟨Z1194,Z4524,Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z5760,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2778 u38 38),Z7142,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u16 Z570 16),Z3718,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1399 27),(R Z4765 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z6775,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2940 121),Z7263,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z723 u80 80),Z3886,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1543,(R Z5084 u56 56),Z1543,Z1543⟩,⟨Z2438,(R (R Z6894 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3175,Z7390,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3309,(R (R Z7712 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u85 Z1079 85),Z4308,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨Z2675,(R (R Z7039 u18 18) u82 82),Z2675,Z2675⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3566,Z7833,(R (R Z405 u80 80) u104 104)⟩,⟨Z1234,Z4584,Z1234,Z1234⟩,⟨Z2117,(R Z5839 u56 56),Z2117,Z2117⟩,⟨Z2817,(R (R Z7174 u18 18) u82 82),Z2817,Z2817⟩⟩,⟨⟨Z640,Z3763,Z640,Z640⟩,⟨Z1446,(R Z4863 u8 8),Z1446,Z1446⟩,⟨(R Z2354 u38 38),(R (R Z6822 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7309 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z768,(R Z4032 u8 8),Z768,Z768⟩,⟨(R u27 Z1566 27),Z5141,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z6916,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3199,(R (R Z7520 u18 18) u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z173,Z3352,(R (R Z7749 u44 44) u108 108),Z173⟩,⟨(R u85 Z1130 85),Z4380,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1848,Z5550,Z1848,Z1848⟩,⟨Z2691,Z7065,Z2691,Z2691⟩⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,⟨Z1251,Z4644,Z1251,Z1251⟩,⟨(R Z2165 u108 108),Z6725,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2854,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z675 16),Z3816,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1503,(R Z4896 u8 8),Z1503,Z1503⟩,⟨Z2379,Z6844,Z2379,Z2379⟩,⟨Z3089,Z7344,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z793 16),Z4100,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1618 16),Z5184,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2563 u18 18),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R Z3233 u59 59),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3240,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4120,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1626 16),Z5192,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2578,(R (R Z6957 u18 18) u82 82),Z2578,Z2578⟩⟩,⟨⟨Z187,Z3375,Z7754,Z187⟩,⟨Z1141,Z4404,Z1141,Z1141⟩,⟨(R Z1867 u104 104),Z5596,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2697,(R (R Z7086 u18 18) u82 82),Z2697,Z2697⟩⟩,⟨⟨Z497,Z3632,Z497,Z497⟩,⟨(R Z1330 u25 25),(R Z4659 u56 56),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2170,Z6731,Z2170,Z2170⟩,⟨Z2886,(R (R Z7213 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨Z680,Z3825,Z680,Z680⟩,⟨Z1509,Z4911,Z1509,Z1509⟩,⟨Z2389,Z6850,Z2389,Z2389⟩,⟨(R (R Z3101 u108 108) u123 123),Z7350,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3274,Z7647,(R u65 Z32 65)⟩,⟨Z989,Z4184,Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5328,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2616 u59 59),Z6996,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z289,Z3420,(R (R Z7780 u44 44) u108 108),Z289⟩,⟨(R u85 Z1177 85),Z4468,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5705,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7121 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3690,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z4720 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6760,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2915 57),(R (R Z7250 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨Z1532,(R Z5038 u56 56),Z1532,Z1532⟩,⟨Z2424,Z6877,Z2424,Z2424⟩,⟨(R u121 Z3143 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z88,Z3298,Z7680,Z88⟩,⟨Z1034,Z4260,Z1034,Z1034⟩,⟨Z1761,Z5388,Z1761,Z1761⟩,⟨Z2651,Z7023,Z2651,Z2651⟩⟩,⟨⟨(R Z349 u69 69),Z3530,(R (R Z7822 u44 44) u108 108),(R Z349 u69 69)⟩,⟨Z1206,(R Z4540 u56 56),Z1206,Z1206⟩,⟨(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),Z5774,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨Z2792,(R (R Z7154 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z593,Z3739,Z593,Z593⟩,⟨(R u27 Z1404 27),(R Z4789 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R (R Z6795 u18 18) u82 82),Z2325,Z2325⟩,⟨(R u57 Z2948 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z728 16),(R Z3988 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1548,Z5115,Z1548,Z1548⟩,⟨(R u40 Z2449 40),Z6900,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3183,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3314,(R (R Z7717 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4332,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1821,Z5461,Z1821,Z1821⟩,⟨Z2680,Z7048,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3574,Z7840,(R u65 Z434 65)⟩,⟨Z1240,Z4596,Z1240,Z1240⟩,⟨(R Z2139 u44 44),Z5850,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7181 u44 44) u108 108),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z656,Z3780,Z656,Z656⟩,⟨Z1477,(R Z4871 u8 8),Z1477,Z1477⟩,⟨Z2361,Z6830,Z2361,Z2361⟩,⟨(R u121 Z2980 121),(R (R Z7315 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4048 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1584 91),Z5155,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3204,(R (R Z7527 u18 18) u82 82),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3251,(R (R Z7556 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4136,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1647,Z5235,Z1647,Z1647⟩,⟨Z2588,(R (R Z6975 u44 44) u108 108),Z2588,Z2588⟩⟩,⟨⟨Z191,Z3382,Z7759,Z191⟩,⟨Z1155,Z4420,Z1155,Z1155⟩,⟨(R u37 Z1885 37),Z5616,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),(R (R Z7091 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z504,Z3639,Z504,Z504⟩,⟨Z1352,Z4672,Z1352,Z1352⟩,⟨(R (R Z2194 u44 44) u59 59),Z6738,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2892,(R (R Z7231 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u16 Z684 16),Z3837,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1513,(R Z4933 u56 56),Z1513,Z1513⟩,⟨(R Z2403 u39 39),(R (R Z6864 u44 44) u108 108),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u57 Z3106 57),Z7357,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3283,(R (R Z7653 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1008,Z4204,Z1008,Z1008⟩,⟨Z1712,Z5356,Z1712,Z1712⟩,⟨Z2626,Z7000,Z2626,Z2626⟩⟩,⟨⟨(R Z297 u69 69),Z3446,Z7787,(R Z297 u69 69)⟩,⟨Z1182,Z4496,Z1182,Z1182⟩,⟨(R u101 Z1939 101),(R Z5734 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2758,Z7126,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z554 91),Z3696,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z4741 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2294 37),(R (R Z6765 u18 18) u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2924 57),Z7254,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z716,Z3879,Z716,Z716⟩,⟨Z1536,Z5074,Z1536,Z1536⟩,⟨Z2430,Z6882,Z2430,Z2430⟩,⟨Z3155,Z7383,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3302,Z7691,(R u1 Z92 1)⟩,⟨(R Z1038 u82 82),Z4276,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1773,Z5402,Z1773,Z1773⟩,⟨Z2661,Z7027,Z2661,Z2661⟩⟩,⟨⟨Z382,Z3540,(R (R Z7826 u44 44) u108 108),Z382⟩,⟨(R (R Z1226 u8 8) u56 56),Z4556,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2070 57),(R Z5779 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2800,Z7158,Z2800,Z2800⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3746,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,(R (R Z6800 u18 18) u82 82),Z2341,Z2341⟩,⟨(R u57 Z2952 57),Z7282,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4004 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1553,Z5125,Z1553,Z1553⟩,⟨Z2464,Z6907,Z2464,Z2464⟩,⟨Z3192,(R (R Z7510 u18 18) u82 82),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z161,Z3322,(R (R Z7734 u44 44) u108 108),Z161⟩,⟨Z1111,Z4348,Z1111,Z1111⟩,⟨Z1828,(R Z5490 u56 56),Z1828,Z1828⟩,⟨Z2684,Z7052,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z450 65),Z3579,Z7848,(R u65 Z450 65)⟩,⟨Z1244,Z4612,Z1244,Z1244⟩,⟨Z2150,Z5854,Z2150,Z2150⟩,⟨Z2834,Z7185,Z2834,Z2834⟩⟩,⟨⟨(R Z668 u69 69),Z3789,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),(R Z4884 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2369,Z6835,Z2369,Z2369⟩,⟨Z3052,(R (R Z7319 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z780 16),Z4068,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1591 91),Z5173,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z6929,Z2541,Z2541⟩,⟨Z3208,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3262 u123 123),(R (R Z7564 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4152,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1655 u80 80),Z5261,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2592 u82 82),(R (R Z6985 u44 44) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3388,Z7764,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,Z4436,Z1167,Z1167⟩,⟨(R u101 Z1891 101),(R Z5659 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),Z7108,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z509,Z3645,Z509,Z509⟩,⟨(R (R Z1357 u82 82) u89 89),Z4688,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6746,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2900,Z7236,Z2900,Z2900⟩⟩,⟨⟨Z688,Z3854,Z688,Z688⟩,⟨Z1518,Z4988,Z1518,Z1518⟩,⟨Z2409,(R (R Z6868 u44 44) u108 108),Z2409,Z2409⟩,⟨(R u57 Z3117 57),(R (R Z7363 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3290 u56 56),(R (R Z7669 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z1013 u18 18),Z4220,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1734 u38 38),Z5366,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2641 u123 123),Z7006,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3470,Z7792,(R (R Z323 u8 8) u39 39)⟩,⟨(R u85 Z1188 85),Z4512,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1996 101),(R Z5747 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7136,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3712,Z560,Z560⟩,⟨(R u27 Z1396 27),(R Z4758 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2932 121),Z7259,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z720 u80 80),Z3883,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1540,Z5081,Z1540,Z1540⟩,⟨Z2434,Z6889,Z2434,Z2434⟩,⟨Z3172,Z7387,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3306,Z7695,(R u1 Z103 1)⟩,⟨(R u85 Z1072 85),Z4296,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1811,(R Z5408 u56 56),Z1811,Z1811⟩,⟨(R Z2670 u56 56),Z7033,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z402 u104 104),Z3551,(R (R Z7830 u44 44) u108 108),(R Z402 u104 104)⟩,⟨Z1231,Z4572,Z1231,Z1231⟩,⟨(R u121 Z2102 121),(R Z5785 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2804,Z7163,Z2804,Z2804⟩⟩,⟨⟨Z618,Z3754,Z618,Z618⟩,⟨(R u91 Z1428 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),(R (R Z6804 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2956 57),Z7289,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z764,(R Z4020 u8 8),Z764,Z764⟩,⟨(R u27 Z1560 27),Z5135,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6913,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3196,(R (R Z7516 u18 18) u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3339,Z7739,(R Z166 u8 8)⟩,⟨(R u85 Z1124 85),Z4364,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u40 Z1837 40),Z5529,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2688,(R (R Z7061 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z472,Z3594,Z472,Z472⟩,⟨Z1248,Z4628,Z1248,Z1248⟩,⟨Z2162,(R (R Z6717 u18 18) u82 82),Z2162,Z2162⟩,⟨Z2841,(R (R Z7204 u18 18) u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z672 16),Z3809,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1500,(R Z4892 u8 8),Z1500,Z1500⟩,⟨Z2376,(R (R Z6841 u44 44) u108 108),Z2376,Z2376⟩,⟨(R (R Z3075 u44 44) u59 59),Z7338,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z787 16),Z4084,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1598 91),Z5177,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2555,(R (R Z6948 u18 18) u82 82),Z2555,Z2555⟩,⟨Z3219,(R (R Z7536 u18 18) u82 82),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3267,Z7640,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4168,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5299 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,Z6990,Z2600,Z2600⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3412,(R (R Z7776 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1173,Z4452,Z1173,Z1173⟩,⟨(R u101 Z1896 101),Z5690,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),Z7115,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3663,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1365 27),Z4704,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2222 u123 123),Z6753,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R Z2908 u104 104),Z7242,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z702,Z3861,Z702,Z702⟩,⟨Z1528,Z4999,Z1528,Z1528⟩,⟨Z2416,Z6872,Z2416,Z2416⟩,⟨(R u121 Z3136 121),Z7368,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3294,Z7673,(R u65 Z65 65)⟩,⟨Z1022,(R Z4240 u56 56),Z1022,Z1022⟩,⟨Z1752,(R Z5378 u56 56),Z1752,Z1752⟩,⟨(R Z2646 u123 123),(R (R Z7019 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z335,Z3509,(R (R Z7818 u44 44) u108 108),Z335⟩,⟨Z1199,Z4528,Z1199,Z1199⟩,⟨(R u101 Z2000 101),Z5767,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7143,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u16 Z576 16),Z3719,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1400 27),(R Z4766 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z6776,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),Z7264,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z3891,Z724,Z724⟩,⟨Z1544,Z5085,Z1544,Z1544⟩,⟨(R u16 Z2439 16),Z6895,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3178,Z7392,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3310,(R (R Z7713 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4312,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1815,Z5436,Z1815,Z1815⟩,⟨Z2676,Z7041,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z411 1),Z3568,Z7834,(R u1 Z411 1)⟩,⟨Z1235,Z4585,Z1235,Z1235⟩,⟨Z2122,(R Z5843 u56 56),Z2122,Z2122⟩,⟨Z2821,Z7176,Z2821,Z2821⟩⟩,⟨⟨Z642,Z3773,Z642,Z642⟩,⟨Z1447,(R (R Z4864 u8 8) u56 56),Z1447,Z1447⟩,⟨(R Z2355 u38 38),Z6824,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2976 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,(R (R Z4035 u8 8) u56 56),Z770,Z770⟩,⟨(R u27 Z1570 27),(R Z5144 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),(R (R Z6918 u18 18) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3200,(R (R Z7522 u18 18) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z183,Z3353,(R (R Z7750 u44 44) u108 108),Z183⟩,⟨(R u85 Z1131 85),Z4384,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1854,(R Z5568 u56 56),Z1854,Z1854⟩,⟨Z2692,Z7067,Z2692,Z2692⟩⟩,⟨⟨Z481,Z3615,Z481,Z481⟩,⟨Z1252,Z4648,Z1252,Z1252⟩,⟨(R Z2166 u108 108),Z6726,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2855,(R (R Z7209 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z676,Z3817,Z676,Z676⟩,⟨Z1504,(R (R Z4898 u8 8) u56 56),Z1504,Z1504⟩,⟨Z2380,Z6845,Z2380,Z2380⟩,⟨Z3091,(R (R Z7346 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u16 Z796 16),(R Z4107 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1620 16),(R Z5187 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2565 u18 18),(R (R Z6953 u18 18) u82 82),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R Z3234 u59 59),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,(R (R Z7552 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4124,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1628,Z5196,Z1628,Z1628⟩,⟨Z2579,(R (R Z6958 u18 18) u82 82),Z2579,Z2579⟩⟩,⟨⟨Z188,Z3376,Z7755,Z188⟩,⟨(R Z1147 u82 82),(R Z4408 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z1868 u108 108),Z5601,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2698,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z2698,Z2698⟩⟩,⟨⟨Z498,Z3633,Z498,Z498⟩,⟨(R (R Z1331 u18 18) u25 25),(R Z4660 u56 56),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2181,Z6732,Z2181,Z2181⟩,⟨Z2887,(R (R Z7214 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨Z681,Z3830,Z681,Z681⟩,⟨Z1510,Z4914,Z1510,Z1510⟩,⟨Z2392,Z6851,Z2392,Z2392⟩,⟨(R (R Z3102 u108 108) u123 123),Z7353,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3276,Z7648,(R u65 Z33 65)⟩,⟨Z995,Z4188,Z995,Z995⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5333,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2618 u59 59),Z6997,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R Z294 u69 69),Z3437,(R (R Z7781 u44 44) u108 108),(R Z294 u69 69)⟩,⟨(R u85 Z1178 85),Z4472,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1936 101),Z5710,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7122,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3691,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z4724,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6761,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2916 57),Z7251,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z707,Z3868,Z707,Z707⟩,⟨Z1533,Z5061,Z1533,Z1533⟩,⟨Z2427,Z6879,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R (R Z7380 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3299,Z7685,(R u1 Z89 1)⟩,⟨Z1035,Z4264,Z1035,Z1035⟩,⟨Z1762,(R Z5399 u56 56),Z1762,Z1762⟩,⟨Z2655,Z7024,Z2655,Z2655⟩⟩,⟨⟨(R Z350 u69 69),Z3536,(R (R Z7823 u44 44) u108 108),(R Z350 u69 69)⟩,⟨Z1212,Z4544,Z1212,Z1212⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R Z5775 u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨Z2794,(R (R Z7155 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z605,Z3742,Z605,Z605⟩,⟨(R u91 Z1421 91),(R Z4792 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6796 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u57 Z2949 57),Z7278,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z729 16),(R Z3992 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1549,Z5116,Z1549,Z1549⟩,⟨(R u40 (R u16 Z2450 16) 40),Z6901,(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3186,(R (R Z7506 u18 18) u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3315,Z7719,(R u65 Z129 65)⟩,⟨Z1095,Z4336,Z1095,Z1095⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨Z2681,Z7049,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3575,Z7841,(R u65 Z437 65)⟩,⟨Z1241,Z4600,Z1241,Z1241⟩,⟨(R Z2140 u44 44),Z5851,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7182,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z660,Z3784,Z660,Z660⟩,⟨(R u85 Z1481 85),(R Z4876 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2365,(R (R Z6832 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u121 Z2981 121),(R (R Z7316 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4052,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1585 91),Z5156,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z6926,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3205,(R (R Z7528 u18 18) u82 82),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u123 123),(R (R Z7558 u18 18) u82 82),(R u1 Z11 1)⟩,⟨Z936,Z4140,Z936,Z936⟩,⟨Z1650,Z5251,Z1650,Z1650⟩,⟨(R Z2589 u82 82),Z6977,(R Z2589 u82 82),(R Z2589 u82 82)⟩⟩,⟨⟨Z192,Z3384,Z7760,Z192⟩,⟨Z1156,Z4424,Z1156,Z1156⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z5634 u56 56),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u37 Z2706 37),(R (R Z7092 u18 18) u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z506,Z3641,Z506,Z506⟩,⟨(R (R Z1354 u82 82) u89 89),Z4676,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6741 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2894,Z7232,Z2894,Z2894⟩⟩,⟨⟨(R u16 Z685 16),Z3839,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1515,Z4940,Z1515,Z1515⟩,⟨(R Z2404 u39 39),(R (R Z6865 u44 44) u108 108),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R u57 Z3110 57),Z7359,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3285 u56 56),Z7656,(R u1 Z37 1)⟩,⟨Z1009,Z4208,Z1009,Z1009⟩,⟨Z1726,Z5358,Z1726,Z1726⟩,⟨Z2630,(R (R Z7002 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R Z298 u69 69),Z3447,Z7788,(R Z298 u69 69)⟩,⟨Z1183,(R Z4500 u56 56),Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z5735,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2760,(R (R Z7130 u44 44) u108 108),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z555 91),Z3707,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4744 u8 8),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2296 37),Z6768,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2926 57),Z7255,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z717,Z3880,Z717,Z717⟩,⟨Z1537,Z5076,Z1537,Z1537⟩,⟨Z2431,Z6884,Z2431,Z2431⟩,⟨Z3158,Z7384,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3303,Z7692,(R u1 Z99 1)⟩,⟨(R Z1041 u82 82),Z4280,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1786 u39 39),Z5403,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2662,Z7028,Z2662,Z2662⟩⟩,⟨⟨Z385,Z3545,(R (R Z7827 u44 44) u108 108),Z385⟩,⟨(R (R Z1227 u8 8) u56 56),Z4560,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z5780,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2801,Z7159,Z2801,Z2801⟩⟩,⟨⟨(R Z615 u108 108),Z3749,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1425 91),(R Z4831 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,(R (R Z6801 u18 18) u82 82),Z2342,Z2342⟩,⟨(R u57 Z2953 57),Z7283,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,(R Z4008 u8 8),Z739,Z739⟩,⟨(R u27 Z1554 27),Z5127,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6910 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3193,(R (R Z7512 u18 18) u82 82),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3326,Z7735,(R Z162 u8 8)⟩,⟨Z1115,Z4352,Z1115,Z1115⟩,⟨(R u40 Z1830 40),Z5492,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2685,(R (R Z7054 u18 18) u82 82),Z2685,Z2685⟩⟩,⟨⟨(R Z455 u89 89),Z3589,Z7850,(R Z455 u89 89)⟩,⟨Z1245,Z4616,Z1245,Z1245⟩,⟨Z2152,(R Z5870 u56 56),Z2152,Z2152⟩,⟨Z2837,Z7186,Z2837,Z2837⟩⟩,⟨⟨(R Z669 u69 69),Z3791,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1488 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2371,Z6836,Z2371,Z2371⟩,⟨Z3070,Z7333,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z781 16),Z4072,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1592 91),(R Z5174 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2544,Z6930,Z2544,Z2544⟩,⟨Z3209,(R (R Z7533 u18 18) u82 82),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u123 123),(R (R Z7565 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4156,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1656 u80 80),(R Z5264 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2593 u82 82),Z6986,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3390,Z7765,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,Z4440,Z1168,Z1168⟩,⟨(R u101 Z1892 101),Z5671,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2722 u21 21),(R (R Z7111 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z510,Z3649,Z510,Z510⟩,⟨(R (R Z1358 u82 82) u89 89),Z4692,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6747,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2903,Z7238,Z2903,Z2903⟩⟩,⟨⟨Z689,Z3858,Z689,Z689⟩,⟨Z1519,Z4990,Z1519,Z1519⟩,⟨Z2411,Z6869,Z2411,Z2411⟩,⟨(R u57 Z3118 57),Z7365,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3291,(R (R Z7670 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1014,Z4224,Z1014,Z1014⟩,⟨(R Z1735 u38 38),Z5375,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2642 u123 123),(R (R Z7016 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3472,Z7793,(R (R Z324 u8 8) u39 39)⟩,⟨(R u85 Z1190 85),Z4516,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1997 101),(R Z5748 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7138 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3713,Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z4761 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z6773,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2933 121),Z7260,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z721 u80 80),Z3884,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1541,Z5082,Z1541,Z1541⟩,⟨Z2435,Z6890,Z2435,Z2435⟩,⟨Z3173,Z7388,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3307,(R (R Z7698 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u85 Z1073 85),(R Z4300 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1812,Z5409,Z1812,Z1812⟩,⟨(R Z2673 u56 56),Z7034,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3563,(R (R Z7831 u44 44) u108 108),(R (R Z403 u80 80) u104 104)⟩,⟨Z1232,(R Z4576 u56 56),Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5788,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2805,Z7167,Z2805,Z2805⟩⟩,⟨⟨Z621,Z3756,Z621,Z621⟩,⟨(R u91 Z1429 91),(R Z4861 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2351 u38 38),(R (R Z6805 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),Z7290,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,(R Z4024 u8 8),Z765,Z765⟩,⟨(R u27 Z1564 27),Z5136,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6914,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3197,(R (R Z7518 u18 18) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3341,Z7740,(R Z167 u8 8)⟩,⟨(R u85 Z1125 85),Z4368,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1842 u44 44),Z5545,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2689,Z7062,Z2689,Z2689⟩⟩,⟨⟨Z475,Z3596,Z475,Z475⟩,⟨Z1249,(R Z4636 u56 56),Z1249,Z1249⟩,⟨Z2163,Z6722,Z2163,Z2163⟩,⟨Z2850,(R (R Z7205 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z673 16),Z3810,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1501,(R (R Z4894 u8 8) u56 56),Z1501,Z1501⟩,⟨Z2377,Z6842,Z2377,Z2377⟩,⟨(R (R Z3076 u44 44) u59 59),Z7341,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z789 16),Z4088,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z5178,Z1606,Z1606⟩,⟨Z2558,(R (R Z6949 u18 18) u82 82),Z2558,Z2558⟩,⟨Z3220,(R (R Z7537 u18 18) u82 82),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3268,Z7643,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4172,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5309 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2604,Z6992,Z2604,Z2604⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3413,(R (R Z7777 u44 44) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1174 u21 21),(R Z4456 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1898 101),Z5691,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7116,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3666,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z4708,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2276,(R (R Z6757 u44 44) u108 108),Z2276,Z2276⟩,⟨(R Z2909 u104 104),Z7244,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z703,Z3862,Z703,Z703⟩,⟨Z1529,(R Z5008 u56 56),Z1529,Z1529⟩,⟨Z2418,Z6873,Z2418,Z2418⟩,⟨(R u121 Z3137 121),Z7369,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3295,Z7674,(R u65 Z66 65)⟩,⟨Z1025,Z4244,Z1025,Z1025⟩,⟨Z1755,Z5379,Z1755,Z1755⟩,⟨Z2647,(R (R Z7020 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z336,Z3512,(R (R Z7819 u44 44) u108 108),Z336⟩,⟨Z1201,Z4532,Z1201,Z1201⟩,⟨(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z5768,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56)⟩,⟨Z2781,Z7144,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z577 16),Z3721,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1401 27),(R Z4767 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z6777,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7272 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u16 Z725 16),(R Z3976 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1545,Z5086,Z1545,Z1545⟩,⟨(R u40 Z2443 40),Z6896,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3179,Z7395,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3311,(R (R Z7714 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4320,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1817,Z5447,Z1817,Z1817⟩,⟨Z2677,Z7043,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z415 1),Z3569,Z7835,(R u1 Z415 1)⟩,⟨Z1236,Z4587,Z1236,Z1236⟩,⟨Z2134,(R Z5847 u56 56),Z2134,Z2134⟩,⟨Z2824,Z7177,Z2824,Z2824⟩⟩,⟨⟨Z643,Z3775,Z643,Z643⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z4865 u8 8),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2356,Z6826,Z2356,Z2356⟩,⟨(R u121 Z2977 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4036 u8 8) u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1571 27),Z5146,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2511,Z6920,Z2511,Z2511⟩,⟨Z3201,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z184,Z3359,(R (R Z7751 u44 44) u108 108),Z184⟩,⟨Z1135,Z4388,Z1135,Z1135⟩,⟨Z1860,Z5591,Z1860,Z1860⟩,⟨Z2693,(R (R Z7083 u18 18) u82 82),Z2693,Z2693⟩⟩,⟨⟨Z484,Z3616,Z484,Z484⟩,⟨Z1307,Z4652,Z1307,Z1307⟩,⟨(R Z2167 u108 108),Z6727,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2856,(R (R Z7210 u18 18) u82 82),Z2856,Z2856⟩⟩,⟨⟨Z677,Z3818,Z677,Z677⟩,⟨Z1505,(R (R Z4899 u8 8) u56 56),Z1505,Z1505⟩,⟨Z2381,Z6846,Z2381,Z2381⟩,⟨Z3096,Z7347,Z3096,Z3096⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4108 u56 56),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1621,(R Z5188 u56 56),Z1621,Z1621⟩,⟨Z2568,(R (R Z6954 u18 18) u82 82),Z2568,Z2568⟩,⟨(R Z3236 u59 59),(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42456 ok42456)
