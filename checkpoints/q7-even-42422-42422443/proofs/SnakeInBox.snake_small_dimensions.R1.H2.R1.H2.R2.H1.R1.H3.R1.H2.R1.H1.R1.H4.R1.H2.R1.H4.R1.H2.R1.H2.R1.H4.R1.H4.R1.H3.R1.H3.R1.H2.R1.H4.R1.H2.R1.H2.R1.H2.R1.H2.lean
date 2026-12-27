import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s35576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 7231844337501482516506) (lf 90117)) (node (lf 774711505958748292) (lf 1008926172358901850) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 1135019264605716556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600452128) (lf 1130525565012131902) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1384593) (lf 3490125) (lf 7305793446681575456800) (lf 1384593)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 8855446081551400173658) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 8191210129628363997196) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3506559) (lf 855785088431390776) (lf 10403094675)) (node (lf 3557187619) (lf 8043744282121173909550) (lf 3557187619) (lf 3557187619)) (node (lf 16175079633) (lf 1022405086275698708) (lf 16175079633) (lf 16175079633)) (node (lf 974965) (lf 8191147080333092323342) (lf 974965) (lf 974965))) (node (node (lf 14832328845) (lf 963872580610506757) (lf 14832328845) (lf 14832328845)) (node (lf 12416622761) (lf 1116991671688265780) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1022424878290599968) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072827) (lf 8117540251321749930004) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1138823) (lf 3162407) (lf 7969849208440028119066) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1135030260460388448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 123159932829786) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101272273) (lf 1130525566220091472) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476885643) (lf 3473755) (lf 792723698397610020) (lf 11476885643)) (node (lf 61027123585063) (lf 8043744281021662281772) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 9298240000213807661152) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 6051207674188580175886) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 1035922481355735084) (lf 972881979022753852) (lf 1237015)) (node (lf 33538661720085) (lf 1116988373153382446) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7305793436785970806798) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 1008918475777507404) (lf 4228128791) (lf 4228128791)) (node (lf 1126004372998013082) (lf 9298077849736501100602) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 1022431475628900388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544365527102) (lf 6789122477532624715798) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1220741) (lf 3424565) (lf 6494001599448057430048) (lf 1220741)) (node (lf 12416524453) (lf 1135039055815114759) (lf 12416524453) (lf 12416524453)) (node (lf 729161) (lf 16912449636) (lf 729161) (lf 729161)) (node (lf 107598678076771388835266596) (lf 6051207673089068548108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3154255887) (lf 3457387) (lf 8117540260117842952228) (lf 3154255887)) (node (lf 105015105872015) (lf 9298276000423524368428) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730767) (lf 1022408384273760268) (lf 16040730767) (lf 16040730767)) (node (lf 16175177901) (lf 7231817309306648477710) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 1035923580867362862) (lf 8191327250706466537534) (lf 5973155865)) (node (lf 12416606359) (lf 8855274923874838855732) (lf 12416606359) (lf 12416606359)) (node (lf 135804653084887) (lf 1130525562327777302) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 8191029990041315360788) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613844508686) (lf 15033491552) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12819325103) (lf 8265123232001670463546) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 1022425978875985968) (lf 53332690034775) (lf 53332690034775)) (node (lf 2040049) (lf 792716001816215574) (lf 2040049) (lf 2040049)))) (node (node (node (lf 598023) (lf 3350935) (lf 7305739403486046912544) (lf 598023)) (node (lf 12550758563) (lf 98967589650476) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 9298140915524447191126) (lf 14698520779) (lf 14698520779)) (node (lf 8121098343) (lf 738667308729532428) (lf 8121098343) (lf 8121098343))) (node (node (lf 5436219409) (lf 3473785) (lf 855780690384879664) (lf 5436219409)) (node (lf 11216124826914795126824) (lf 112161863598126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843418185) (lf 1130488178395004942) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958119) (lf 8117288046444081840142) (lf 1958119) (lf 1958119))) (node (node (lf 6107127819) (lf 1008905281503756340) (lf 6107127819) (lf 6107127819)) (node (lf 1107989973884518550) (lf 138550545711156) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691792317210438467608) (lf 1130522264061280282) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 792714902304587796) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (node (lf 1515681) (lf 123158993305676) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 124807857881148) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 8117423158830949711894) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 8117288053041151606810) (lf 155655)) (node (lf 1368103) (lf 1080983766396960858) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 9298239989218691383372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212065) (lf 1022438074846249028) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1646761) (lf 3342673) (lf 7674737335355692335136) (lf 1646761)) (node (lf 792728653582860428) (lf 8265060173910305767468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114897932) (lf 1144034160576069722) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133264657432618) (lf 7969930265536739541004) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 837764092583575559) (lf 8117423177522647384120) (lf 12013723795)) (node (lf 12550840499) (lf 9298122879135705120814) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 1022418280415428628) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 7969822180245194080270) (lf 974931) (lf 974931))) (node (node (lf 14832279693) (lf 1080966174076698682) (lf 14832279693) (lf 14832279693)) (node (lf 16711622825) (lf 9150620987438333214772) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825607806998102042) (lf 1022435873407041568) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 6493947550754970746902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3326247) (lf 8191327230915257237530) (lf 1204363)) (node (lf 3825541159) (lf 131948912345095) (lf 3825541159) (lf 3825541159)) (node (lf 15503909063) (lf 136354072559706) (lf 15503909063) (lf 15503909063)) (node (lf 8302034753247350751392) (lf 1022439175700070488) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217707533) (lf 3375457) (lf 828752495416639524) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 8265123224305089069100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 1135039055815114852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 675618013457858574) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 1116987273641295879) (lf 972891874627551292) (lf 14429642899)) (node (lf 101716973740181) (lf 9298194936729743179822) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 1022408384944848918) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 8117504219226196017166) (lf 2056403) (lf 2056403))) (node (node (lf 6375858209) (lf 1080976068271767559) (lf 6375858209) (lf 6375858209)) (node (lf 68723570860085) (lf 123157785346106) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1022413883576811558) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114587327) (lf 7305631311597431685142) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 122887) (lf 3277113) (lf 8191102054232423186464) (lf 122887)) (node (lf 3154485291) (lf 1144046255808168048) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 138553901154406) (lf 14027399365) (lf 14027399365)) (node (lf 7986798663) (lf 8117243009348296425484) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3408241) (lf 7969822193439333613606) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 8043591159733843034158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845511) (lf 1022421578413490188) (lf 16040845511) (lf 16040845511)) (node (lf 1135039063399170220) (lf 8117261024846317568014) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14563877015) (lf 1116988374025961518) (lf 8191327254005001420868) (lf 14563877015)) (node (lf 16577405079) (lf 8265060178308352278580) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631447) (lf 1022408385213284378) (lf 122609976631447) (lf 122609976631447)) (node (lf 138555110105268) (lf 720657308266528788) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 6509830161) (lf 15436128358) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 1008908577824047162) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 1022439173015715888) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 8191147084731138834454) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335897) (lf 3195205) (lf 8191183119025716002848) (lf 335897)) (node (lf 26941055131661) (lf 8486313016404165951532) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663115) (lf 9298167937122211463254) (lf 1663115) (lf 1663115)) (node (lf 7584129097) (lf 7674584201973245181964) (lf 7584129097) (lf 7584129097))) (node (node (lf 14026940559) (lf 3375485) (lf 8117423173124600873008) (lf 14026940559)) (node (lf 11879702701) (lf 9150503890549486485550) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192721) (lf 1022408384407977998) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958063) (lf 7010501416418004992014) (lf 1958063) (lf 1958063))) (node (node (lf 12550627475) (lf 1035926877187244039) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058262892584) (lf 963869283015376948) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 136903762043081) (lf 1130525562596212762) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023639) (lf 7010591491709087449108) (lf 2023639) (lf 2023639))) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051161) (lf 138003205521468) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260685) (lf 8191237156723686408214) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3359011) (lf 8191147086930162090010) (lf 548875)) (node (lf 10847144904496058220550) (lf 123154228609120) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 1022438074980466758) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1812045835) (lf 3490135) (lf 7969930276531855818784) (lf 1812045835)) (node (lf 1062944631225090188) (lf 119858310889516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849485) (lf 9298239996915272777818) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 8191345237617185357836) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 11543830572) (lf 7969885253729721565240) (lf 7748434236364146507923)) (node (lf 1466531) (lf 8486484154289517969454) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 1022425976996937748) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 936826793187835918) (lf 679987) (lf 679987))) (node (node (lf 120957017735308) (lf 1135009369739460666) (lf 120957017735308) (lf 120957017735308)) (node (lf 94905178124558541550665770) (lf 9298239976024551850036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 1022439171941974048) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050138345532) (lf 7231817313704694988822) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3359023) (lf 6789140497428692369440) (lf 1597587)) (node (lf 335909) (lf 139646433263621) (lf 335909) (lf 335909)) (node (lf 5436416071) (lf 126458870415456) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 5534662810227242549260) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3424613) (lf 855774093315112996) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 9371927868729675431980) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415751) (lf 9298276032309361573990) (lf 14027415751) (lf 14027415751)) (node (lf 7584194605) (lf 7674521152677973508110) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 1144008871808172039) (lf 999917870841004092) (lf 2214797335)) (node (lf 134702591025301) (lf 9372062977818008420398) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 1022424877619511318) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 1135019265209892940) (lf 4228079631) (lf 4228079631)) (node (lf 1423205656064114732) (lf 136351925076026) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 139103053766861) (lf 1022425978204897318) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089209) (lf 8191075027137100775446) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1171591) (lf 3391803) (lf 7231916398394055458848) (lf 1171591)) (node (lf 3959775243) (lf 1144052852877934716) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 139654083887216) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 6493974566855176880140) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731791) (lf 3391859) (lf 7969885243834116915238) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 9297969756748374245422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159878) (lf 1022435872064864268) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584210991) (lf 6493974567954688507918) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 918833288956182580) (lf 8191345269503022563398) (lf 12416458905)) (node (lf 12819161239) (lf 9371864822732938641460) (lf 12819161239) (lf 12819161239)) (node (lf 8191327264458147414166) (lf 1022421579353014298) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 8117288049742616723476) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 16107044871) (lf 1319057) (lf 1319057)) (node (lf 12819308721) (lf 1135009369001066554) (lf 12819308721) (lf 12819308721)) (node (lf 8523604059) (lf 1022425979412856888) (lf 8523604059) (lf 8523604059)) (node (lf 3293443) (lf 8117396137233185439766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253511) (lf 3162439) (lf 936836688792485920) (lf 1253511)) (node (lf 33538124849165) (lf 9371756731943835041836) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140427) (lf 1144031961552814166) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121098313) (lf 7969786150348663422988) (lf 8121098313) (lf 8121098313))) (node (node (lf 14027071633) (lf 3473789) (lf 7674737344151785357360) (lf 14027071633)) (node (lf 11879686313) (lf 119858445107246) (lf 11879686313) (lf 11879686313)) (node (lf 12396716473473078722576) (lf 1022424877082640398) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194321) (lf 7305658328797149446158) (lf 16175194321) (lf 16175194321))) (node (node (lf 14698373275) (lf 1116991672560844852) (lf 14698373275) (lf 14698373275)) (node (lf 1515701) (lf 8486484157588052852788) (lf 1515701) (lf 1515701)) (node (lf 1117015867454570648) (lf 1022413883174158368) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130777) (lf 936830091722719252) (lf 16712130777) (lf 16712130777))) (node (node (lf 88253503491431971867082756) (lf 1035945570965700694) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 8855419052257054507084) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 1022424880303865918) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 8191291199919214952470) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 936833390257602586) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1080987064797626464) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 131955757547606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961569) (lf 1130522267685158992) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 13624254603) (lf 3342681) (lf 8191327234213792120864) (lf 13624254603)) (node (lf 34637904994343) (lf 131952938975276) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960662733) (lf 1080987063388242016) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958091) (lf 7674512145478718750734) (lf 1958091) (lf 1958091))) (node (node (lf 1243022086067363844) (lf 981879285827190828) (lf 8191327247407931654200) (lf 1243022086067363844)) (node (lf 1482805) (lf 9371927869829187059758) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1022438071625023508) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 7674701296663068655630) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 963882479503720524) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124557991190806554) (lf 112162668904506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1022418281489170468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3244337) (lf 7305649331493499338784) (lf 172037)) (node (lf 11342766245) (lf 1135033558995271782) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 139653010145376) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 639588116927201292) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3211625) (lf 999889283538452516) (lf 13758505101)) (node (lf 131403519221903) (lf 1116987273641754668) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 1022399588180606988) (lf 16040730823) (lf 16040730823)) (node (lf 8389501005) (lf 5903651735997144842254) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 11678048302) (lf 7969930293024530235454) (lf 3825410069)) (node (lf 1098979476296319124) (lf 7896044232040197341236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215052822) (lf 1022435872735952918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131109) (lf 675621311992741908) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375530511) (lf 14630821978) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705583) (lf 8265105217603160948794) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980386013) (lf 1130525563401519142) (lf 16980386013) (lf 16980386013)) (node (lf 2072825) (lf 8191093041535610290198) (lf 2072825) (lf 2072825)))) (node (node (node (lf 57349) (lf 3195197) (lf 8191147090228696973344) (lf 57349)) (node (lf 11611234443) (lf 8486285994806401679404) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 8265123247394833252438) (lf 6107521035) (lf 6107521035)) (node (lf 1108012517094375590) (lf 7674566187574735667212) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473613) (lf 3375481) (lf 828759092486406192) (lf 3288473613)) (node (lf 62125695688721) (lf 837765194913890350) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065127054) (lf 1022398488803180558) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194343) (lf 7231844330904412749838) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 12080701492) (lf 8191345279398627213400) (lf 1269787)) (node (lf 1107989974287270054) (lf 12080414772) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798001593970114710) (lf 1022431474957811738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7231862348601457147924) (lf 16712130791) (lf 16712130791))) (node (node (lf 87650737709102135901454371) (lf 16644104312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564849) (lf 9372062984415078187066) (lf 1564849) (lf 1564849)) (node (lf 15101321431) (lf 1022438074040942648) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 972859988790181910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3293511) (lf 7674701306558673305632) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 8043618180232095678508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140421) (lf 9298239994716249522262) (lf 51132727140421) (lf 51132727140421)) (node (lf 909421) (lf 7969822179145682452492) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 3383707) (lf 8191291214212866113584) (lf 1812111379)) (node (lf 16174686353) (lf 131953073193006) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1022438071222370318) (lf 16174948557) (lf 16174948557)) (node (lf 16175177905) (lf 7010555459613533536270) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805797005) (lf 918836587491065914) (lf 10805797005) (lf 10805797005)) (node (lf 1515689) (lf 9298167918430513791028) (lf 1515689) (lf 1515689)) (node (lf 1794139) (lf 124805307662368) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 7969849205141493235732) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063587) (lf 1080981567373705302) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 9371954907919625748556) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 1022435875420307518) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293461) (lf 6493974574551758274586) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 7305631313796454940698) (lf 155653)) (node (lf 810740302977712260) (lf 119855827943514) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953940559313576148996) (lf 8855473095452583051340) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738332016672) (lf 1022425980218163268) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1646737) (lf 3211601) (lf 7674728328156437577760) (lf 1646737)) (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 9298167939321234718810) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811083) (lf 7305793435686459179020) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3539327) (lf 936849882932019256) (lf 12013707411)) (node (lf 3959840803) (lf 8265105211006091182126) (lf 3959840803) (lf 3959840803)) (node (lf 16174948497) (lf 1022407285298987028) (lf 16174948497) (lf 16174948497)) (node (lf 958547) (lf 7010591488410552565774) (lf 958547) (lf 958547))) (node (node (lf 10805747853) (lf 981886979388424197) (lf 10805747853) (lf 10805747853)) (node (lf 12416622745) (lf 1135006070466183220) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1022425977802244128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089211) (lf 8191327227616722354196) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1204359) (lf 3211559) (lf 8117423161029972967450) (lf 1204359)) (node (lf 1384489) (lf 126452763508836) (lf 1384489) (lf 1384489)) (node (lf 14430036163) (lf 14630551642) (lf 14430036163) (lf 14430036163)) (node (lf 123709622460577) (lf 1022438076188426328) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624369291) (lf 3490139) (lf 7010555471708161441828) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 8265105209906579554348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 9372081019704308629600) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056363) (lf 6124994650483552600078) (lf 2056363) (lf 2056363))) (node (node (lf 5838659603) (lf 1080958477495304236) (lf 999903577189630012) (lf 5838659603)) (node (lf 93091568025198314593337380) (lf 1135002771931299886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 8191237152325639897102) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 112156897542151) (lf 6375612439) (lf 6375612439)) (node (lf 1126002723126591642) (lf 9371864826031473524794) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 1022435873675477028) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 720658407778156566) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1351813) (lf 3178809) (lf 6789149504627947126816) (lf 1351813)) (node (lf 12416589993) (lf 1135039056553410672) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 17046683748) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 6789077436038792790028) (lf 1892455) (lf 1892455))) (node (node (lf 3154239499) (lf 3539307) (lf 8191327236412815376420) (lf 3154239499)) (node (lf 131403384938639) (lf 9372080991117006307372) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966939847) (lf 1022413881831981068) (lf 14966939847) (lf 14966939847)) (node (lf 16980484301) (lf 7305604285601620901902) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 1080959577006932014) (lf 8191345265104976052286) (lf 10268893333)) (node (lf 12819308711) (lf 9371783757939645825076) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881943) (lf 1022405086678351898) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 6051252713483388846100) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613441822734) (lf 1089636) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 1022431476434206768) (lf 69825498701915) (lf 69825498701915)) (node (lf 2040033) (lf 7010555464011580047382) (lf 2040033) (lf 2040033)))) (node (node (node (lf 204817) (lf 3547567) (lf 7674674284960909033504) (lf 204817)) (node (lf 12550758539) (lf 7896017206044386557996) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 9371927891819419615318) (lf 13758980235) (lf 13758980235)) (node (lf 7584145481) (lf 7010501415318493364236) (lf 7584145481) (lf 7584145481))) (node (node (lf 9731956877) (lf 3506553) (lf 972874282441343024) (lf 9731956877)) (node (lf 91882494582086001678942224) (lf 8043699246124900122670) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 1022405085873045518) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 8191075022739054264334) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 1008905279020367879) (lf 6107389979) (lf 6107389979)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 1022438072027676698) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089207) (lf 7231916391796985692180) (lf 2089207) (lf 2089207))) (node (node (lf 12013854883) (lf 17046683653) (lf 12013854883) (lf 12013854883)) (node (lf 1450145) (lf 13691027532) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 124808529051708) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3244321) (lf 8191075029336124031002) (lf 286727)) (node (lf 56628003266595) (lf 1117012563415990362) (lf 56628003266595) (lf 56628003266595)) (node (lf 109964384813188) (lf 9372026965513663807564) (lf 109964384813188) (lf 109964384813188)) (node (lf 123710025179345) (lf 1022439174357893188) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 7969885240535582031904) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 9298077842039919706156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 9150621008329054142554) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 8191291194421656813580) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 918828890909671468) (lf 8191210153817619808312) (lf 14161207443)) (node (lf 12148170915) (lf 9371909855430677545006) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 124804502355988) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 8117396132835138928654) (lf 974899) (lf 974899))) (node (node (lf 87971266199692) (lf 1080966172666970119) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622809) (lf 9298194940028278063156) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350227) (lf 1130522264463933472) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347548) (lf 6789095455934860443670) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8191345245313766752282) (lf 1335435)) (node (lf 335911) (lf 131950455947364) (lf 335911) (lf 335911)) (node (lf 8486466154191170060422) (lf 138553095848026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 1130525566756962392) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 7010591500505180471332) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 8855419034664868462636) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 1144046255204073572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 7010438366023221690382) (lf 7584194661) (lf 7584194661))) (node (node (lf 963853893275631750) (lf 1135001673023848492) (lf 990906273405468732) (lf 963853893275631750)) (node (lf 99517816152213) (lf 9298239972726016966702) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1022413882503069718) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 8191291195521168441358) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 1080976069815566412) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860077) (lf 12483067962) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 1022418281623388198) (lf 68725987057741) (lf 68725987057741)) (node (lf 9408965512754617893054) (lf 7674566193072293806102) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 188423) (lf 3309881) (lf 6789194540624220913696) (lf 188423)) (node (lf 3959791659) (lf 1135043454465704056) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 139653412798566) (lf 14564270277) (lf 14564270277)) (node (lf 6912794663) (lf 8191029985643268849676) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 3457393) (lf 8117396146029278461990) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 810743597149618222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 1022424876948422668) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 1135002772535476270) (lf 8191345268403510935620) (lf 10805780629)) (node (lf 12819259559) (lf 918833286741590068) (lf 12819259559) (lf 12819259559)) (node (lf 135804653068487) (lf 1022413882771505178) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 7010483405318030360596) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455625232) (lf 15436144742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 9298167921729048674362) (lf 12819325103) (lf 12819325103)) (node (lf 8523620447) (lf 1130525564072607792) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 7010591492808599076886) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3260741) (lf 855771894291857440) (lf 598057)) (node (lf 33538393350181) (lf 8855247897879028072492) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 9371954913417183887446) (lf 14698504387) (lf 14698504387)) (node (lf 7584129065) (lf 7969732107153134878732) (lf 7584129065) (lf 7584129065))) (node (node (lf 10805715085) (lf 3391869) (lf 8191210149419573297200) (lf 10805715085)) (node (lf 132503030849709) (lf 9298077843139431333934) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078755400) (lf 1022413881966198798) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 7305649321597894688782) (lf 1974385) (lf 1974385))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 9298122882434240004148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 1022407286104293408) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7674674278363839266836) (lf 2039929) (lf 2039929))) (node (node (lf 55528894275619) (lf 981902375571374166) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 138552156323916) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051153) (lf 124809334456380) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293453) (lf 8117459187627968741398) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3457315) (lf 7674674281662374150170) (lf 286739)) (node (lf 10847144907794660253702) (lf 123152013983751) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630687883331) (lf 123159664394326) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101321377) (lf 1022439174492110918) (lf 15101321377) (lf 15101321377))) (node (node (lf 9597722763) (lf 3211609) (lf 8117504229121800667168) (lf 9597722763)) (node (lf 1062946280693858444) (lf 123156845821996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 9372026973210245202010) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 5534689832924518449166) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 963864884028997637) (lf 8117504242315940200504) (lf 1220629)) (node (lf 1466515) (lf 8855419035764380090414) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1022431474555158548) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 972855590743670798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120956615032972) (lf 13691297868) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178124558541550665754) (lf 9298276004821570879540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 1130525562998865952) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852565098911132447113276) (lf 7305604289999667413014) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 3457327) (lf 738678303845810208) (lf 1597603)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 131956428636256) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 5903597691702104670220) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3457381) (lf 936838887815741476) (lf 11610988683)) (node (lf 97318524477583) (lf 9298167914032467279916) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989003) (lf 9298276037806919712880) (lf 14966989003) (lf 14966989003)) (node (lf 8389501029) (lf 7969669057857863204878) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 837765197262700590) (lf 999920069864292412) (lf 3825410071)) (node (lf 134702322458773) (lf 9372080992216517935150) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1022425977131155478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 5903633724897170210836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375563279) (lf 1135019265344110668) (lf 6375563279) (lf 6375563279)) (node (lf 1423205656064065580) (lf 138550948364346) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 14832853197) (lf 1022431475763118118) (lf 14832853197) (lf 14832853197)) (node (lf 2089201) (lf 7010501420816051503126) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1237127) (lf 3440955) (lf 7674638256163890004000) (lf 1237127)) (node (lf 11745468587) (lf 6862972516317008347180) (lf 11745468587) (lf 11745468587)) (node (lf 5167996995) (lf 138555109113976) (lf 5167996995) (lf 5167996995)) (node (lf 1108016365720846534) (lf 6789122472035066576908) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473615) (lf 3424627) (lf 7969930279830390702118) (lf 3288473615)) (node (lf 1450033) (lf 9371756733043346669614) (lf 1450033) (lf 1450033)) (node (lf 999913480043151502) (lf 1022438071088152588) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8523735143) (lf 6789122473134578204686) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 918833289090400308) (lf 8117540284307098763344) (lf 14563942553)) (node (lf 16577454247) (lf 117659824472116) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061571222) (lf 1130507970409906202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 1843361) (lf 16107233392) (lf 1843361) (lf 1843361)) (node (lf 12819308705) (lf 9298239979323086733370) (lf 12819308705) (lf 12819308705)) (node (lf 8523604055) (lf 1022431476971077688) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 8191183113528157863958) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3211591) (lf 972865486348320800) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 7527109346167288709164) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 9150621006130030886998) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098281) (lf 8117360102938608271372) (lf 8121098281) (lf 8121098281))) (node (node (lf 14027202705) (lf 3506557) (lf 8117459201921619902512) (lf 14027202705)) (node (lf 11879686289) (lf 123156980039726) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 1022425976594284558) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194289) (lf 7969741115451901263886) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073868939) (lf 1135006070465789959) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622761) (lf 8855419039062914973748) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962432152) (lf 1130500274231050272) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114393) (lf 972858889278554132) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274378863047984037892) (lf 1035945571099918422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 9371927886321861476428) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 1022431477373730878) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 8117540252421261557782) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 972862187813437466) (lf 1138821)) (node (lf 127005338427555) (lf 1080987063388209159) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736550504451858438) (lf 136353804124246) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101305041) (lf 1022438075651555408) (lf 15101305041) (lf 15101305041))) (node (node (lf 10403045515) (lf 3359067) (lf 8191345248612301635616) (lf 10403045515)) (node (lf 26941189316623) (lf 136350985551916) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1144037459110953056) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 8191020979543525720078) (lf 1958059) (lf 1958059))) (node (node (lf 12147925139) (lf 1008900883457245228) (lf 8191345261806441168952) (lf 12147925139)) (node (lf 33538930286629) (lf 9298167915131978907694) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 1022439171136667668) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 7969849201842958352398) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 981896877879017548) (lf 4228128795) (lf 4228128795)) (node (lf 105015911211163) (lf 8043699252721969889338) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 124805576097828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529118) (lf 6051252714582900473878) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 303109) (lf 3260721) (lf 7969732118148251156512) (lf 303109)) (node (lf 11879653543) (lf 1117024657909678192) (lf 11879653543) (lf 11879653543)) (node (lf 598085) (lf 15435874404) (lf 598085) (lf 598085)) (node (lf 7315693605) (lf 7674485122781442850828) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758734477) (lf 3342697) (lf 7969849213937586257956) (lf 13758734477)) (node (lf 105015105904807) (lf 8855473077860397006892) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027382927) (lf 1022401787203895308) (lf 14027382927) (lf 14027382927)) (node (lf 8389500973) (lf 6493947546356924235790) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 963865986695086126) (lf 8117504245614475083838) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8043618184630142189620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 1022438071759241238) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 7010438369321756573716) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858199) (lf 14630838362) (lf 6375858199) (lf 6375858199)) (node (lf 8523341883) (lf 9150548933142830039098) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1022418282294476848) (lf 16980353229) (lf 16980353229)) (node (lf 2072817) (lf 7969741119849947774998) (lf 2072817) (lf 2072817)))) (node (node (node (lf 139271) (lf 3244349) (lf 828750296393383968) (lf 139271)) (node (lf 11745452195) (lf 9297942734051098345516) (lf 11745452195) (lf 11745452195)) (node (lf 12175256454401242972170) (lf 981902373222563926) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9076870067985174806694) (lf 7969714092754625363980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3408249) (lf 7969822198936891752496) (lf 5435957261)) (node (lf 62125695672361) (lf 8855274920576303972398) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071978770662473870) (lf 1022399588314824718) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974511) (lf 7305631307199385174030) (lf 1974511) (lf 1974511))) (node (node (lf 3959644179) (lf 963869282075574277) (lf 3959644179) (lf 3959644179)) (node (lf 1107989974287270038) (lf 126455917625396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777753) (lf 1130517866014703642) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 7674584206371291693076) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (node (lf 1564833) (lf 9372080998813587701818) (lf 1564833) (lf 1564833)) (node (lf 17114603743) (lf 1022439173552586808) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 999881586957058070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3342663) (lf 7969849211738563002400) (lf 1384581)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 9298276023513268551766) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 855760899175579660) (lf 893003) (lf 893003))) (node (node (lf 3422724115) (lf 3408255) (lf 8117540266714912718896) (lf 3422724115)) (node (lf 8855234388183685070992) (lf 136351119769646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 1022439170734014478) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 7674638246268285353998) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832378011) (lf 918836587625283642) (lf 14832378011) (lf 14832378011)) (node (lf 1515673) (lf 9371954894725486215220) (lf 1515673) (lf 1515673)) (node (lf 52233044189267) (lf 137999447195680) (lf 52233044189267) (lf 52233044189267)) (node (lf 1040507) (lf 8191210134026410508308) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 1117010364392734806) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 1035940071327170636) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332287299617) (lf 1130522266477199422) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 6789122479731647971354) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 7674566195271317061658) (lf 548869)) (node (lf 810742502000967812) (lf 1035947770123173978) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940561512800755716) (lf 9150621000632472748108) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123710025212113) (lf 1022431477776384068) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1384601) (lf 3244369) (lf 8117450185926272122912) (lf 1384601)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 9371954915616207143002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 7969876222341210996748) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 112159246352389) (lf 990893079265771576) (lf 14161191059)) (node (lf 3959840787) (lf 8855401021365870575662) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556937) (lf 1022408384810631188) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 7305739393590442262542) (lf 958515) (lf 958515))) (node (node (lf 14832378005) (lf 981886979388424199) (lf 14832378005) (lf 14832378005)) (node (lf 16711622837) (lf 1144013269855141940) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 1022431475360464928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056411) (lf 8191345242015231868948) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335431) (lf 3260711) (lf 8191210137324945391642) (lf 1335431)) (node (lf 2751782949) (lf 126452897726564) (lf 2751782949) (lf 2751782949)) (node (lf 15503777987) (lf 126458467762266) (lf 15503777987) (lf 15503777987)) (node (lf 15101272225) (lf 1130524467245318232) (lf 15101272225) (lf 15101272225))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7969786163542802956324) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 9298122878036193493036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1117019159478976612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 6493929531958414721038) (lf 1663147) (lf 1663147))) (node (node (lf 10256777027746147745798) (lf 1080958476085460999) (lf 999906875724562492) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 1144009971320258606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 981902380672499858) (lf 1130491477466808342) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 7969885230639977381902) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 1035940073407561804) (lf 4228128783) (lf 4228128783)) (node (lf 9224227823600260169882) (lf 117660227125306) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 1022438072698765348) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783967) (lf 7010483406417541988374) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1613957) (lf 3211577) (lf 7674593220167616217120) (lf 1613957)) (node (lf 828759099802173604) (lf 1144046255673950320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399367) (lf 131956831289446) (lf 14027399367) (lf 14027399367)) (node (lf 7986864231) (lf 7231799293808627335180) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 8191345250811324891172) (lf 9961448974183116652550)) (node (lf 131404458745999) (lf 6862999539014284247086) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624729743) (lf 1022418279878557708) (lf 13624729743) (lf 13624729743)) (node (lf 16980484269) (lf 7674539167076483022862) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 1080959575597105159) (lf 7674737355146901635140) (lf 10805780631)) (node (lf 12819308695) (lf 112162266251316) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 1130491477735243802) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 6493974571253223391252) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1106020) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 9298140900131284402234) (lf 1564847) (lf 1564847)) (node (lf 6510338139) (lf 1022435874480783408) (lf 6510338139) (lf 6510338139)) (node (lf 1974497) (lf 7674638250666331865110) (lf 1974497) (lf 1974497)))) (node (node (node (lf 335889) (lf 3359043) (lf 7969822190140798730272) (lf 335889)) (node (lf 6862972516324592599178) (lf 8043591158634331406380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663171) (lf 1008923970986836054) (lf 1663171) (lf 1663171)) (node (lf 7584145449) (lf 7231862344203410636812) (lf 7584145449) (lf 7584145449))) (node (node (lf 10805715087) (lf 3187075) (lf 990888681219260464) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 8265060175009817395246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750395921) (lf 1130491476929937422) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089199) (lf 6493992582353198022670) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707987) (lf 98964972798004) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119913) (lf 8043744285419708792884) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987383320) (lf 1130524463084568602) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16577781975) (lf 7674638249566820237332) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (node (lf 104465954111648) (lf 126457528238156) (lf 104465954111648) (lf 104465954111648)) (node (lf 1144037465621479638) (lf 138002668585020) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 7010555466210603302938) (lf 155659)) (node (lf 10846892702916925472774) (lf 1135026961791287386) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112163408068740) (lf 9372062994310682837068) (lf 112163408068740) (lf 112163408068740)) (node (lf 15101321433) (lf 1022431477910601798) (lf 15101321433) (lf 15101321433))) (node (node (lf 1138699) (lf 3408215) (lf 8117459193125526880288) (lf 1138699)) (node (lf 8707655931444491223180) (lf 9371864818334892130348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9298194960918998990938) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 8117540246923703418892) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 918828891043889196) (lf 7969876246530466807864) (lf 12013756563)) (node (lf 12148170899) (lf 8265123225404600696878) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 1022421578950361108) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 8191183109130111352846) (lf 811091) (lf 811091))) (node (node (lf 990879889287708812) (lf 1080966174210916410) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1531963) (lf 9371981916323250487348) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 1022438072430329888) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347516) (lf 693636810013884438) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3457325) (lf 6125057710773940551712) (lf 1597579)) (node (lf 3288670245) (lf 136347495727111) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 139652607492186) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 1022439175968505948) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 7674674287159932289060) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 9150566939844758159404) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 1135043453861691492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 7231799294908138962958) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 1135001673158066220) (lf 999913472794427452) (lf 1253401)) (node (lf 101716973625493) (lf 9372026949020989390894) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1022418280549646358) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 8117540248023215046670) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 1117004866700378188) (lf 4228079639) (lf 4228079639)) (node (lf 68723570810925) (lf 126456320278586) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977997) (lf 124805710315558) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114833137) (lf 7969714098252183502870) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 319495) (lf 3326265) (lf 792721499374354464) (lf 319495)) (node (lf 3959808043) (lf 1135043454599921784) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 136355548954736) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 7969687071156861091852) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3482023) (lf 8191210143922015158310) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8855247898978539700270) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040648847) (lf 1022425976460066828) (lf 16040648847) (lf 16040648847)) (node (lf 7584211047) (lf 6051252710184853962766) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393365) (lf 1135002772669693998) (lf 7969930297422576746566) (lf 12416393365)) (node (lf 12819259543) (lf 8486421107193269551156) (lf 12819259543) (lf 12819259543)) (node (lf 122609976533143) (lf 1022418280818081818) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 7674566191972782178324) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319065) (lf 16107044869) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 1080966172667314234) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451415) (lf 124806918275128) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 7674674279463350894614) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 882793492458733600) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 9150395803058917769260) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1035945568885309526) (lf 14698504331) (lf 14698504331)) (node (lf 8121000009) (lf 8191093036038052151308) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879456909) (lf 3416479) (lf 7305793455477668479024) (lf 11879456909)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632368042000) (lf 1022418280012775438) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7583965233) (lf 7969732108252646506510) (lf 7583965233) (lf 7583965233))) (node (node (lf 12550627467) (lf 1080962875541815348) (lf 12550627467) (lf 12550627467)) (node (lf 1405189058262794264) (lf 9371909858729212428340) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117015867454570696) (lf 1022408385615937568) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8120901689) (lf 8117396136133673811988) (lf 8120901689) (lf 8120901689))) (node (node (lf 29140078370853) (lf 1008923973335646294) (lf 29140078370853) (lf 29140078370853)) (node (lf 97322144410151951708749891) (lf 139651667968076) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690051105) (lf 124809468690492) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326221) (lf 8191246163922941165590) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 7969822186842263846938) (lf 548883)) (node (lf 11745435815) (lf 123154362826848) (lf 11745435815) (lf 11745435815)) (node (lf 12027664485213765386246) (lf 14362116182) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890961617) (lf 1130525565549002822) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403029131) (lf 3227993) (lf 8191291205416773091360) (lf 10403029131)) (node (lf 1433647) (lf 11543543852) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9372081016405773746266) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 5903624714399380570126) (lf 1958115) (lf 1958115))) (node (node (lf 1243006692703223812) (lf 963864887183458348) (lf 8191291218610912624696) (lf 1243006692703223812)) (node (lf 12550824099) (lf 9150566940944269787182) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1130517865612050452) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 990869989521588238) (lf 2023669) (lf 2023669))) (node (node (lf 120957017686156) (lf 13691314252) (lf 120957017686156) (lf 120957017686156)) (node (lf 94905178124558541550600218) (lf 9372062981116543303732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 1022408385884373028) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549853) (lf 7674539171474529533974) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7010501426313609642016) (lf 7158066364012550996100)) (node (lf 401449) (lf 1117019160485757030) (lf 401449) (lf 401449)) (node (lf 598087) (lf 136354475212896) (lf 598087) (lf 598087)) (node (lf 1892579) (lf 6051171644292049518604) (lf 1892579) (lf 1892579))) (node (node (lf 13758472331) (lf 3424615) (lf 972867685371576356) (lf 13758472331)) (node (lf 131403519221927) (lf 9371954890327439704108) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415695) (lf 1022395190134030348) (lf 14027415695) (lf 14027415695)) (node (lf 7315693645) (lf 8117243010447808053262) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 8191237178713918963774) (lf 5972893719)) (node (lf 828761849185206420) (lf 7527109350565335220276) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103366625961301253300994070) (lf 1022431474689376278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 6493929535256949604372) (lf 2007157) (lf 2007157))) (node (node (lf 6375858203) (lf 14362386518) (lf 6375858203) (lf 6375858203)) (node (lf 1564735) (lf 139650460008506) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 1022435873809694758) (lf 16980353243) (lf 16980353243)) (node (lf 2089185) (lf 7969732112650693017622) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1368199) (lf 3506491) (lf 7969786161343779700768) (lf 1368199)) (node (lf 11611234467) (lf 7527055302971760164908) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 139654620758136) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365720846502) (lf 720652910220017676) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957263) (lf 3506547) (lf 8117540261217354580006) (lf 5435957263)) (node (lf 62125695688749) (lf 7527109347266800336942) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074081079438) (lf 1022439170599796748) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7449927727) (lf 720654009731645454) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 12080021509) (lf 8191327260602071187536) (lf 14564139161)) (node (lf 16577454231) (lf 119858847760436) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 1022424877887946778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 6493992585651732906004) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (node (lf 1564857) (lf 9372026955618059157562) (lf 1564857) (lf 1564857)) (node (lf 123710025195735) (lf 1130517868027969592) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 855766396733718550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3227975) (lf 990879885126238240) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 102266124582956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458688581) (lf 9298194958719975735382) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282160192310947151912) (lf 8191147079233580695564) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1204243) (lf 3539325) (lf 7969930285327948841008) (lf 1204243)) (node (lf 16174686381) (lf 11677761582) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 1022431474152505358) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 6789194530728616263694) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981886983751221386) (lf 1144013270325116980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 9298140896832749518900) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 1022418281220735008) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16711884985) (lf 990873288056471572) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274414891845003001860) (lf 1080981567239487574) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 8855446073854818779212) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800657) (lf 1130517868430622782) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227925) (lf 8191327228716233981974) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 999883785980313626) (lf 1204357)) (node (lf 15503515811) (lf 1080987064931844192) (lf 15503515811) (lf 15503515811)) (node (lf 14430052551) (lf 138552827412566) (lf 14430052551) (lf 14430052551)) (node (lf 123709890896033) (lf 1130524466708447312) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476787339) (lf 3391835) (lf 7969741127546529169444) (lf 11476787339)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 8855473106447699329120) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 5682272792713718054926) (lf 1859787) (lf 1859787))) (node (node (lf 12147957909) (lf 94564711235591) (lf 891817184522125372) (lf 12147957909)) (node (lf 33538930286613) (lf 9371954891426951331886) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1130525562193559572) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8117423154432903200782) (lf 2007219) (lf 2007219))) (node (node (lf 6375612443) (lf 981896878013235276) (lf 6375612443) (lf 6375612443)) (node (lf 1126004372998078634) (lf 8265060181606887161914) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 1022424878559035428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529086) (lf 6125039690877872898070) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3309873) (lf 8117306070738196004896) (lf 565253)) (node (lf 12416524455) (lf 1135039055815114757) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 16107044964) (lf 5973352521) (lf 5973352521)) (node (lf 7852564549) (lf 8190993956846249820172) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 8191210142822503530532) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 9150620983040286703660) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845521) (lf 1022405085738827788) (lf 16040845521) (lf 16040845521)) (node (lf 7315497005) (lf 6789095451536813932558) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 981880385338818606) (lf 8191291221909447508030) (lf 3825475609)) (node (lf 1098977826827436180) (lf 8264979113515059462196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1130524462816133142) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7674521155976508391444) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858191) (lf 15033475168) (lf 6375858191) (lf 6375858191)) (node (lf 8523341871) (lf 9298122885732774887482) (lf 8523341871) (lf 8523341871)) (node (lf 1135030266232520908) (lf 124806381404208) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072801) (lf 8191102048734865047574) (lf 2072801) (lf 2072801)))) (node (node (node (lf 204807) (lf 3277117) (lf 7010591498306157215776) (lf 204807)) (node (lf 12550791339) (lf 6862999537914772619308) (lf 12550791339) (lf 12550791339)) (node (lf 1679563) (lf 8855419057754612645974) (lf 1679563) (lf 1679563)) (node (lf 7584145509) (lf 8117288045344570212364) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288604689) (lf 3424633) (lf 8117396151526836600880) (lf 3288604689)) (node (lf 62125695672337) (lf 9150422825756193669166) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 1130485979371716622) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7674566188674247294990) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107127827) (lf 981883683739484212) (lf 6107127827) (lf 6107127827)) (node (lf 1107986675349635222) (lf 131953475846196) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769431) (lf 972862188551864346) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040055) (lf 8117306064141126238228) (lf 2040055) (lf 2040055))) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (node (lf 12416589985) (lf 117661435084876) (lf 12416589985) (lf 12416589985)) (node (lf 14967070935) (lf 1130525564609478712) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 7674701301061115166742) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3162443) (lf 8117423164328507850784) (lf 1646725)) (node (lf 97318390292621) (lf 8855274919476792344620) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 9372081014206750490710) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 972854491232043020) (lf 892971) (lf 892971))) (node (node (lf 5570207763) (lf 3441023) (lf 8191327243009885143088) (lf 5570207763)) (node (lf 1466419) (lf 138550143057966) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 1130525561790906382) (lf 15101206729) (lf 15101206729)) (node (lf 16174948529) (lf 7969786151448175050766) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094669) (lf 12483338298) (lf 10403094669) (lf 10403094669)) (node (lf 2039993) (lf 1035926877187637300) (lf 2039993) (lf 2039993)) (node (lf 52233044189211) (lf 1022421579755667488) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707))) (node (node (lf 99517413531813) (lf 1135024762768031830) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 1080976068271964236) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 1130524465500487742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162391) (lf 720660606801412122) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 7969714100451206758426) (lf 90119)) (node (lf 810742502202318980) (lf 1080983766262743130) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713432342723) (lf 9371981929517390020684) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321437) (lf 1022435875822960708) (lf 15101321437) (lf 15101321437))) (node (node (lf 1646745) (lf 3260753) (lf 8191237162221244547104) (lf 1646745)) (node (lf 130303739076749) (lf 8043699245025388494892) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1135026961187111002) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 8191237151226128269324) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 783720902088310828) (lf 999900278654730296) (lf 10403111059)) (node (lf 1482931) (lf 9150548926545760272430) (lf 1482931) (lf 1482931)) (node (lf 132505178579145) (lf 1022413882368851988) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 7674674275065304383502) (lf 974947) (lf 974947))) (node (node (lf 14832377997) (lf 1035930177937129530) (lf 14832377997) (lf 14832377997)) (node (lf 136901614280873) (lf 8855473082258443518004) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584816600607743361050) (lf 1130517866417356832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056379) (lf 5903651740395191353366) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3309863) (lf 8191291202118238208026) (lf 1597575)) (node (lf 3288670247) (lf 131950321729636) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 131956025983066) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101206689) (lf 999917871176597592) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 3318163) (lf 8191147092427720228900) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9371909854331165917228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 1135033558256894052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 6789077437138304417806) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14429659287) (lf 1080958477629521964) (lf 999907975236206652) (lf 14429659287)) (node (lf 101716973740197) (lf 8855473078959908634670) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1022407285433204758) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 7969930266636251168782) (lf 2056419) (lf 2056419))) (node (node (lf 6375612431) (lf 1035940073541779532) (lf 6375612431) (lf 6375612431)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 1022439172210409508) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114718431) (lf 7231844335302459260950) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1105927) (lf 3227961) (lf 7969741125347505913888) (lf 1105927)) (node (lf 1400875) (lf 1144046255204073479) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 136354877866086) (lf 14564270279) (lf 14564270279)) (node (lf 7449927719) (lf 7674521151578461880332) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3375473) (lf 6789194543922755797030) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966939791) (lf 124803965485068) (lf 14966939791) (lf 14966939791)) (node (lf 15906480301) (lf 7969687072256372719630) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 1080959577141149742) (lf 8191291225207982391364) (lf 12416393367)) (node (lf 12416508055) (lf 8043699249423435006004) (lf 12416508055) (lf 12416508055)) (node (lf 122609976631495) (lf 1022407285701640218) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 6789122476433113088020) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830169) (lf 15435874309) (lf 6509830169) (lf 6509830169)) (node (lf 2089151) (lf 9371927876426256826426) (lf 2089151) (lf 2089151)) (node (lf 69825498701911) (lf 1022438073504071728) (lf 69825498701911) (lf 69825498701911)) (node (lf 1144052860462170336) (lf 8117360108436166410262) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 598033) (lf 3178821) (lf 8117396142730743578656) (lf 598033)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 1794251) (lf 8855446079352376918102) (lf 1794251) (lf 1794251)) (node (lf 8121098341) (lf 7305649320498383061004) (lf 8121098341) (lf 8121098341))) (node (node (lf 11879456911) (lf 3219847) (lf 999895880608219184) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 918829988206706734) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 1022407284896333838) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 738668408241160206) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707979) (lf 98962757812231) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405154423310975000) (lf 8265105214304626065460) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930391) (lf 1022439171539320858) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023655) (lf 8117360107336654782484) (lf 2023655) (lf 2023655))) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 131955086458956) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 124809065988156) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8117450180428713984022) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286731) (lf 3293473) (lf 7969786158045244817434) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1135026961925505114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163609419908) (lf 9372081008709192351820) (lf 112163609419908) (lf 112163609419908)) (node (lf 15101321425) (lf 1022435875957178438) (lf 15101321425) (lf 15101321425))) (node (node (lf 1006739467) (lf 3424599) (lf 8191246169420499304480) (lf 1006739467)) (node (lf 1062946280693907596) (lf 117659287601196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 9150666044325327929434) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 8191327223218675843084) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 11543814188) (lf 8117450199120411656248) (lf 14161240211)) (node (lf 1532083) (lf 981880382990008366) (lf 1532083) (lf 1532083)) (node (lf 132506252353681) (lf 1022424877485293588) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 855761998687207438) (lf 811059) (lf 811059))) (node (node (lf 120957017735316) (lf 1135009369605242938) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638710399003) (lf 9150666023434607001652) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 1130524463487221792) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675216444) (lf 7010456384819777716246) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3522861) (lf 6493992592248802672672) (lf 1335443)) (node (lf 3825541157) (lf 136348502524004) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 15033204832) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 1130525567025397852) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 8117396144929766834212) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 9298140892434703007788) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 9298240003512342544486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 7305586271203111387150) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 1144008872278605868) (lf 990910671452045372) (lf 1677910037)) (node (lf 134702591025317) (lf 9298276001523035996206) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907527) (lf 124804636573718) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859763) (lf 8191327224318187470862) (lf 1859763) (lf 1859763))) (node (node (lf 6375563287) (lf 1117004866834595916) (lf 6375563287) (lf 6375563287)) (node (lf 1423171021246464044) (lf 131953878499386) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101305051) (lf 1022424878693253158) (lf 15101305051) (lf 15101305051)) (node (lf 2089213) (lf 8117288050842128351254) (lf 2089213) (lf 2089213)))) (node (node (node (lf 581639) (lf 3359035) (lf 7010555469509138186272) (lf 581639)) (node (lf 3959775267) (lf 1144050653250650117) (lf 3959775267) (lf 3959775267)) (node (lf 972891882211819716) (lf 138554572243056) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407143297191) (lf 6051252709085342334988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140973581) (lf 3359091) (lf 7969876236634862157862) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 9150395804158429397038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845455) (lf 1022431474018287628) (lf 16040845455) (lf 16040845455)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 8191327255104513048646) (lf 14563877013)) (node (lf 12013854871) (lf 9298077846437966217268) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571270) (lf 124804905009178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 7969714097152671875092) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813465) (lf 16107217008) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 1116994970223149114) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 1022424879901212728) (lf 6376087639) (lf 6376087639)) (node (lf 3260675) (lf 7969822184643240591382) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3342661) (lf 891800691847692320) (lf 1187975)) (node (lf 33538393350157) (lf 9297969755648862617644) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1117010363385938006) (lf 1679437) (lf 1679437)) (node (lf 8120999977) (lf 7010555458514021908492) (lf 8120999977) (lf 8120999977))) (node (node (lf 14026940557) (lf 3441021) (lf 7674728336952530599984) (lf 14026940557)) (node (lf 16174686383) (lf 117659421818926) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078755344) (lf 124804099702798) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13577312605488510795824) (lf 8191093037137563779086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111115) (lf 1080962875676033076) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 8265123228703135580212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 792721501991600160) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 855765297222090772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894341157) (lf 117656804687958) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 8486466156383682871372) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 138003608223804) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 8117504223624242528278) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 855768595756974106) (lf 548899)) (node (lf 15503532199) (lf 1035951066443415559) (lf 15503532199) (lf 15503532199)) (node (lf 12027736542807803314182) (lf 126458199326806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101305049) (lf 1022435876628267088) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476770955) (lf 3277145) (lf 8117540257918819696672) (lf 11476770955)) (node (lf 26941189349391) (lf 126455380754476) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 1035951066443448416) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 7010429358823966933006) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 981879285692973100) (lf 8117540271112959230008) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 9298140893534214635566) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1022435872601735188) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 999877188910546958) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 963882479369502796) (lf 2214813719) (lf 2214813719)) (node (lf 94905178115550791936065562) (lf 9372080995515052818484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 1022413883442593828) (lf 122610245001371) (lf 122610245001371)) (node (lf 1139548161054703836) (lf 8117261029244364079126) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 106501) (lf 3211569) (lf 7231862355198526914592) (lf 106501)) (node (lf 466985) (lf 1135033558256893959) (lf 466985) (lf 466985)) (node (lf 5436416069) (lf 138553498501216) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 6493893502061884063756) (lf 1859779) (lf 1859779))) (node (node (lf 11611021453) (lf 3457383) (lf 990882084149493796) (lf 11611021453)) (node (lf 105015240155279) (lf 1080958476085919788) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988999) (lf 1022398488668962828) (lf 14966988999) (lf 14966988999)) (node (lf 7315693613) (lf 8191029986742780477454) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 11678031918) (lf 8191246185913173721150) (lf 2214797333)) (node (lf 1098979476296319140) (lf 102266661453876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 1130517865746268182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389599349) (lf 6789077440436839301140) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 14362402902) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 1022438072832983078) (lf 15101305037) (lf 15101305037)) (node (lf 16980582625) (lf 8117306065240637866006) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 1630343) (lf 3522875) (lf 8117360113933724549152) (lf 1630343)) (node (lf 12550774955) (lf 95669054717996) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 139654889193596) (lf 6107521091) (lf 6107521091)) (node (lf 1071983720075411622) (lf 7231844329804901122060) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 3252619) (lf 8191327237512327004198) (lf 2214731789)) (node (lf 62125695688745) (lf 102266258800686) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978771065159822) (lf 1130525561656688652) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523735087) (lf 7010483402019495477262) (lf 8523735087) (lf 8523735087))) (node (node (lf 7969822190145161576596) (lf 12080685108) (lf 8191345275000580702288) (lf 7969822190145161576596)) (node (lf 855785096216887446) (lf 123157382692916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061472918) (lf 1022425977399590938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 7010501419716539875348) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (node (lf 12819243169) (lf 9298276008120105762874) (lf 12819243169) (lf 12819243169)) (node (lf 15101321435) (lf 1022435875017654328) (lf 15101321435) (lf 15101321435)) (node (lf 3383707) (lf 936831191234347030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3260743) (lf 999887084515196960) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 7896044227642150830124) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196221107966115880) (lf 7231952416195958210572) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1543675923) (lf 3359103) (lf 8117504237917893689392) (lf 1543675923)) (node (lf 16174686377) (lf 126455514972206) (lf 16174686377) (lf 16174686377)) (node (lf 15101206733) (lf 1022435872199081998) (lf 15101206733) (lf 15101206733)) (node (lf 16175177937) (lf 792711603769704462) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805797013) (lf 1144013269854748679) (lf 10805797013) (lf 10805797013)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 1130504672277626912) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521802424) (lf 999880487445430292) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274414894044227608580) (lf 1080981565829988359) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 9298167931624653324364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555800609) (lf 972881979761164350) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277077) (lf 8191345243114743496726) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 7674701303260138422298) (lf 1335429)) (node (lf 15503581351) (lf 1135030260326170720) (lf 15503581351) (lf 15503581351)) (node (lf 15503794375) (lf 139652339056726) (lf 15503794375) (lf 15503794375)) (node (lf 15101304993) (lf 1022439175163199568) (lf 15101304993) (lf 15101304993))) (node (node (lf 13624270987) (lf 3440987) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 9298194964217533874272) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 5903633721598635327502) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 1035922479140667399) (lf 936853181466918972) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1035923578652753966) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1022401787874983958) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 8191210130727875624974) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 1008918475643289676) (lf 2214780943) (lf 2214780943)) (node (lf 1126004372998078618) (lf 918836585276473402) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 1022425978070679588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902398014) (lf 6493974572352735019030) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1155205) (lf 3375413) (lf 8191093047033168429088) (lf 1155205)) (node (lf 11879653541) (lf 1135039056419192944) (lf 11879653541) (lf 11879653541)) (node (lf 663625) (lf 16643981412) (lf 663625) (lf 663625)) (node (lf 6778560549) (lf 5903633720499123699724) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3391851) (lf 8117504231320823922724) (lf 1171471)) (node (lf 105015105904783) (lf 9298194935630231552044) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966988943) (lf 1022407284762116108) (lf 14966988943) (lf 14966988943)) (node (lf 16175177933) (lf 7010456380421731205134) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959257) (lf 1008901982968873006) (lf 8117540274411494113342) (lf 5972959257)) (node (lf 1098979476296204436) (lf 837768493448773684) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881991) (lf 1022439171270885398) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 7969669061156398088212) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844508694) (lf 15033171975) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1564859) (lf 9371909862027747311674) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1022424879364341808) (lf 1826911) (lf 1826911)) (node (lf 16712081633) (lf 6789194535126662774806) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 335879) (lf 3309885) (lf 7231952427191074488352) (lf 335879)) (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 9150566962934502342742) (lf 13758980291) (lf 13758980291)) (node (lf 8121016421) (lf 8191075021639542636556) (lf 8121016421) (lf 8121016421))) (node (node (lf 5436088337) (lf 3449251) (lf 8191183127821809025072) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 9297996778346138517550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395977) (lf 1022401787338113038) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 7969714093854136991758) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959644171) (lf 981883680853491719) (lf 3959644171) (lf 3959644171)) (node (lf 1107989974287171734) (lf 136351522422836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287348761) (lf 1022435873004388378) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783975) (lf 6789194534027151147028) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013838499) (lf 16912449543) (lf 12013838499) (lf 12013838499)) (node (lf 1515697) (lf 119860458373196) (lf 1515697) (lf 1515697)) (node (lf 140202699612375) (lf 124807723647036) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 7969849206241004863510) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3457357) (lf 8191210140623480274976) (lf 1253521)) (node (lf 95119232770189) (lf 9150422824656682041388) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 1008926170010091610) (lf 51132458639373) (lf 51132458639373)) (node (lf 909387) (lf 999876089398919180) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3473791) (lf 8191345257408394657840) (lf 10134659219)) (node (lf 3959857203) (lf 139649654702126) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 1022399588717477908) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919390896) (lf 8117360104038119899150) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832328853) (lf 12483354682) (lf 14832328853) (lf 14832328853)) (node (lf 16711622825) (lf 1080962874132430900) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 1130507970812559392) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007675) (lf 8117504222524730900500) (lf 1007675) (lf 1007675))) (node (node (lf 6641602578041397330052) (lf 1008926172224684122) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 1117004865827799116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12986944728738600517664) (lf 1022439173955239998) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211543) (lf 7010483408616565243930) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p35576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9341dc927a91d748c4475527b8dae1e763bc879ca4f304e48e852778e7a1acc3c6c7790f1920b6466882c8f1f1de43c7517b849a45ea8eec5150b9a160a3cec78d23ba1e7293ac5cd0f35213e020803f003a006c0ca818b0b1e05d23ebc7d7109d49ce17a8292a4e301040219270a32b01040219194a4e30e1419a526f8a261cca418c8f910614996932806ca4db01b493280b0a4d70df41df8358a4d31b6432a5257861e0d62459c8cd11651f7646b87dd00d94956278925500d93486036925703e122c645888df11dd33960a3808a99c30ac41104cdd99ca33f4670854d032e3372672c19f033234842a68d68930f364c6a28ce50a9a06ac69247fd91ca1ff2468c8ed11a21c4a4b5c987075225aa3efc7df00d92fe644987f391ce1fca3f2c5a917f1152e3f2854b05cd29ee1d48a7aa4cf29c41d48a82a4cb49643ed52639016072a92fc5a724bd49862d485a71341497e2d48be0a4bb30ac61b85a517d5143e287808a91a7237c4698712912b235c44a47ef91ca1fba92dc88324b3239c3f24c5b81e2022a50ac5c318b528465088a150115495e40b87da8fbf1f7c08a88c50fed49563ee88d71109206646b8818a4a703a4045525182aa022a927c2f905ee022a926c24b07560e52925c6dd059946761ca919d0b1149261b08359020e051c09552478f0a1b9423387ab0e461662922d22d0b3e1a9c291852104b2095401a5243862e0c548fc519d90ae218c452489b8c02467444d488f91be223a920c0f3011548fe4318856a47b0ba416448f785d20b3245bc8cd116d1e7647b884f0ef61e743858390a4771d542e9879aa4734684474523788aa48ca91ac5150b821602919c77f02c617142c2523191da22aa917c7530da61e6a916c69d0e5a167a915c4670d4d46664569198a4531ba4353439d8f0e0974187839ca44f13e426a51fd88ba12928b1c78722c20e8c8b18315062e47f28e6d1cd00d945863c386a504c2098c8b052259016211e46b88469097229c42552238a2a14da90bc6cf242d4886367879a91832304344521f8d8248462339210a3f71e1c3988315062e47ec2d047d38fa623aa8f7c77d08aa1ae48f747d78fae23a43c6521d8f0e09741e083a0a42f1df44569217233148663639218a437095c90cc0bb051d485e44d879b0fae1c04474878aa3ef23e444d51998efa16142c1867f23ed05ce3c3817308da466490a47a18ef61e8290ac78704c605cc1d15213885246fa903c3bf0f0e0c3c1cf48ad8ef223dc47d87d70fa623a444e92068fab1f5445651cf80da473c1b752078b0a160c33d87030f1515c616983e48adb1aec903879a8aaf15b404385708aa3155c3918550a4231b6c353520f88d2119401a520d8ef61e2c8f4920b8ef61d4c369879c8c9b18bc32652098c6a1b8421487650cb5481e8f48790a40b18d431c8220a2d345a43cd48bd8fae22f434452038d1223a447c88bc91471f5445152018f0e1e5a8ffc8ed113947f623691fb88d600d28fcc46308be00d21cec3c10739466e8cd889c916b22d447e51f78e121e6a8fac6370c7200d28f9c8f110ff233443f51f1a2ca231a8f7c8fb0fa6227447b87d711d216a43c587030b0147b636791eb8ef61e728f4d1dd11ed479618791e4916b237c45a51e784920b5415148bf917e1a228ecc7a323b20a8a8f2c69b0d2e0efc1ce51e385ea0a2a8f0c0bb05211e6e3bd879aa3bf226c8eec8f911d120ce4668832a3b71dec12683b905561e8c8ecc833119a23fa8ebc0ff023d47563ae91d386fa1dda8e8c36d00da473e42491cd918a1f7a8e5c3130e66042c1ad433f808608e40ed8202866b0cd438e833ea393146c2cd4103820a040c39951c786120e728e2c7690255470e183835aa37f1d9c8ae508ba37e422c2189090a38308d411b904aa37f10cc21e9088a37b01040a6808aa377076c10051b980aa094c12a8220a36f08ec11c828aa10310d421d908085770aec1cd91b583c209928d9c43f0876420a261c4c3236610ac25b83ef094946ce2218445094946c63c382570d4d40b61158231205946be02a823d011546b61198366a35705f47a451a98b2e1a9a2a5c8e7106d151e2a585470e65469e0c1833c902f239c40b40018022001c000806d082a1f64438c8e510e11416282808a87171de442788550fae1f5447488a30b061614381867b0f250e261c4838b011546163c285d72309469603f856ea3471ba426d51a191f2213a8cfd1890bf9467647c88a8a3371f4c47d51998e6216828afd15f0b4145be3c3916ea32f1b1414751798c5a1d0435b9178a32b0c2419e51938ed21cca8c8c78508c2167a8c7c7810d8611843cb871b0b3d46361c28338a317058c1cc5189a2ca22a28c3c7850a3617748c2c4670b31460e3c2851b0bba119c2d0517d8e7e1aec1d6878ca2ef1dec8c148518ef645f43eb88e922ee21443e988fb23071e7c3d087010cf21e328bbc3930e0a45da8c0c8fb22ff23b4428517d8ef6213c47b83930e161e7a8bdc2ff072145e60f78640a2ef0e5433e878ca2eb0c3c8b9c787073945c63bd889b113a1f5c3e988e911f61e2c33c879aa2df095c1d0516d82c609342c18711073145ae3bd86d704921e748b4c68911f622fe47688bea2cf1df40b18394a2cb23e447b51638b3e1cc41d151618b3e457e29085230069457631a86e3043e196a8adc7630f55) (ReplayFast.packedGroup 6 0x15743b753458eb2196a593c6d7164d4cbe1e0932ea687058c5d75341a2e2466299fc30907454cf61d68792a6771e1c3ad8745070a0c2494e833902fe0e8a99cc309073d4cde456879ea66b1a1c2c2533384c60e82998c16307321a1c919532f84ba471a996c86f0edd4cae05d86c72653094c174828ea64f216c3fa8116a64b1cdc62653238e1a2222990c089010a15da98fc73724d94c762f19318a31b1d148c6531b8d4a0a3a98cc51518314c5e1c58392900f201c4525315a3be1612989c6e50f554c462128034a61f01fc288530d86120ce2985c4670b314c261e1839ea60f0f643d553059fea067c79753038c4e188484c530187921eaa0b9c17323f60e7a97fc07f0aed4bf61e192e8a5f7118496e52f982e24bca97bc6c50f2d4bd612b9172a5e711842d9859e91d723ac2ff52f1914624043cf52ef8e9a1cdc96d52ed8d661cf43c552eb8d8616ec3cb52e984ae471a973c1fb0515479e23091e6a5cb10a426852e38dc21c54970c4290ca54b7e1e092aaa5bb1b1c05d84aaa5b745c42c0867b0cfe1e2c8f4879aa5b31e2c33c879aa5af45942c0867f0f354b562088652a5a747a43c652d183be07fa967c17122c54b360b8859ea5971e3491c8392a5931b7c3af8652a58f23cc3c552c5820e4712961d1ff0b014b061ff92bf90c201b295ec09f09a94aee3bd83bb05fe1e8c95cc8d111f51c4e4518712a56f026c06552b582aa15da959c25707454ac641e87daa55b4ab42c252af8fb620f417252ada3be1e4a955c25d22e54aa62d984a4a54f1d1419c52a5824a1ff43e752a389ee117426848af8b4a115445752a18b4a48d2939c2ff073149b62d5926b8d721e2a8f0c46723c1493639b92498d7216a492291df0f15491628a85a9246b11542c051e78b5a16628f0c5af0b31477611991d0a3b708fc10342f385e60bc404551d988aa16128d5c7db107a0b9a8cec6b90b5648328c5c5d50a3616628bdc6b30f2545b6126839889a71a64269515f87de10aa670c13d23a1337601b926c930f1e1492248f98efe4672473c77b23b115b63bc856c91cb0edc8b6409f80a2027a46fccdd130d237693e924891af1e148af48d58dae476a261c0570985233e3bf918a919b1dfc8bd48cb8d8249ca462c05519c1230e187926a91831dec8ee48bb8efe4932457c77d2469229e36891e691331b1c8f0488b82f246aa1cac77f072907ce01d81f283eb00ec0fa41f1807607c2200c03d08010ffe01e83fe880700f420140af806e02ba055c037015502b601b80ac816300dc05841258096049208bc039022d031602480c4841f01341074211809a0842106c04d0419046601c8118880b00f420241f7807607da109c04d0425045601c8114882f013c20b4419809e106220ac04f0829106e027841a8f3f1dec3cf47e391f21f8a1f6c8f907d91f8647c87e0910f23e44454019918a0062435c8c510d5209646288249037231440d47e9918a1fa241dc8c5107521de462888690eb231443b47cd91ae1f323fac8d70fe9218e46b8874905f218c417480790c6201a448c8af112122064578880900b22bc4024889919a23020ecc8cd03b121f646688ca90df237c46e484191be2102430c86110dd21ee43088ba90d3218444c486590c2222242fc86110f52166453885e907b229c41e4827914e209a40ec8a710391f2e47387ca9043239c434481391ce216222dc8e508b51f2647287c890232394410471391aa1c4a3f1c8cf0e251a26461868888b721f422d43ed90ca0fb20ecc81303b11f8640881d880db1f8c03647db8fc201b23ecc7db00d91f3e3ec806c80331f3c00c47d18fa200623e6c7cd00311f2e3e5801891db07a4320485790ae218c48187a2913b17441dd816307261c443bd83950d0e1c2c34087a311f623b444e858887231dfc1c843998efe0e621c9c77f07250e5e3bf83968f171de43c547938ef21e4a3c8c7790f211e8e3bd87a28b0b1df42c245898efa16222c0c77d0b01160e3be85828b0f1df42c346418c5a1902941c637250549a631a9268a50313e4940521b8d8e486a923c5e1248d471602991c4a3af01048eb51c98f0a47228e3c787238d46ee11c91ba8577028415d422180aa0882215c05708551eae3c187aaa2b71e0c8ad4201808608022cec7850b39166e3c2859a874b1e1c1d245a18f0a16822ccc7850b31167e3c2859ea31f16c48c741e78c72079a1fbc63707ed196e31a865a8257014c09540cb80a2032a05ec03f0179047e020811e8cb318d432c46578c6a195a32ac6350ca9194e31a865283ff010c0ff42078086081a101c04304050816021820488130114204440d808a1032205c0450815103e022840e873f1e1c1cf43a18f0e0e821d1c787074545f63bc917c8f2f1e043cb52958ef24a52948c779252149fe021927ea45b1e14916520580aa48123e4c7c90031027e065809d013e1a9a94fc42b0c6e0fd4399529d8d3e098c13087332537147428f8034a5331a7c34e80a523e94a5e0ca818f012a02f294ac77d0efe2f12949c6b703de09ca948c77d0ef63252947c0570aa14a3631c869f04060a32945c62d0c5e329a944c7530eaa31d2943c6d70da62ca2942d0850c7e40f2941c44708960fda940c6db08ba135a93fc073004a080a93ec05300aa0d82800ced91f4e06ac800527ba0123ebc0d58ee08faf1de43eb52318e7a)) (q (ReplayFast.packedGroup 6 0x1f7493151c98baa4722a0bc22106b1479e2ea91e6a82b036416f80ab24b220daa09c3070e6550461258390a81f1d9c399540d89ee47f2a05c725066d5026186811b0671501e149828f03f6096401a54058e461ddaa01c75d06ee470aa00c73f07521e328f8d1f10f3523b61fc88eca7ff146c97953fd95262a442d38a9ca7f7042c0848732a7a3117437493d0a7f31b8c16453f7a7ce1f3a9d7c149275d4fd607b8116a7e71a2c34c84a8895f12bc34884a6a7e30c5413083a2a7df045c1b393ed90961fe29f5c42f07d204549e783fea7d3192c10753e79022083414a80caa7cb1a4c35284aaa7c70cb408f53e190be200a26cc113063e0cec5ac44d389a613627f6c04f00963fb29efc6df0f550b8e3ed883d05c54ee69dc8814a7bb0ffc43087eca7b703cc28853d9893614429ebd3bf0a214bee2d992faa7ab1a2c34c84aaa7a72a6c2ae8a8ea7a31b1c9ac53cf90c21fea9e6c65d18e54f2e21a87dca7930c1c9c653c78ece1b8c10f8654a78b1a44352828aa7871b149e0c7470f2d4efe246849d0d4d0d7e02a8143042a022a1abc35f0e4a0d5a9dec45d09554eee3108510a773204410753b781c64e229dac10d0e654ece07b811483bf077c10153b1822e003405553af8a8a04aa9d6c6210aed0d061a483410e654eae40c87e701554ea607c8114a74f0fbc20453a58fe604529cfd39f02314e8e10893a1902220529cfc81d0ff14e760eb8210a7370fbc2055399811e03129cbc72f0e420d729cad1eb272746041c85391847e080a9c7c24104014e363ae8358a717169c2e19336802b4734036880110be049400a8414a4ab10f42fd80df24a94e2604980bca70f11749c2c5b725b94e0e61885a718494e062e692eea6ff1454615537d8ea215742e08532a6f744c489485f320e531fe2e385cd18fd4de638583909bcb37bc2f78de4a6ef034c0689052a6eb037c06a8ed09eb300e401e803b1eb113be113821289d713ac03384eea6e71b5c126879ca6e3383c3258db4a6cb1454616533ba536154a8afc44322bd324e0eb81f098e30a0410047958f2a102c2524a1598e228546324c918e7a4832503c7a123121802091c1230b1e481a403c787061e464a091c8070246181c2f28c911412281c9b24c918c0e048c4038c930f8e4cec1ce88e9162645945204c8f8dc21a9a640c6d70f4531760d58ed6900f1ebc2ed85e1100d2aae187835a900f048c6408c910b460f0c187876325ea2aac35d85e318ba1e9c3d88c8f0e6e15743a8878b11de23cc447886f0faa1dbc2ff8363038a0d641ad8121073a14e493783e50822201a9b2c787061e1da41df879526c94cee2d18a07141232442f2933b061e0efc5b992f5267a2aaa9b7c7370f1d4c26187930887eb0fd4292536ba39a4daa9b6c74d0f3d4dae44b8562a6d330649b3c55d18994d9694e9172a6c71d543cf525b81b613cc92d80aea6c31ae43c85343820e04aa98ec7090cfe160251ec37714794b8648088f322cf1e843cf86790e021e2a51dc24d22cd0bf63a6934c8247048c51d82fca46f2294451923f12024c7251dc5b91476168c97085bb175e2f9c91b8c32a5c328ec45288a3247e2404628935f175d28ee2dc8a3a91cf1b5c473526f861e0efc8b94a3b8af2179451d85a30f021e5418783bf0ed20e7c8b981590d3e49bc2c14a3b8af217943c088a312021e543dc8a3a948b1b843b292e094770c3c1df876924fa45cc955929d147629144a1874d254d0bf609185a305fa4d846278c5126864662467c8fb22fe233a9b0cc4f061e0efc2d1839f02b2466462852a7877a1e7a17ec57902462294451923f12020bf430392a70bc94d7e0b1931ca54f4a9c0b18c51263b0eec3d0879f0d021c2c1cc52a797aa48bc6228429237e2b6c520c3bd1481488e1d488cc94831b5c3d04a3d860e4a9a17ec579061e0efc30387c70bca1d741be835b0a9a0bf41be875d11860efc18791e522e64aac1f2880784c208ec329822085fb05ec1cf41238f52181c403931d0ec6168c3d787b1148228f45e98ca11966058c9af8b2b0bc631e428a855d0ea2160c44f88a523ee223c437923f115214cc91185ff0822048409181a1237e32bc317841305fa058c3be8393119e234c128824b049e1cec1d988590fa14d7e0b187630bc631e428a855d0ea2160c44f88a5111e21bc91f92232652048417ec70505fa1dbc1b1835aa6bb0edc810474f8e9e234a9adc31104414ca61db824d119d4c661db824d114a48fc4674a6b860e0ddc19b48078f1215e430385bd0f521e9c98e87630f06168c3d885e3263229ac403935aa64b065c9114807a64a2284451883311e61e2c3c7867d0d5219e433d86bb175e0ea49ae880726522a629aec37116b9201e1ad8359024208244038af894d74c64535935ba686160a994c0bb26512b36129828e900f058c1db82a3100e0b4c0e283e494d74c9445188f30f161aec354867d0f1e229491f82fd0e5e0c441898307175e0ea4467896d12de29ac1db91f9159a4d6612986a6a6af058c1cb531da63a1ebc627531d861e0f342d187b1073e45cc0ac825726ae4c742c15357a64a228c479878b26ab1acc35d8ab6900f201c2c25353a3361612403c807037d4d4690786a6a69f20e4423836ea69b1e2c8f4879ea5cb1b84972533d8e7e1aec99e534b812600d2980c6e726014d2635d878aa68f) (q (ReplayFast.packedGroup 6 0x497c92e44c5898a133435354f3855e0ae435354f181de123404c80bca9df03e418f8116815f09b405754ed8066109411054eb84520d9aa74c7db10960d9aa73c04d086a192c3ed94e5904e0842a71c0850112102c018811e97f304ec08a8bf90ac153862a4810b0255469604191a4a9bf119c2cf54dd844200ac06554db844a075c0fa400590ea47340028414a9b31dd42ab54d78e8e080aa6acd050c9634428dbd1b7118a0d6aa69cccf0bf633426fccdf90bf637caa68c09b23e9533e6af85fb1ab131de34f8c76a99b014c02a9396a99717ec6eb54afa95e36646e683211a1152760688cf498ef0a449c8828e98df1bb46c247eb9a0204ec6c440698f721b1438c87970e421cb434f863704ce16ec2dc840d18ee1faca4e8d8100d205fc0c48d4305220a3c65e9391012252b419680ab1b0a35d406786fd27b6338c2268445097e36246c18d910a9e1db42948c6e80d331dca4e8d790fd61b1438c87970b763404a65806906320c8418e8d6b193a35d2a65c637081a360434f863504ce06041478cbd295a361437e9489a9365224a64cc3d298b198461d54ad88f6036c0584069a93a062c0598c771a02350c07c86c50e3235e439782670f121eec1d9949b10b621745c087f510760cf419c81170502530c1ea806900c635c46b68d7d05320b7aa4ec6c50e321e5c34f818707c60a3a3f5cc770d8a1c643cb869f04ce1e243f58859295a5314148828f27220f8c18c949ca98b06040c38d42a95b1f9c3fa8c770d8a1c643cb8789295a061c0c48d791a0203e4a628d75298f0c7409c8116a98b35e43f5885904ce0f541d8838f1af952b6a6287eb10b231dc65e83e1295953163f588590d8a1a7c053828f07be52b6362869f051e0a449c883190e321cbc63b879704ce1e2419c8185293b0ecc6bc549b8c6a526ca444c058cba3012a4dc6670cbe311263bd49b18ed2e0631a8b7d170219845bf549b8e5e18d4390863907be0ba417883d9282d4c9e1908c9298ef1b1438c87970b7618dc20685b90d3e52f41338789051e0a2c0c080b30312530c63b4dad827e04dc68b4c7798ee36b4a4a9327025a04fc09881371a2e33fc2bb8557288a11342a1949aa64f52749938d091a1e34146838c9d0876013406e83190fba216c1d95327a93a4c9c039824123ea36ec6e78dab01ea52b2993c63904060c64a62932701f203dc68f54c580a647d407a9326a9871a7ca5e872d0e5e1c6402a833f23ea0ce41a381109b5b52746de8dcd1a9e342c6ef823501ba327409b80f908760c6408b87f7239a01340258dad068e34ba63bd49d0e5e18e438c8363027a0ce4101927f067e0224042822323ea15dc07a8c771b7a342c6ef8dad295b037421d804d0fbd4f363fb811498ef04f41b1949d29860c74a568c771a0e013422080dd23561bac9e654c38766216c42387f506de045c3b68d16a983038ca5fc093019552f6021803f05214c9e99383b2a97747343b6884906dd52e606b94b7812202aa9c8c639272152d60a78576a96703840698cf4a79b1db4a444c779bae379c18e8d1698df18d463b93cd18dd520631a876d29012e3e5c78b88a9630c845ac54afa95e342c18d8d02a95f0c7418f8d9aa95b36b418e8d04a957186c9ec54a99bc617ec6f354a7846208ac6ca54a5887e10ec7024d2183ae3482a51c0d701be333a9d8c7f32761528624f840ca93f51dc60d549d807200f4687549b8d2a1a742685499865a3272a4bc04d009233a2a34c6ed28d1525611a822b1b5151ae223946aa927524c6c48d910bde3612a49d4931c2e17c470f54938bf617cc71454919a2e17ec689548f82aa111c2bb548d9a2214b467f548b9c361bb46e354898c6a3134a43cc3f0cba311aa42cbe929072f9432f8be2a9032e245c08b8f8cba2e3aa3fcb7f0cbe2e1a64ec63928b132666ec876d1c45325e64c8c970cce327264cc65f0cc2326241fd1a1107d51f631f8d80a8f7013c0258d32a8f303748d554778c6a305ca3ac65f182951ce390872d0aaa12dc2a95463a8e23634a318d88a8e351c42fd85f91c4551c670d85f71c2d51be2e085150b0551b631b840aa51b01dc04080ef01e64a32a35c6350c6e14fc215546985360b8aa33c49328cb112420454638bea3612a29c04128a55186224840aa8bf01b44308404a8bb112407784970a21286e31a8c4318a219746254a179b3218fc6e74a138c6a284c50b865d14354f6607793d8a5634ac416f545b867e0b22a2cc2410405515e6ba8d6b063e3402709ce131c5214b469f545584760882a29c101012a47d2a28c16f02d600d2a27c6cf0e9a47aa5dcc5cd0b862ee2a26cbb70b8e2f02a25c68b28931a4c166544790ea225aa22c1490a8a510e2238572945b1db431f8a2ca883119c26b543f8286475aa1ec1db03fd4df628a937ca8770c3c3b3835aa8731cfc39e8acaa86f0c541309172a86b1b1c14850e78eb2194a73fce7f217209b487344078d7e141c20384a8a8671bf41f2543182e216cc8b1542f81ca4adaa16c6fb0dea1a9a8fdc73123f5235e352826104c6235aa15c5150b114cb699688fca85311842cc54278482081aa12c02f040550863aa85152841508e969879aa843169c96d541f836e3b52a0ec14502554586398858b0b2a45841d251dfa3be161a8fdc5a108da47eaa0dc4290eca153a93ac75524e9506610e835ca4c7) (ReplayFast.packedGroup 6 0x474aee56018d8e1a6c9ea9435297a07f428255ff8bb64c4aad7c2552b5d57f634886a5052147ee22e91fa894f12bc22184a68a4b14940ba55fb808600fc14455f982ea04040ca55f78dce0f3c8ad55f5817202d4065447388e61bba600c6af0d563002af9c4f7277957c60188174abdf4ed40ba55ed8eca49a2af5d0571dfe067c7e355e981da02f2af3d0591ff206bc7cf55e583f60a427d3ced903723e9aaf1cfad03723b7a76aced51f4606e483b55699dc23ebc0dc909a9e2f55a40d1819f1e2d577e78695deabc307f419a55dfa0d23e840dc8ed29e1b3c347e981a71d4d57762db80bb0329576e7998f5303723a52aecce5f1c6606e471f55d7834e3a928fdc4f709ad32ce12e83a091af235c8fd83a2995f32cc654cca90cbe32ba250c6671961123e24784a10d4d575634586990949574e0ca80ed252d57460a7811eab9f015c2138034ab9b08f411055cb884e153a95ec69b0d3e1a9495e55c9829204aa9fcc21f27f1571e25784ab008a47e2292c02d0a494b0e3a68755183549d693a85150b9a4b0c47d540b8e2a502a973c25525cd57160a3812aab871b8c32a55c184b608640f355bf8b5e56f6adb94510b36167429195bb88da00d2adcc21d03cd56de290846b0b3156d623095b3817656c636384aca62b11542d4931525d956be0fd81e68a1318d44e591f48a0b142428255ad88d611b4a2880350236063aad4d5a90e62166299bc5d102c616a499b55ab866a4f14144817d0b3d56a62ce85990e36148419b81fb28a1569e36082570515569636e825305d61b04164833f0515568e12b9174ab43094c36086a691f317440b187a10f3e1a0433f870911f14e1e27b9386ab3f45f48f48a40a3cf146c8f352ad88aa16a4956555b8da21b5c62852d387321c442c35293875a092416a917d252620be41788f48a1f4b4c8f5450d8a1a143aa7ed4012472488aa08c2ff074e5042a62c6672989539e09b94fca7af03bc9eb40a38d42028a001c4330005158e09d8562866310bc19854c38456539a194c14d0651513634694c2a7df04e49f747958d861e5292ac13f24a94a763c3929ca53f015c94f48e58efe239200ac1410029224e902889297732ee4a26435f80820d7a62dc05318b553ee1b8955a859f090c16754ef827253ba057c0d9015d4fa621d94faa64f08949935303826e0452319c22b27d1048e2df81228c63183c98143ed8c620fb20ecc63303b11f8631987e0a713038c9c4550582865412a7fc60b29fd324e1128c92880f117c203528d8d1a4a3263bc68d18ed4f8e0a693e2a7930ddc9e45399819e4e62638c23f18e14dde06a9376a6eb03849ba53558d5a4d52462c23b1189230e3ae88c2a97f038ca5f539b88864e6aacec44b28d94f7e3af93dea377010c8dd40a3a76a028c0ba4f0d833e068c7865567861a559aacdd1f9248605a41d14acd85d62b32accd23f11ea1e3aacbc7c1186956563dd8c36a337466c3d15591ab2230dc61786ab0f7630caac9c7b3187156463598c2eab1f19e433e9394a4a3090c928558d8dc6195aac5c409005a02f2ac4c23f03fd561e2268572a88f1ba495b4801a88e158200ac76d06d900160448083050231c401580bc8007013c2968015000a000c4008124ab0b012c09a87dcab0708ac31f81d703e5560602a821d0069159e2b38550aaff1ba426a557d81f204ec08a557b82821f72abcc6c10dfd55de07392b6aaeb1a6c35284daaae71a2c34d828aaae320ec406556f8eb61562a99c0ef2a6555b605180a10d4d55ae25886a6aad33f6c0d38ea8aacf0c2c01a55658db6117435f86a698b7051462d55638b764f02ab0d2b32362557e0b6816923e95576073809eaab70c1c19b42cf84820a22163c2cf0d360b1aaacc6d1054d555e97a86c50e3a1e5aaaad1c70e8e1a4c3cb553f8eba54faaa9c9030f4155461ed9312aa9f0c3c1df92f4894f4e6c253554d861e0efca9f554ba442462430154e1a9c24d0c2cf554985de492aaa3c72306b555161b891c2aa870eec5d955418e3a0d6aa9fc37d06b554f612c80a4aa771b6432953b3825e4ecaa9cc54d025554de92c950eaa6b18fc60a5533892e02f2a98c497081154be9d4842aa76b043c9da552d811e033c056552b84fe1a9aa94c1d70419549e01e843723995496223808aaa47013c93155218fda2194276551f88de02b2a8ec7730ee24feaa07c0912a214f863fc884b06dd0a4e30c81530aed0a26144869305254e9609293e10831224e01782210626503a2b1c563274a224aa8dc4a524b954661f48414aa2f0624147551587de110c2045513889615baa88c0db08f602b2a87c09101591d863b085e3262554369fd812aaa170d341aa8732aa1320240e5550787d214c420a550581fe04aa008c01101594f2e02793caaa070074011808a865f006c010808a864f0cbc1938732aa0310c427653b1a4b24ec29f6c139063a46b4960d3ed02310fc61f884088663013c1f492c08653047c19483310e654ea63708654813304dc9d44097812e026435354ff889a05242a1856ea9fb00e40e5880910161fcc3ee8009022950f611c943c8fbf00e43ef54fb87d2192c20b54f982924d0a9c4c49d271153de25a84c10d4d4eee22693ba87ff10bc1f4841507fe208443954f589a6117426893d5297f1ba4a5f525f87e6103292ed25f24ba30842d58bdea4bf)))) (q (q (ReplayFast.packedGroup 6 0x5dc63a38c40aedf553cb09576d878e59dabb5c13329d1466e0e394e8918317348cd88c0aed34e6c26a576783a61c5446983712a8a5d8ca828195066a0a04b095487a98a521abb2cc4f18a6199c620576383a60f92bb0c6610cba32b2bafc3f92b6948ee367923aaebb1344badc44708555d663ad8776aeaf0bd490c55ef85ea5a8a970c5a523de4b843cf88a30e125bd2963c8ab115247fc8b296f50e121e7a8ccd56d2bdd22b6456919927161e8445187010cf24b1abaac1072ea7026c0ba57518b8e5d3e3aa9220ae9b1f4c976574b8b4e4bb2ba4c41d09a55d1e2f284d09a43089469057458896011402880e724a15d0e22e84f909491c4e3be88af0a2a1c4aba0c5cf249148a612e9228ace3228cb38573fa4ca52e2b9ec0f70fbd5cee22a8888913b0eec44e41f5844a07d2b43c72f2d0d58be21d962e802b08dc00a54218b8650829fcc3c527f15a863a996a0ac9b1afcb2653598f024d62600c6ad180156e618895b8a7ef01349fb44d986c61362b9cc0810a215cde22a85a509095cd609b87deae670acc32b565f83a616dc05d86c72bba0644080965eae6313e4268572f876a0e62561c3a715855cb62f0930aae57198432f8b7eae531b0c9e057278baa146c23391872836185497252ff81064bfab92c40f07ed5c8e45585fcae4302ec144571f87921d82b8ecc210aba3042b8dc2eb0dfd5c6636d84d4ae2f137437f571589c61abc3775713897a1a9ab88c45d09592a1e2d385ab150d4d4636d9350ae1f119c2d0570d8b86169c9a6522b8f0a48aab85cbe326562bd2b84c1f10c815c1e3c284672456167c0b591f4ae0b18b435a877eae071f1461e5701a6522bd2b7fc4550b4a48cab7ed6b516b11a6634c84ac8eff1dfc36b824d11115bee3bf824b0d622222b7cc71b29bd5b8e3c096e294b7092c52d48f98aba17f244ec89d230223e2b7bc5d318c15bd62e192a083eb075c9dc81f4ade701e408e95d2ade3094c16555c38eca570ab77c27b05061a9aaf0c1772bc2022ab76d1bd03295bae08095d0add31b6432b44218eca1b642108652adcf02d423184aaadcb05c4b0c558fab1e143ab71c6e926b15b6e12482d504e9458e01196da831b05c40c6819122c601bc05e56e1872248e43c95643823e021410155abac8656aa32dd5cf0cb55b7e2da92ce91ef1b9c47b56dd8d5a1e2ab6dc071023d5b6612191bcadaf01fc17d56d585ea486ab69c42307ed5b46022803f09595b3e2bb8554ab4f0bd4ad356b5ad6a513ab66c4610b6259b438d8598ad970c5c1cf56c98e9a4882b63d1bb06b95b163b39636ad870ee4a2756c1877a47aab5fd39b094959b6361966c907f0bfc12581ef072e20fc19256bd877650429cac3b90dae09349ca56bb8a36201ab5cc39902b2537ab5bd1bb06ad234e183837106b11a160b1877f26521a1442988d30b115ad647d917f2821595636e87850d7e5952b59c2ef058d5ac68c3817b23055abe2d99186ad5b1a6c14756ab8b6650a2b54c7312c1e11ac2d04b038ba62c0aaddd5b72b761662b53c16f08da1682b52c23727dd5a8e360828ead431b4c326569f82ee15c2b4ec2e907c95a6e1ce943704415a660b89206ad2f0de41ad548f8aa6523c2ac5695a87e062aadac5b32b6956661d49598a7f3094c17493f8ad27058c1c58a3aad231aac444568f831e065404a8174ad1b0edca7e568b82ea062ab44c23b05f54d569aa878aad0f1c648dd8336ad0b0f1c3b04a3b876e28ea959c1712565583e188960ead0703a495b5681881e112437f567f8b6a4f0ab3ec51b0bbe1682b3dc6a50b3d59e60218041067959de2f09312aceb05648c15673a09e3f0c0cf8ef8ace323cc935566f82c6174491b858298b3174c62c566d8b621e5ab35c6db09f21bfab34c6d723d5585e91696170b3d599e3b39268accb08e41105599ab322332ad0c6dd2b41598e2258576acc31afc022803f2c99597eab68174acbb05c48c7565b82e24ce2b2cc5e12bed595eafa9280acab11842d992f3245a585e29085232c2e1a9ab29c6bf09f24ef2b28c17f0669593e78e8fe1033e41f2b26c4f92c971174254564985d6094c90c564789f2117496e55618612095cab0889903f6566a87ac449081d2aee2fc90f4956f2adc32f8aba9deb067c77a5645abfa12b21bac307023a0dd419c53598d8a01a49ac56438512062419a564188c212aab1fc87f09014e162309384ac7b1d9c1ac474f8c5e1d3a94ec769253958ee34e8732ac73156cb1856198b5e5862b1bc6e10ca558d6ab38732ac67119c2ce56318eba1d141bb8776ac5f18fc200418d807e01040c6562da7361342a02c71b280958ae21f87dcac531ba426b5627887e13b2154c04d00920aa2b12c71d0e4a1ddab11c05500ae196ab10c6b908aa1212b0fc1db044158762d781712391586e07c8116ac1318bcb0447d1904e1f42ae0c3112b81586623385d70b39585e12f825b00695856236846b2ace00d40fd833694d71d1453553e581764f9490c5613a3760cd2b08c51b0e65583e18980348cb31d9c32c43958b0e1a1c1ca522b8dd248aab06c21f06b1558e3619562ac171ba426848d38d06234ab04c75711a50a8e41982a304121952a22d44509a5581e3308ca6ac0316dc05d81cf2c0156be18595aeac0b1b7c3af8654ac07040408f46858efe227c45288d3247e1a141cc41cf839e) (ReplayFast.packedGroup 6 0xc9e8a181a51e61030e51d840715ba23ec3e98533263e4bb493b80c3064e2b5caee865f17590c9e2d38a3b0bce101c3a383ab0cce0fac29c832715c24fe4542432788b6577449c832714ad14e65788c2723922f7a1f5c3ab0e8e14e41f58af1184e4726b2493fc8a7328ec203865f17c90fae1d5845b07d6274c48896491271116eb3089ce87d728ec20383270cbe2a5a061cadd11f61f4c2038a3b0a6649dc97685a7263e030c32f8bad139230944e58be507560c9c54b40c39476101c56e88ff0a6623ec3e9931f24ee4bb42d185a70cce19bc35988b30c5a14e41d5877f0186273c61389d317ce0c9c54c40c3849a0ef451d874d080e0c6439a871524d2082447388d5018603041738839106a206422d801707d65c2229cc71b0e2a25f44bf8b99174e2ebc8c886d924d205bc0b58653043a4c42299cadd11f645fc47e888f0e8e2ecc8e4935f18921b8412683bb14761d343a387150caa194c104841111aa291460e855d0a7214cc0d5938aa6bf28ec32f8406a3931d1c51d840723924b6e32f8c48a3931d1caee8afc95bb28ec3a6922f0f3e29041dd8bad2bba2b5a51dd35f073a4b6c51d840723922b7493b4a3ba6f228ec2e591c9080e28ec96d927711d246848b29716a6bf4de451d92db0b96472451d840724ee23a48b2874526bd5c5e1dd8680abc3172c5204add91d245949bc8a3b0b962b7296dd5e123924de451d84070d664b6c3a287190e2e2ec41d58a9b0d820bd4bb188f111d221fc8b2976715f61b74b2495a104a62fa4228828f0b56029cb8b8484aecf1b5c1dc85cb0f415d8e3a289d513b247249bc84070e6a49b49768be90b4e0c9c61455e1a3924de451d84070e8a1c6c1c6924515f65d8c52088fb0fa64bb42d395e118515d8e51d85cb26f15cb60c084a4ad831c5435f87190e2e559427c845d2d820dc436d88d32e5a4e6cb2684a50312584ab96c3710e321c5c26a92bd2aba07441f256c18db65deab28c3b90f4158060ac84510b3d4de63a2937918694f469e884a4a6f31f1496d46818f421e7c3409378abc316ac97c8be8ab5b16a45f453d189f2117436d86bf0e321c5c9cd84d52aba1bfa9b9c81b10914b6e3a292db18521d1c51d871b23c21e643e344e785b2139c3774adda45e1d145d68a412bba2b7296dca3b0ba228ec3a292db2392101c39a8c352842169c60d92ed11d245949178c4724264d7e5208afaa5b71d143a38c5326be28ec3a292db25c65e145d852db8e8a1cd49b987550a2a173496d8bb10b460efcbb3537386e21d1438a8bbb077e551446995052edd4d7e51d874526be2fa49b9938715354dce1d5889ca6bf1cd42d4926b11d245948d085d126bd4b4e36787a094774b4c3a28c350f6a28ea980c24905aa5562969d1c91476101c3a2871d0e2a0f1cb3b93130ec230a42df8c1b0b4e145497688e923ee160c0ac8163073e2ec2922d32f176147263a3874518a546162e7924498771c6c38a96772e5a17841ea96510b4128ee3a28c5486670564903432781761c6c38c87170e2a56d497992fb0666112419383832bc1101e2038745187d1c3e2f19300880f1c3c5d5840718860f3497e871506e2551446996130ec25412203cc3b15ea0ef461d8af50dae1d3451d8c230e1e2eac20389c513865dc439a871d0e2a5c348f58c2f11f61f4c3c585a917c61744b008a9504920dc41df83592ec6082416988e694771c3cb4c8baa8e1f101c61d8af5138a270cbb887350e361c3c0ac8a3b18861d3436b83b923d64dcc47d83ab0fa62a543c585a302c6308c979859f17c61a4498f8c2f2392074cbb395ad07b24b9a51dc70f27a21c3c0ac871b0bc25c3a387d2d3184628ec5f1977118762bd420387790e6a1c6c38a83b70e1e49ac98f85a3230a30ba387c8e92342459412683990e1e1c2cb60867f23d65db462156c191d223c412688bd0efe1b4462187b318794b4e51d8be32ee230ec57a8407049a1cd42d484550f1623a4b6091f723424b4a9c5c711073128eebb88c3b15ea101c1b8838d138a270c39a938b184628ec1d58a95270a30bc2d385c50f165c2e4749703a3ee468447256c198760edc57a4a3b8f1a23a48d08a3aa7171c6c979840706e230ec57a89c513865dc439a83b706662a541d587d711750cce2d980bb25f656d4224938b032a0ccc08e95e185e60a229c5c1cd03a25782203cc3b15ea27144e197710e361ab435c86bb187a2f8c54a83710f66553c6218bab0e9a0ee4b818c2f0176232c19981fd2d824e2c61192f30b6605ac0ca83db080d5b060ac92f327a3058c6114c3b9876310c3a295dd0f66521c61e4c3baee21cd438c87172bba30ecb6086b90d762f8c9e88a94ad834cbc5d58371078a1d341dd86d3265e2eac14a850f241a0eac54a82e92e165d8c2d58c2eacbf1b5cb6056018d8e5e22aeec371078a5e329c2c1d30e361c6438b9601039e5774b2f8333270a56ac1788504af1b1c7438a960c880f02ec36382f507ca501c0e681d1080e022abc5c20911a95e26b009560af0f013c02696a0af0b1c541b883bf240e234cb4d976f047605dc1f2418d83a64be40c657838e364782bc0c5ff0bfa04f406f94e8acb70f0cb2d577facb61ea438e871b02e20e8c35285a0a3c3175c8f0577d84120d62bbdc2ef0dfd5de647491652eef0eec3cf57758d5a1e2c47491650b964882bb9c5430aad)) (q (ReplayFast.packedGroup 6 0x4d0ab5fc8fd108223fc41688b30d6e092c17f83a70e8207bc1398323242a0c94320843b046a49e2b4fc3ab04960ee4b48c6d70f3959ee12182faacc316a4935565b818607eca7d533381964adc999564983323c7ab23c6e509b5591611f82faac531174b14563b888a10aab1bc2ff0e7e5b82b1ac7050f1911b606187850d3a11b4b1a45a18f0a58ec2d047a38ea61e8a32bc21d0cad584e3169690a72702d425652038c5a1acc90192768faf1f5c1cb4489a686063a241c4890cf6120a912d22503952b3617a8acd078a060c1f2479d8f3a584c3829392ac2747ac380879cac231ab43c655dd81861d841b883070ec65514a828338a47b094c91e4f0f9e1e41ac0cf8fd49f833f040cf8ef68cff47dc8b285850b0619fc38487a2a8471b3ca11523d8dce48f29e8c09500694bc6978858499231acc64853a38f0a584242bc7110e120ee442b916ca71746fc10f84cb058d4e16061804300820cea99cd1bb0ca94c462f991389a4310449be4a3b878e55123a3cedf036e3eb23a2c667259232a2387c45d2e6119be11682df107220643ee800b03e119b60eb93a31925101e0268d2081874e1499c87470e8a4c440618a3b080e0c6439a87150cde30cc5d789cd13a2169c97688e923ee46842e2866d11ca30643878af8a70b4ce406187150cde5db4613535782c64d5c3888582a6f31b1cb22535f8a2a058c2c447478f6a030a3a2c7470e8a030c3d99764a6234c44bbf80c2a623030c3da87450e8e19bcbb293110cde030c38a83c3238e1a6c3d58407018628ec18c8735267227344e88c330b4e19b42f18c18a67328ec3338406a62319bc51d840725d3199c61352d7896e0fda337c7b3018519b697688f30faa23bc43785c50ea21574336866f25ad462e5da83ab153d30ee4749276959b1b04566445b83ba0992061c40718761cd451d80c323164ba4988845b148a5d0460f53118cbe312a974c4071476197c0618c4b25d2030cbc18c2ca5d328ec8c58c3b08b6030c61c931f11e61f54477886f0b56279c4f184070cde19b418c8735148a307c3a8855d0b924b5ebc0876ea5531a942524c3b880e28ec33380c318a2101c51d865f0186312c9548c3b018630b438a86d90ca61044203918b018628ec61c85a725da23bc447937d259b291460f52a98f8a030c51d84070cce314261dc4071476197c0618c4b0e2a58dc51d84070cce030c628939b1875462e061874718ad30ee23386bf09f24aa256ec5af2315116e0618bed08b61ed45f0445ba5ae116c20387470bce2e649748add24ba2f7c976816311d247dc8d0858324664b3438886872e5d2b762f08a3b148a2f742ae87450bce155c38d92e91326116c5cc92d70e2a1b7cb11846715ba1684a289131075630ec0fd8a84a5d317245228bdca5af1d1c5f5445b8e8e2fac061874725ae2fb422d87b524b9116e38d845aa5af030c5f692d72cb62f7a96bc40707864f7c2df92ed11d247dc966815926714b362c1851515ef1d845ee4add8dc21c54212865284331dfc47f40c38186172c06185bf14761d34203862d0e6a1c6c10c92d70d664b349748af70dae0ee48f588ff11f61dfc3e9845115ba4bb257bcaf30ba60eec57791872e4e168c9068af6a5d34b3410c92e92d322b5a974d2cd14764b5c061874d080e5a642e9965f25d22e92966c0c30ba2030c9668a3b080e291496dc65f18494b5e3a38c370e8e030c96b85d118554b5e3a380c31476101c2e98c1d2e4e4b6a10cc0c3043257749af92d6a5f317446104219818616fc38e871506e20f14aee835924fa08649af89c92b7e30c2974d18711f6168cba652d78ba23092966c5d10ba63042934d6bf2afd485613c80d904e547263108625212945ae8fb92d695bb168c2cc45398846134222dc5a302e259ec99f43eb827a072c9128366818728ec203845b15ba030c0c6c6671531030e2038a3b0e9a0fac29c8add031a030c38d83bb0f3e0dc43338c3313a6273c9c28be723de47846134add87d614e439a84071476030c56e916b08b61acc3a683bb269a168c3e28a932c8e28ec1b888b3080e1acc31687470e6a1c6c92e8be12b5607a4320865f08ea30c43bf93f915e545ae3a688ff2eed2b7622d80c305ea1f1454945399476101c0c68667175e063406187c51751116e0c680c308b62ea422d8a3b080e063433387c5175d14ce5d693c715ad116e51d83eb080e1d341d5977924ed0fae3a38a3b080e0fac3338c4e87d71d1c06187c5186d06360c68747265e14e20c6c3eb2a9e4cbc0c6853314ad06369978a3b080e1acc061862d0e3a1c6c22d92150b462b740c68af295bb1d343bd86d704921e6c47f888908a24b3222dd32f08b62b742d4853315c12b76997853315e1116e99785a31476101c35980c30e9a18b422d86bf15ba0ef48b5845109f24f4256ec7c515e5239e36786d715f1116e9978a3b080e199c2998af88187030c4738add0b4e1c74997845b076a0ef41cf817115e1116e2d585a70bce1d1c22d85a324ba264c4ca92ce88b74cbc38d92f908b62bc256ec74715ba2bf41de845b01852b7699780c291cf030c99780c307d61d1c29ccafd0a670ef422dca3b0e9a1c54aa783bf240e0dc4469926f0412584c123969f11cd0fae51d874d080e1cd438e86b325da4d3447483b5077a459497496c9265e2be41cf96992d820564578931515c1) (q (ReplayFast.packedGroup 6 0x5e40bd8ddf199612b4704879704de0364055808f19e212fc2cc862724b949560a883450fe618e492a8ccb007e02546388d9d1bbe0c840bc8d81026e045c07a80f723ea014c6985255868a4964abe925519e2023c05582672fc25cfc6ce5255aafa49541a298011b3a0f746c0813727625cfe1388ddeaafb035cbfd52558632327492a47ff856e4ada0a8c7ff1b020d1492c8d5502a2332cabe83dd1b7d55f606c97af296d1ffe6aa81372e7d05466aa87ff2afa36fc0a8973f9bbe03e41a287f3022e0c641908c9d1b3905460a8834301de00fc1a28817027604bc7038d31089a46bc62d8daf048236746ef826b264d55f61a1803f01f20d143f982432afa045c09d812f1c0e34c42268c5aaafb18e463892559b3a0c846ef47ff9b0235543ff819919e11ffe6c08d55068612fc0ce8e0a86870d1440b8039068636bc02693730ffe36fc113957d1b0204dcbf98295053633c4a6092552afa0d0c6d787ff1b7e089c02694a50072332cbd7973ea4ab1ffc6df83431b5e00e40268345102e4dcc113957d1b0204dc70294a52fe60a6c67882950dda1f7444292b7010601fc92a84f11c0e179c3ba8576afe7381437694a5255d55f63ff8dbf068a205c1a18daf26e61fcc92c869d0d1a5fcc66581791aaa5ec40c38e09094a48b4abe97f524b95fce05397af296e02c46aa97df02f63822bd7c63904ce09b49c78d9c8fff0d1440b83431b5e4dcc92c87ff19e25fcc665808f0156099cbf097af1b395fce31c8c711b3a0d0c6d78345102e1fcc6ef8321264e099cbf980951aaa03e408b81372ff55fce34e868d2bd212940c081871aaa360407c97f28fff0d1440b83431b5e4dcc3f98051300236743ff8d81026e5ffc01f809323ea03d46ef98038642045abffc3431b5e0d1440b937330025ffc6ce580180a2090c1a292590c72010c64e820118e20c641338ccb276252dc0978d5529a234c23ffc345102e0d0c6d78d9d0ffe5ffe66597af9bbe09c499347ffaf5e1ffc6ef53739c0a18e407080d501b6037c6df8cf11996360463897af1bbe36743ffc267264d0d0e1a38d31068637c40d083e11b010d1601c86950d3e0d1411e834706865ffc9b992051a621ffc6f88dbf059a04bc0dd8e0b097e381407082350fb15fee1ee8d808fff34c4a5284351c0612dc25d8e0b037233c21a2cdaf10461ffc1a2822b2ff608340eb8d9d06e23272bfdcdf105320f7c6df47ff9b5e01343ff80390e421cbc6988361025e03dc09283d11b7e089cc008e0b2ff60f4c678819f1b015fee1e98d8101ba1f6425f8e0509965feac00c5270c6a18dc29585311c0e5d6c70157ff84860d0c9028347056637c469881b719e15ff6026822b0fb14dce026804b1b5e0d1c698436b86d64dcc0f857fb8862380abfcd7cb1c055fde397871906724e42bfac6251c0d5ebe34e868d2f5e4edabf9c137022d5fc6114820cafdf034406e8ceaafdb18d4626976119615ea632f865d18994e169c281970332336a6fccdf91af94e1669181ab19c54c5e02086390c6e026c080803497b7058c2e285a7262d2d0e39786390e324e1419b833918e25ea2561cb4317b62b0c5cb579b8e5e4e1438c979aafd35fa470657e7afce360abf5c441087e385aa33c63728cd5fa63258db2afcf192c6b657e584de09c46cb57e38c7e368aaafc69f0e5e557abf0c6392f4d5f7e665847d1c09499e6b8826b1af12d0e5a19266a3c71a7c34691e296870eb41d58b42afbb331c6ef847b1bc55f6e31b946d081a16dcbd057d98fca328abebccbd1ae209b46b557d5853635b268fcd1f19be067c6a157d39ad635d418d8d78afa308ec90257cfa95e0eb40c18d9b1b7a09b466357c5845e08cc6cb487590ea212250dca1b0f825f12be6cdab0c963742be5c6350c6e151421557c99b2a18fc6d757c78b562fb2be2cc430c6a5f12541d17d28022a0abe2cc4b0cbe3152aafd55f07452316390872f0c6a18e41ad88c5272d51f6a3e8d6aaf8752a46bc57c18b4a3252bdfc0ff012647d2bded2c106cd5eee17f94110496066c1cb4bf38e5e1c6419c47e597e6169c3f24bf3990a16ac5f953938d3a1a349c957ad8c7218dcbd657b9863e368abdbcb850cba2e32bdac71923a95ece17f83a906455ec63468719030e1e5abd7c18709495eb6a28922c9913170464457ab8e421cbc15b82b306b15ea607f9298af4f08fc1004c6f98de35c2bd2c28f04015e8e6d2863f1c115e8634e868d0c6e5e7e224979d89561032b9fcd811996355406b81372e7d4c0e0069302af37502405991f4af3351541ac57979b3e18fc70154d1820e5342bcac31d063e42da5cacb95170a197c5c6579398a25e4662a978f8cce310ab50c41111691436226850d0aed494e2269252916b48bc45a96a0af1b17142c25193ac1e464a9c0c51527015e2627b84d2a853146ca14564788ce591abc1c6e508ba136ab91c5a72f065c8abc2d22f17595e0e8ff87d325421c0cb30578180ea01c42b752278db6015c028845d244d5dfe03880750aed5de636f875f2c455dde03880750ae55dc6223844d09a15dbe325908ead77014c02b8558a5c74b8cb5d576daa0a28f2bb3c5ad09ee12babb1c5ef20f15d36a79809eae830eec953918122d955ae25c956aaa4b015ca9256d18d4a1a4cb68573188ba125c1f784d4ae5f1784b84c6e52dc30f1c8ad56c1828e) (ReplayFast.packedGroup 6 0x75c07a809301c634049f38d790fe2600a44bc637081a258c6b582310076361421f9231239a225c3ee888508de127cace8d8d087e18d46c485f509e653142b25231809e380a709d59d1b11382e6ba87210e32156c3b687771c15258e4b18d75046e34cc6c2843f0e4218e431b87192b3a36243bb81410eda382c63897e1197a099c206939b01b611bc6c1804f19b9382e34a868d18de1bfc62649639a66361431c863704823274a4c820106323404ace8d890276382ca50803904ce10fc34f868d197a0a3c06d93b12ffa258c6b64e0b8d3a4b746784e098a8613425c7c635171e2e02703c46f0819381635b83ab2461380e9cd8d829be30234699808d017e1a5434e97689997060c0c28cca9bbf04bcb9e43d783620f5c6644d818d2a1a7426a4d55886655ea699c44928d934c6711852d1a75343e1d5879299e318dc2064ccb8d3a1a3431b979c8a53384c66585290a5634ca665ce0f0a6234e2423c14526850d0e029810727a1023667883430c1a33c41a18621011a054634e869509ad02360468d3100a2054468793171aa902366c08e0500a205446878cf1108e38241a185e7008203fc8fa808d0126332cbef80db015a1fb443295011c06373e22397ca9b0333c431083429aab35546ef81971b0133c66ef8d8119e2355492a8dce99e3373c6ef8d81068605446878daf19e2069c3078e0a9b9f381c6ef8d81108e38241a185e702a2343c702843d01be373c6aa8daf02fa33c466597df2a4254b26e7cddf1b0237c40a88d0f0082373a6f8c1591bbe211c0c84ddf83a60d0a6e7cdf1033234c467880532f7d211e0a88d0f030a36040bf8d55068606743038e0a8687054468783432f5e58ec703973f0a9a380c02784332f5605fc0c281891aaa377c6c08ccb027e00dc06b884729721f9c3ee82371b9e52641a394a6af570544687973f01fe050cbd7963b2ffe010470497ad2ff55cfebd7963b2ffe1a7434687191a625cfcbd58e090f2e4974a3984a4afff1c84396805300ae1552b1dd7af0686150c698963b2f5e0d0c2a18d312e7e38240a88d0f0d3a1cb40bb957d8b3e55f2545ca8b150e2a22abec69d0d1a1c64abe57fb80821a348fa811f27264f0492e5383a7063122bfac68d0e321e5abf8cdbf18695ebe0a88d0f2a0a34c4b9f97af245a05dcb1d57af82a2343ca828d312e7e382434e868d0e325ebc6c0957d830655f2bd7c1511a1e54146f88d30ae7f0544b9f8d0eaf57054468780412f5a5cfe0c2963b9be23602abec4ad0f2e49729a5c051269553be37e93daa8d31134a5a5373889a15d26f8c1511a1e065c0cf8d551b5e33c26dfc635192d2f0607f91f4904b04ccbf8836d104a21221a1c3430d1a1c643cb869d0d1a0d0c5e084ad1c121cb42cc925c9783382c1a18e091b7e35542be869d0e5a16640a88d0f0d3e1cbc3468719030636046ef83a30f2e17b45008bc119060ea41c783ab16de37c455483d52f3536fe0a88d0f1b5e33c47058177034e36026d7c051262d367631a86372c750d0e0a88d0f068606146c043439c160d0c0ce8d54908f099c138826f1b3a5f846df434382a205fc6874151868605446e78113046608bc6df97f71b390d0e4238e0502a2373c09c83431a6203dcbd781171b5e03844628dbe9b5f03dc0258e0502a2373c09c80390c6a18dc3f887f70ffa473421684311c0610ac29381248687211c70281511b9e04e401c80532fea0d0c3fb93732afa33c402487d9102e36bc6ce831f29de045c6aa80f5002607c49e8973f19954f4631c8637007e4f426d7c8471c0a4dccbfa81512afa33c4089872f0e320ce40a881132fee36fc0248dcf027200e431c833f040a36bc1339468aafb0d0c3fb805302a2373c09c97ab1b3a010ca688d5501f255f408b57ab86861fdcbd58dbf108e38149b997f500a605446e7813900720c7ca7781171aaa002400994d10fb200fc40b8ccb04da07c2bd5c1511b9e044cbfb8d9d29de3554bd59576a6e7038406f8dbf07c636021a1c8471c0a206c1a180e101aa4dcc6df8cf11b5e5fe611d8963856648121a1c8471c0a5fd40a88dcf027200e439086950d1a1c648e6804f009a01247018daf19e20d0c0448447240a381c3bb82b30eda36fc37f86ed18990d0e01c88471c0a5fd40a88dcf027247340248cf1009e380cbe584cb1c0e382c2f7804d1b5e00240a88dcf02725fe419f8d9d063e0d0c4b181cb03a63602bfcc31927dd5fd6216843d08625fe47034847908e3554bfa8d8124ab06740cc9254afeb0f8c6df88471aaa03e40a88dcf02725ebc08b87f9109605446e7813923595fce04880d901555ebe0a8957d1b9d211e0a88dcf2afa0544089872f0e32211c66597af1b3a0cec6ef8c7704e22982bd7c84702a2044c34f868d0c725fdcbd7828f0409211e42381791b01211e42380d701a2332c678803f00a212fca688e0b034634c2423c1511b9e08dc423957d863a377a423d57d1be2211c41c97f307b20544089872f0e320cec6ce8dbf2fea377c1358a60afeb1a7c346828aafe7054408986392fee36fcbd78205067e099c9468daf05be0a5414d92b719e15ebe0a8811317e5211e0a88dcf108e04e41b343439016211c09c822f063e0d9a0a8c34302a236041ea8df12afb06a40d292559c1612fc6784345811e02aa0a8d2551b7e05441a1834524b21a74396868d0e32))))) (q (q (q (ReplayFast.packedGroup 6 0x46df8cd116860d8c6eb8dd1199611bc0578e1701be18e4044817f1b5a1f6492c80b104ce08046d18271295100065a1808d051a519c05780010bf6380c06e83df1b85380e05780011686023414694672fd6384c6e8813f0c6e380c01c87d924b21fcc206808d051a519c05785fb08de127c66793030159380e05780010bf62d0c046828d28ce5fac7098dd1027e0d8c31b94a1081a48146eb8ccf08de37c6a9b87d88003023431b8e07051a0234a3397eb1686384c00044ed9016072c05740019ba202bc09f8363011a519c022863728da103403a849f2946375c3ec806d24b221942768e0d199e543c6ac80ad2a5a000467a852d29a234d26ebc039007600dc6f88cb69ba31d141a3947a9b7f02341468637294132a607c87de968702341468b4319521c8438c8777015e519c31b840d093e33446678cc50eda17ec2db8c3496871c8434f872f0d1a18d431c8223046a08dc118822b1b7636646d5820304025fdc02a97f9236e05fc5a14ca9811a0a34a338dd71b7e02bc06b803719525fac9cd95231ba1375e6df80af01ae00dc39087190eee32a4046828d0c6e375c7018d17081a4e6c2378e0f27961f9c70552059a2605fc6ac4e038eda30d404686370b6e10326ebcdbf015e029c39087190eee32a4046828d28ce5fac9cd8dd70eda5f6c61a4dd7a40a383a6dfc0af1952023414694672fd636fca488e031bae48149cd8e0ea40b08dc05780d7006e023402793cb0fce00dc3ec87f30c7218dca36840d011211bc0568cdd001a099c08b82012f71380e057808d051a519c6df949101ae00dc65497eb008a17ec6e982371c06384c706804f0fb21fcc34a869d276634d402994d109a9384e9cd808c9c0702bc046828d28ce035ca678e0327363832701c091006e18dc9e587e71c0536fe05780d7006e32a4046828d28ce18dc206939b08de05fca678091015a1f9c6df93cb1c1e17ec7064dbf9b7e08dca654e0b815a54b40488cf71b5e357a6f8ccbf293233126dfc2370462374ca4c8da0982f18d460b8c1528ee306c609865d0f7e3062512c6350cce19845124bc180a62f02699c1cb2ae20b7a146c08d1a660a326d8c0dd01ae330a678c13f026234e23a2c04f009a36c2146c745015e51c46788c3506fa0a32698cd311c2133c667887450f8618d46234cf18e8a33c43e18c3e99e31f0c3e297a8999733c40464745815e51c43a28635199653143e28c44999718d432f87c529911d1631a896a851b0a343a24ca9827e324e09e8dd6970f088c90294a69573037ca4e47458d3a023434a9768851b0a343a2496b9862197c6174745811a33c439787190c7251b4044869d25ba080419d97a10e421ddcafa94af112e1a54346977a851b0234a3680890d3a18dc20692dd199650fc9cb814b8e421cbc31a863904420b041ad40af811a02bc146896b07c24e6c02880e52b3a2e1c0a581831be21a3438c8797008a5eb439086950d3a18d431c8777199608141f181d307b6324ca36844909561bfc3e38ab92fda32a43a296069573074c31a97cf1b7e313455e865d157136fe64c8a871b7d37c6022869d0d3e1a3431b828f052208fcbcf808a99971cbc31c871919960cda649cb8703061a7c346863907c60a3c6498ccb84020224a364c9387c6074c390959d0e321ddc3468b870f2e060c34a872f0c6e0cdc6498449097e10243d596530f8d324e39087190eee2e3e34a868d0dfe225a5c3d59d0e421a5434e872f0d1a18e438c8cf128da022422492dd04020cf41f183e10dfe1ddc4b14b8184664fba4b5c0af011a519cace87210d2a1a3431c8719030a51b404483e307c22fcc37f87770406258ea5788978c6a2e045c797a90cce2e1a146c0af1be2023414688972b3a519c67b8cd90e421a54397868d0e320f8c1f08cef06721bfc6768777063a520244bccf1112e184c9cd9788912f0a3444b8cf119f2336434f868d0c721c641f183e117e633bc3cb8ceb243233b4102831d19ce09ac5378a650b4e299a44bc0450d1a18d431c86370e3248b4a28817119de1e5c02a805719d233cc32583e117e625ac51c428d9a66332a057cdf1011a338c69989631ad608c401d8051008a361421f828d2b3a362444b8d7118de382c07080af1032561469180ff23ea024cbeb83471ada324c18c943e815f03846d78d430fce22140578e131b1902be31b94a1081a32f42378091015d384eace8d890c6e17d470384f2912f0a346c28051008a18e431b889701b632f4049803501fe0f7c462489792c635acbfc8d6d03ae039c146959d1b1236bc6c2843f046200ec02880450c7218dc44b8cbd012600d407f8d23026a4fda44bcd6d009a350c6c2843f1ad608c401d86370122225c3ec92591c07547c2064897ab3a36240a083df1ae90a366c2843f1a02225c65e80db051a380c09c813b1aea5d146c44e0392c635acbfc8d6d03ae0134118803b0c6e1f6492c8e031a86381ca874e03aff235b4073809b27ed0a366c28897197a036c680843f12c635ac118803b00a2011434a869f0d1a31bc37f97d7051a249470194d11a4604bc31b8e0719b9380e4928cbd1a02350ca5b87e71c061f7244bcd01112e380e09d8e12912f014431b8639008a024c01a80f51a0236144b18d6b112e03846b897f91ada075ca60829524aa045c3f888110c66380a92ac3df28ad48c66b597f91ada) (ReplayFast.packedGroup 6 0x1a7c34683d701b2136429894731b3a004c6e08d711a56371429683dd030a341c14780f727d602a454743dd80020fe434e868d095a14ac6e34013918a0f5c06782b700265fe41ee8ce28027231429884d928e6367415b806300ce0194000855907ba36246b697e71b060fa42968419274a21e400994e48ab3231415b83dd1a4514c629883d689b30f5c26c853181b60adc6c280d907c6370a26cc60907ae03640678ceb097614c40a9844d09b21562304c53107ba23122acc7210e5a12fc2ac856e8a630f5c06c80cf056e338c6b884bf09760adcbfc97e71b060144691844d019a00041fc87210e5a18d46c885590a6231b44f8947d24a208fcbfb814f24a513661eb80d9019e036c15b800107f21a74346863509b2184430486231b3a18543058d2319c635c46c18d8d1b225fe4298847f2fce12b45f7460981b60adc30446118c121c8439686230c16338c25d85588c1318946c244d98e421cb426c85d90aa513661eb80d9019e0adc00084d90c121fec3ff86271a46184430e85290a5634ea3ffc0010c6a362467b8dc50c221874bfc85291c464dc423f8bee8ff700041fc869d0d1a186c25646278bce036406782b700c6019c000862719c635c46c197f907d214b4bf388010831182626c83d701b60adc00083f90d2a1a7434684a91b0a34d47068e170a5a1fec30484d08ff7000470d852b88fe2f7226cc5e707ae033c06d8d9d1a6a33d470b84cb0a56387a1ebc3d7199a13643fd85e7056e32f43128cd519721c843968cd10aa614ae2958c168ff70adc65e86110ff51fb6a398d9c89b30adc65e800107f21a7439684d9030a05dcabe8cd289b30f5c66684d919aa1fb46ce87fa8fdb0f5c66684d919aa1fb465c47fb8996333c06a8cb48fdb0adc65e800107f21a7434687190fda32ec0bd84ad19a61e5c8c3925c8fdb06ac2658cb489b30f5c6668cb9056e32f403387210b7e1364aa896b11436172c97c44d9996e03dc390872f0e4e18d438c929f088e334429587ec87af32e41eb8cb701ee1364298800107d2018c033841510be200c09244d987ae32e426c8ccf01c2330c65b80f7056e32f403283dd2fee3314a5793ee89b3335426c84bf19691fb6a3b856289b30f5c65b800107d232e415b8cbd00ce034c66184d90c7e32fc1ee97f689b3000420188610ff64eca1ebc3d7199e038466182b707c632f21ebc2b7197a136465a80d3198605dc1eb8cba89b332e46d78cbb035e1ffa15bc0d701a20adca518cb509b21fb465c47ff897e33523f6c4bf0346335226cc0d7056e1fb4a5180d1196a5fe466084bb199a192c26c805129a21ffa26cc0010c6a010c26c8a228fff0adc06b80d1196a528c65d84bf033a335226cc63f197d101665d819b19910e9642f93e8856f1fb406f80cd074a2ae402880932ff2378c6d9840509b2356415b819b1be5136631c8c711b4200041fc869d0d1a514c689932704ce5cb405e440581be0e9431c87ed18e2368455c97f91b66075c0498065019a4f9c40a43a581a20e9420287ed0c7231c4673803f0d2a1a7426d87ff29fe00fc1d286390fda31c40688ce7080a1ffc0298cf3000218fc03380cd0e5e1c64435886519d208ec1a3808b19da050c26c8cd890cb00041f4863f10ca4fa2435c03f074a18e43f68c7101a2339c20287ff068633cc000863f0d3e1cbc31a84fd09fe21ac1a38ce919de0e8c9f4864b10e62eb440b94db074e560a435c0d1074a33dc00087ed0c7231c4673863f0e421cbc38c877719da5fc426c85f719b2062467c47ff81a233cc000863f0e421cb466d87ff089a13f467b85550a5a072463247ff81a2336c00083e90c7e019c3ff8cf70a5a1054432c8731042100a3ffc0d100021fb403280cd0afa33a49f4864b10f2209c9ce457d80aa4944462440580021fb406883a50c7231c4673863f0e421cb46ce8445096e10142be85530c2a1bf49ec457d81a21fb41d280010c7231c4673863f1b3a111425b840519f65f2c67b85f10c3630ba202ccfb19f2461c202834319be15f4611440599f6068c66d43a589761a343f683a50e3206043cb800100a2514c396869d097e16641a1803f012647d407a97f90c7231c439086350ab21ffc2028cff1a36340c6828d110c7e192c2988c6c8fff34ec0d18e2c880b018c0338001022a1fc43fb887110d61ffc6118c410b5210123ffc00107f25e5c9f497c8874b18e43f68c71012612fc25d87ff019a0674bfc80010e421a5434f872f0c6a35246a38d5727d2075c15b864b10f21eac1d28d51175a209c50d83b90c650ade15b80ca8fff1fb40668d670336032c15b8dfe8fdb03746d897ef01be370c3f681a3097e37223f6cd2b068612fc6a5819d1b911036111823504621032279ccf328d633ea218c43123990a3608c808d8fe65422000c08d2b3a0234146863729420002276c639292a31c4a534001800208c45a18223046a0f7c206c69f0d1a18e4bd28d96815f039c3ff40019686023414694672fd602bc31b80011c2e037c66584ed29421034668817f08de357ca8787ed10ca13cc37683df1b8913b60008e131c1e332c057808d051a519c70b80df1b5a345c01c93cb09d9332e046939b16860d8c6df8dd700023344057808d051a519c70b80df2fd63744665846f28da380c6af81972a1e34e43f387dd1b5a381e1b8943e9c07023414694672fd6)) (q (ReplayFast.packedGroup 6 0x4ab2313c1b303563ec2312cee3035e3a7a305d0310642416a304cfff18ba3e922bec57d0f6227922bec9e513aa1ecc4e786610acf4f1c4e44559925e171c48d45318ed2030c18393a28a5700fc0229766899b0ba4afd405980b2022c2df95f713ca016404584cd0b9626f2266c5bf2bee016404584cd08ce27942e98add136913ce356920c899b016404589b90b7e1744afb89e4898b0eec17f83a92b1d017e06183072cf1017612986c5297901662df95f700b227a202dc05500a61cc4391836080b3015c02885bf2346119c02c85bf00ae014426980530ba2172c50085010ace28245058667140501662e985d113d5002e02680491f7a3adc262805900ba392c02f805b0d7e46ec7dc80611f9209b4492891d001618fc7f884951fd10186073968880b73fb4279805b1fe201347de805f23763ee402e8e4b08f618fc4d1405b809a3ef402f84c500b646ec7dc805d1c963fb422286fb274e3f247f4826d0c7e247202dc0491d6e3fb4266805f00ba392c0268fbd1fda46ec7dc800b145226a431f805b274e3fa202fc05d1c9613147f686c70d82017c222805b1fe2002c4d4405f898a1b1c0248eb71fda4e9c7f484cd098a1b04363805d1c96002c23d89a880bb012475b80592981016e22284431fe211ec7f44059809a3ef40248eb705663f2414a800700be3f6c2988059282a392a02cc52b1f6201347de80491d6e0acc7e48531052a131402c805b00ba01842ac93b7050e060c7dc8f41064219ba2acc04d1f7a087cafb84c5009e1b1c49888b5123d14ae0268fbd00923adc1598fc90a5614c60268fbd04ce09ac8dd8fb88a57012475b804d1f7a0b047f182b31f920a547f6800700b6017402f82df107a203ca0a81cb1c96066c7cc84bb03023fc42fc8ff689e754547f444cd89763fc2262c0491d6e133406380491d6e3fb46a08d3f098a012475b84cd01ce01347de84f301d23fc40408fed0d36078411086ff001625141df83c71316291c21488d50eaa27da279c4cd010201347de8fed0a5607842798651044114ae0248eb71fda350469f84c489e7012475b84cd01ce3f247f180e91fe2038c725804d1f7a34fc34d86a522b61bfc0058945148e0ee4aa2898b23622494a1e826d1f7113360248eb71fda350469f84f3099a027a005c00b0dda3f22279c0491d6e01347de8fed1a8234fc15e84c480171bac0248eb7009a3ef47f68d411a7e039c11d82b305f6002c26291b9009a3ef40248eb701ce0acc69f8d411fda002c327809e80171bac0268fbd00923adc159823b01ce0bec00583df1fa5002e1428e4b00923adc133800700b6017c9d58fed0016350469f82670a56131413d84f28a57099c14184f39fb63ee418d81f081531bb421f92ae80270adc000872d0e5e18e438c80130152348c0c1817919fe044469783dd19b6034c6958c711a4e469c30844d99b8e034c67c40a980260adc00083f90d3a1a3431c80a9030606246c684d918e213cc6c284a501aa11e467183dd02362d141ef97d289e70adc00980a9030613640be8d43270a18e4638800107f2060ca3e872f02fa1a7c1d18d790d1a1c640c487970c6a5fe41ee84bb2fce046c5d68b7d0752329a26cc013015205f415b81830e5e1a7c1d181890d1a1c643cb8d7101a6338c1ee811b1af21a7c34684d9051635ac9338a61153a0ea453a44d98e421cbca4c83d7867e0d72054c013056e018c0338001015205e468080f7022a1fc443883d71ae2034c0708ce31b0a12ec25f8d832a0e36421ebc2b71af23404009800107f21cbc31c871918e214ac6b540a980260adc396872f02220f742ac872d0e5e04440548013007e018c066869d0c721c640c397b10b3e0f5c06a80d30c16188c22684d918e215f48d384f30356358a279c00107f218d49c1925d08de4e4c8fa805729aa015c00080f727d625646f083211b3d13660d58d4a87af1cbc34f83a30e5a1a740c3859f00025ec41ee80630c72336467c8cdf01ee0f5c6388ceb2966188c92e846f27d606bc27943d787ba061c67c8cef2f6200fc39786390c6e1c648d386248153004c01f869d0e5a1a7c39786390c6e1c640548c7109b214c40888609030e5ec48d3859f07460f5c66c8cf919de1896673832112b22cdc5aa8b61006a0eac2d480b3016a2a121ebc72f002602a426c85310c121cb434e81870b3e1c6431c8c71234e5ec400080d50c160f5c68b8da31bce184631f94b08c1706ac6ac43d78c72004c6388001014e51cc6ce83d71a065234a9a43d780020fe41eb8de11b3e5e5ca5843d781ee14b41eb4609856e15669c28d428a6318e4638800107f21c6415b872f02f234046b58d790a570cf4190947d16b1136631c801318e20adc03180650e5a1cbc1ee811102f248c2054c72d0e32004c05382b70e5e1a340548d711b12340406980e101ee338c6c284bb07ba51cc6c1811102d614b40c0879707ad02a6009869d0e5a1cbc0c381792f62167c08883dd0152136467b852d0a55136629380d501a6370c6e28d9d0a5a3702054c06709b214ac06a80d31b8651cc054452b99d633cc3f694b289b31cb400980a700ce1c8420885550152034c66c80f719ee03841eb43dd807e18e431b934a87af018c033800127d630545fc8563183a30442d286b50e721e2c8f99620815337146838dc701ee2fe460e85a71821004e15b80630002) (q (ReplayFast.packedGroup 6 0x24fe38a871b0aa924ee72e909308f6421249bc3a910a11dbe09f813d0edd24ae722847d1fc9248e02b80530a3655ba48dc1a503423ada48bc05500a2014c1e2835707be0b1a48ac5f52129243e27b92a309a652fc9ea434d869a1cca19dc0c30675242e0008cc908f637ca467c3bb0e121c44467879e920f09bcbf9438980360e2247ac0e7256e1174a7947d1809a1f4410748e3806e37c2470c6fb0d91236e31f8b58915f0fa42178402865b0904196942527c5221e01b80cf0f9d21ce1f3840886ff0dfc9c648558eba1dda427c35726b60d6a35bc74d0ea6322a2edc7371851159e39b873f16bd156622694ee8a6f035ca87452b89c622bc2e091f7115223e223bc6b104920b54139438d88ee310c35b826718ae0e344f38a83074e092c17f81ef0e821adc47888ef11d222cc4168841234245e413992152f660c941cb843b046604e465444778f721eecbc9433781860cda03ec1350266445a03dc17b020e211ca17809b073a461c0ba407984be0324052407790aa48fc45188f50b0e19ec3c8405f8d8a0166144828f03ba080a022c01b00a63392021c02d08c65b9ca3084ac8037017c00d403f9da20a7c820401f8d4a12a200ec73f2db9006e23b8059003601dc3d889488037010c00f801b05a6156402c803e8037006c022873b003e0b4c02c8079003a01dc1e195fb0ec2241c095893b22fa1d44477886f0ec60c3c3da835b127e0d8c9a340778086007c16982d52bf6243a020c6ad2d19006e021801f05a6156402c801b007f14ac4a5401b808200fc00e801b0ec60f1c3b096770bb605d41f0818a808701dc2b387b1189a011403c8041008601f43b183c72bfe1d8450c857513ea15747bc90bb0642448203bc5670ab228fc02c8943003e1b94022807700360ed414e80cb076e26243b1915b0f6a553c09196771432248c03d83ad1e29007e1e3801e80f7169c4dc401f8ec214dc37280450ec6456caff85db0f620f841ef801f2bf601e403e857500b2252449f893b120e15741d690e2803f007403c812b008a1cfc2b3884f00b2010401f801f00f60c3c9378361048e082411081950b46048cb6e86d111e220cc15282a30ff706940db8f9e8bb71d8c00e8079025601142b3835b061e1fec4be968d12a114de2ac805900f2007400d807d129614dc1b183c70ec227f409587b114961d8c1ad87b52cee0c3c50f8575141a05d44c7855d02c64d7229bc5590ace28fc02285590036016403b80cb12961b4437297090b7e176c2f085e3143e28344fe85150f62292c39d855d0ea21dbc47088db11b2238c419887d23fe221c3ea92a126fa14dc4d8841108ba135426e86ef0c0619f40cf81a12ab1011602289750f6225c42b388728b5b1d8c1e692568acf1ecc23b45598f5e11de4f28045808a1ee44ea855908ee273a2acc667138514ae16a95fb125511de3dd8045808a277213cc2ff2729011602c893700be16b423b8045007e09e435686cf0a560b54485894f0ab2168cb6e88f110fa1bbc26e93f30ace016403b801b1482578406585bf0ba247ec4ff45ad8a5609e448a92930d9e0b5423b890b129e15642b3807900ee01ec03e85ad2bc2284248ac2790d9e14ac16a84771216253c2ac8567122a25742d695e112c1245613c86cf08ee242c29582d512f2159e356803f008a23fc47d887d0fa61bbcb6e84dd0b4612ba295c27908ee253c485852b11f61f4cb6e85a30ab35b44937452b84f211dc4a785670f3225e448b891b122a5d3c2958558923711dc4a7856712f2245c8f395e1123525e62e88a4092af0ea449a490b8e7a270a2b3c03f0086095ca1a447792a20ef423b827912ae25e448589bd13aa513c47d87d32cc2159c4dc490b92ae09e44d6944f121623ea4bcc73713a9255e23b827912ae267c48588fb25a647b49058755134a265c2e897271335242e8bf87d31215255e938894f12f223ec3e989570e7e5984b4c89b892f309e496991ed24161d544da894f0ba227244dc863525c5253e4a7895180b224da4a7c2790d5a017c4be83b929fa255a49ac3b912a111de23b88fb0fa6264c48e89c288ef0164af0893684f3273c02c893712f2243c4bc894f1352270c13c83ad12ad09e612486d7126a1dec93b920311e222cc13c847722f2255a13cd27711e220b449a82490dae1dec90184550d7209e40f7969912b9253e4bc894f1353016449b890f138638144be498b8e9a1dba4bcc03f0086232a49ac935139d254612696908f3b0eac3ce4935807e0114b2689929217017c02c893512a225948be89792a9e242a4b6c74d2cbd25961dc9222929f030c8ca4945a44224c68f496dc91371a4c254457d8ba25e122b3c041007e074c2d78194899b46848b285cb2e2d017699e88b122f1016602e889b24e201ec03c807700fa01642be895713ba1334487856722f924be0258dde923b1cf4936489b8afa01e403b807b00fa016444d856791d2459491785669137247449786bb13aa1cdc1ce805f113524be266890e923b277402ec05f12ae0174487839d12fa0e9c4e181ef0afa010c1e283bb2161226e8be878d0756253a439c9650cce25b2435c4550b5249d2432c04b254920f690e830f2426087c3b388dc902b1c24910480f8b865b22401c26f214d20062ae87510edd1ffe44d88ae8ff71acc3568a268fdb1ab43c84651a4661a1c9ab464f8d72) (ReplayFast.packedGroup 6 0x1a8426a45638a5a03dc2b150f382a615ba313c1990c4d42f604296d6a1773aec7fc819f1f11429e37497469d93048493d8197033e3b22842d08308fe3962820cedd208a0a6c82945cd8f323fb42e68aa89fdb3fb42e185c715413fb655885c1154d2efe5df85c1178d3f9621e8564990b039c0454c6b8f62179262ccc6318b231ac2e78c849f7b117437084d49ef3014c02a83569cff484c5d64e6da33e4b4a551c24b073117362e68aa296cf2d9c2e185c716c92d9e5b785cd16cd2dee5bd8b770b822db262cc5d118b1200e73f83d187a209ac1388e7487a3200c73642cb8d261a2c16583d105a13c5611b813d244a0dba773c2711d0b18fc54a4e778106022417d4e3984da39f24fac9f51dce09b471c438d96c62a7c1c68bb498c7172c2e485c518c5399601e803b006e3992734d43d040e0bb4164497792d25e1c4bb4e679f32067c7654e61811202142b74e49a26a18fc85e4e45857e12d43534a53877a294a562c3bd158939063aa85d30f3d38d636d94409c3f172c9694e17a162440418f8f6e90a30eec42848ad8776172c0b188ac9c270c2c100446d8466498a235c46b08d9382e21283f69c0b3ddc18f90b89c071ee470187af1885380e3d78c550cce1eec6ffc7af18a114fe29f85569be711542d2978c9973175c65c4df181360b426f0c087261d2cee53283ab167524c64989750946b588c51a4ddf8b8e170c6304b278da61b3c59343f387e6102a082c59f020a047a6ebc0f7298d158609a84330a5a1582239c6af10fa11cc4444dc98e9a170c3cd494f8752253a6e2c5b525ed370e3b0812a9b83544423d93dc82e705c40b94dbf80aa076c6324db18b8619e43cf87a111464c726cec307066d02a611a80a89903053ca894c798302461a3d1c3b9190119e62e189010f3e170c48087a10eaa170c480936d25a6367433c8c4d0f4631146d892130f7231e26d8c67911cd367648088f30b86169c8b346798f821eec2e1890126da19e43d18cb11b621e8436b8d6c8cf3170c480936d11e6169c33c43938e220e4a33cc79f0eaa1e8c3cf87a10e0219e436b878b1b3936c62e1890126c536766588d6d98f6484c59747a38da61e8a6abd2812982594a6aac4552cc216a48ef4d4b86ba0cdc6a3c2392c3d34be04b80bc9a571b948ad4981a2be13524adc77d2e75244e05d95fd25b922c601d8037116239844898981074e256a22fc45f07ed349e01b803d1cee1db47424d1b8ee2040a688c6b11a21120e01b803d090522c601b803b1cce39ac2968e408dcf1acc45886e69a2f0c5c50c4d1381da0bea081c1032ba1120e2718482916322c401d803d0e7a1902688c03700765b6a687c22717830c749f7401b80362f02682c01b2abd33fe00d97ac8a1b006c286446d803611b267dc01b2a4933b600d919282e7006c0b94ceb80365c1a674c01b26a1196e00d865a91af006c46b4ce780365b7a672c01b2c1d336e00d95ba99b3006cb544ccd8036585a665c01b2539331600d96549973006cadf4cb78036558265ac01b2c2932a600d95ce98db006cae9450580361412632c01b2b79142600d850898bb006cad44c5b8036316a60bc01b2b35304600d958097df006cab34b4380364b3a56ec01b28612ae600d94509507006c8b04a4b8036501a523c01b267528fe00d929a9477006c94b4a2780364a62179c01b05e5288e00d9242930f006c4c34a1f8036493a50cc01b241d284600d91f8941b006c8fa4a03803646ba01ac01b0069022e00d808a93ff006c360940691831b5c46049fd88f639224fbc26f235527d6137826b1c6927c6137826b1cd11b9e39e917a8dbf1b9c36f822093cb0a041b8943c93bb006c22692408863013c21849d5809e3552412c2291049273e1d49636880f00ec20349c98b864b1a460c7551181270e2e192e092ff1a8c4bf452b8b4a14aa4dec787245126e639f97b290af1aec687466d8dae215a112c2250cd920fe1d3883e936b04bc9fa49b181f2531a41ec42f2a3101e6234807880c30acc03043cb879620f24d6c2252a5126a63b18a3a934b1474b69499f8bc2591a4cdc3c9247923de1e488f686eb030c1ba499781864c324c9c0c329f5263e06194e29313030ca04433d81860cf219cc0c306711d2606187488017012c0054685876e1a124bfc693257925f61dd933692f3030c8d3483f8e8220fa4bac73f2b31000e09a800281471a740514331807a0cc247bc25311ed10c606f843092e311ec29b494f8fa645fc17f94010cfa0e42085c36106b2042cae244ab80a2015c26984ab0bca119c26a86db13a6253c4b0c65d1389253e02b805109a612ac2f2846709aa1b844e544ab89561e568c389ba8957270425587950b4a26523cac4ab138227a4028805709a616fc4a7879508aa233c4bf494f80aa230c0288057129625844a7920092c3014402b896109aa1a9493749618db61f1a488c1991d69233e0b1923724651e564bd81632cde48dc99a88ce89571e5402b805108ba135437086cb129655fc91389e909a616fc4e984ab11fe48bc3d083bd128112ae4e584ab12720ef405d8939106601bc02b807305f6244416a88a70c9643ca3cac9c1230e1e544aec9bb0b4e27823cac05100ae252c013807508ba1e543cb49518e86253e038805700a601d438a871b2d9d252e345869109a925260d281b71f55250e07b812f27d5)))) (q (q (ReplayFast.packedGroup 6 0x3d2e0d78faa9df71bb477d4d97a8fa5f5c54a4cc380020a246618dbd1dce365a652c6690ce2198c6524e959e663d2c0db8e949f6f08dc91e4e599fce18fc7db46099cb2182294dc02f02e93fc60d38ff0a407480c76e4f7d807200f47be52999476020410352978d264aa293bc1111419222e0be888aa49f06b47fe4efb9df6065c0ce8ff09f231bb482b492f925e3d32760cec1033e3e4274ec1a71d39414e0f18034925f4704829892e92933ac44a48fdca04f037c21f92629df7409c0d18f94886f00f406f84369d6f037477d46098c123adc75c81b71f0d3d369278f4c910f221c77d488b8c16222a938cf89033a3f22932c1970342068c8124d3381ba34ca79bc1371e6d392e3768eb0910f0384725408f811e00dc3ee88870fce0b5405550ef887e43ba876c43b086a43b292bd56d0069495631c8732a4a70cfc8634437886e498a928c26b15293a5e9208e97063a4282927c6ed1e89414e26e86ed20a5490e376904aa48308bc18f8e96a3670c7474b43cf879e0d5a77bc03b0c7e10eca2f48879dee221a497d1b3125e3eaa91ec231215d420e0259082a067015411d808a8c17182c18e831f2065222e4458f4706363d0a918c04924c93c0e78181a11d4d48a6914900d036e3e22914c1b103563f0a844c25b04a60802841c0491d3d4116841908927d241126e0c4371b8104be09c8137025e3e82335c6730cd619946524c8580a23212912c32f0179488e02a808aa1df10ec8774ef78fde4e6272cceb71dee06940d08e9c9c7707f41c08334870f030c1c387769c6f38dc76880cf1ca138ce71d8e331cb143de87b8edc9c67036c06a8e329cb339640678edc9c77035c06f80d11c75414e8298f9f087e24ba901cfab0372425287bc94920f13c060cf81a31e013cde09e81311e6d3d9e02880e301153bee9bb93751df52f1e7b38f650bf23d1255dcbc7157643ea5e3c5fb0bee43da29bcbc70a6e3a4a88aced11f3e06e482c4e3781ae034471b492d8d5a1ac44964ca999520fda79fd7110a213a667a68f3d033e3a6279dc2331d2d345609b8d149d2f04e4960836e9c97034c76e4e2183aa083270cc6c91a5d110e02b8443011537ee0cf8f949beb09bc0584de98a5a2fe26b0c0551ac12af6333865d157937560248eae9b1709b47424d8781a603647194d7b8bc615d26b0cbef006a076c19e4d5b834e067c7a04d37833e392a692c3850f8d345609d812f1f5933f6098813f1e7d2f1e0cf81a51e752dee0cb8fcc96cf18e4397820106751ff640884ee851b04dc14647f9888252ea2a2d51d025514de0d08e96800f496400380aa824b03bc28840e582725ef2056c6bf2e8501ee03d8125015a17cc0728d1502fe06746ad40ad824a01ec90187850f02179c7108d1d01be17ec2fc8e2b1c5e111c0a7817f015a0624a5a8d690b7a15bc66b877508de15146ee8537001604f488a87e6824b01ec90185e7024a1ff471085fb0ff238aa3fec5e70be217cc70c87f9888e1dd495a412580f604946ee85f31ba904960928d6100f6480c71085fb1c5637bc18e87f91a824ebc07a96a48ff337bc18e81371bae06840cf81970ff2380467e8d69109602bc8d68dca824b01ec09b92030a4e2d9c71085fb1c5615146a080f71bde531c3f887fd02492d9e2f885f31c3215140d18d368d1f2d9c5bd407b80f6364c6c385eb1b1e362c90187850f061a8c35086970d1e1e042e585c518c62f1c64a84d70a8a34940dd81af1afe351405781811af60a3c1d58ab09bcb05242ba40e58be617b470e40ad807200dc68e818919ad01ee03d87850f06179c62c807b1bea179c6fd8de901ca38ac23785f51c5e05ec0c281871ad2347466b8de501f2036c04880ad0fce1fd4a6383e11bb937ee6fd87850d421a3c3c0951b1c5d37ee3c286a10d1e1e042de8187095137a60a995129ac31e142f3878318b103963c287810bce49742de8e2f0bde389203dc3db0d421a5c26b80e509a21074394871f2d7637d43958de900f617bc5e38d610aa6054cb4b808a978f1e143c18787178d01ee6f486a10d2e135c6fa87830d1e1e042f3807b07c637ec37f87c69bf70f8c6e587830f0e1f043768bd480f70f84700872b0e3e37bc1c78d6900f60d6a6f4c6a10d2e134420892e50b9638041dd8787175a1cac38f88b507c25df26b0c5451bf601ec6b0838f1bd12f1e2e28bc69beb488c1ed8df4a4473884350869709ae06ec0da8d3700f6356a90ac6a10d2e135a907c7830f0a1792902c68d0d3a12a26c5cd930bde362a901c6970d4213421a6d43f01860d32900c0c306561cca8fdc2812bd1431e11a82370456431a8fcd06904524122855c31d064242aa8fad3bf017947ce9e788aea22b08dcb1546058c0a12646f04859ac360e3c3fc8859075d332e1878ccaa1bf437c37691149fbf41ec78d819f1fbd479e3b285549a2f170c9a98dc8937b0f0496f89bd286e345a77bcf8f1ffe067c75f4eb79d6e06c40cd81ad1d3d3ade3048199032e3aaa1a6c53d0699189e3128627032e067475b46259dee189c3124ef79d723e1c0dc900a9dcb27d477b8e3704e23b928efc4490a2146be076967a87230eac12586bb2c6a0e42467c5c50b4a115446751a7818618d43b39412a32b1cfc8ce51938a2a173c2c1479d84961e728bdc6bb2d3d459e3aa85c70f3d458622493daa26b07740ff51018d2e) (q (ReplayFast.packedGroup 6 0xef456d4ccf97322cdc8ca8bac8cdb19b495d4bd587762f4a596cbd5076e2cb20fac63f03e91f46a538001007a35647068db3199e3684bf4809107d2075c3e84eaf88ba53ccb144ea58d5a485a74ec4bf0c1106ce0d98ed691d723ac3c84e67a4523a926bfd1830b79354e6a98edb1f5206ac8014d539aa63b0c0cf8f929aa706640cb8eae8c4b189c3128e6703463a7266cd6a719b135166a98d931a8a06d46bf4dfd99ca0d6a6c0cb1f20223fe484286ed1e9534f667f925c99fb37f469e4043816a010a085c731021531fe78b8ed48c4f056431348ad8b4e22b263ccc792305027604e8c7e999b36040a84ca7887e329a555c7631555269609b8cfc91c71124a98470f8db61c3a2acc6210ab119a611c866888cb11944d242a38da20a8a337c03b0cdd194606b88e2898b171432840a981c202a21b5c73f098908be117836a996b1e146664765818632d232dc7650cb532de3638cb6982f1a9460b4ebb9fc2408c0d791429d4b3be475281ad1d7535a6ab49385262d354e6b4819d0352354a6b4ce01033635a27dfc3272ad206a40d18fe09bfb06846fe4ef59dea3efa768cbad0cba2f423fdd6730ff63a940d08ed0a70b068c0d38eb4a6ef4ff416a9362864f0c9c84d5375897e347a9b1caf315fa169c578535da09604e47a24feb809e3faa9adc95d13814aa63618f3ea4a7494c95453579fa24d4e0cf8f0aa6a310d4790514781ee4faa887c0bb24b93bfe22e95d509a13a2e6ef8c948cef10fc33b4ab581a2037477f45cd8b9a3fb455a4e87a15e443c88d863f1429326e84d92851429322674391571d2211ec8a54c7f857a46d25ffc3f12a2a468a50aca1518fe322464d4bfb97f62ffa72bd13d0dda43aa49dce5712753a1e8a38e8708f23a2a8a3c47d08fe451a9a5c68b0d260b22842d0590dda425272bce5721094016672963c9ff33fe43769004a1f34d2c06f80dd21f14d2e82c80e12129490e92190629e57037c0688f2aa67704f40988fd0a62f3cc484d819f1fed49e60b885e49c9f09ac1378e4e9eeb50f498b820493033ef44c04f6d847e3f727aecf751eda0c6c7ae51f1826e3db28ccc7730f8d2d365a5865d16994456234953ca22700e493c505380ae4ea42129052a17f03c49dd504da3e21bba7eeca23040d260622e93d5130212ba7bfcfdd1efd30166029199033a068c7cb4c05a0123ebc0d7909a97ff30145ff502f875a3d1a7e4c03108153946728902f20a23b9c8264f0183a6155a55ecabd15293916722809e9c6f3c0488a4d879b0e38da780cf012bae3f22808d0112bcd427e22684ae9f833f048264f61952a197455f4a59975a29a452c94fd157d395e23e84791cad3c46788819f1fad3d567aa8f60a05b2fbc19e501f8002498c21b842f1c191f6e816860b0fb52c362d585a5162d2b9658d8b0d0b522b92292c5950a493f768899241217d3e5697c81949ebf1174abf4f55a13e3d7c18d8f549a3f4e1468f4efbafaa338a6c3c0dd1b0d3ade363828e8d331a2c34c48879d6e221a762c385066d37ee77d8ec5033237ea762cec5032e3ac278ccf191f2a3b140db901e9e333f7478c8eb09fbb06c40d58fdca66f4c9c4d985a5141d4cd62d28aaea64f268451085a9140149ee28a8684a00301d40388574898f131cba64ec1a0023b040cc81971d593b267648ed0a17711342884faba1763eac0cc81971d493eae76881ab1f3d3bee7d58edd03564012764cf9f03563fe2488cefb1d92244493d4f19835a3c628ccd02b2103065c7fb505f8d4a1342754c1a1034a3aa2821c5b323311f6e840806d0fb6217c425836f208641849f4905e9a1f03dc687531d9f5e06dc770531ba09e06b47fc5317806654ba987c46708ba16f2986c0950179007e349801e925f221c497530382fa12ba97cc58f0b794b8e97081892409118e23180a49fd7012c7f552e18d1a1a742524e138d1a1a742564a239c260ce244dc89b073d0d3e1a782d09137288c44d83a09c27384c19a52778e5e1cb493b52cf97de0ce2963c7b10f6a155a84fcf6106420c7484f52c1a2ae068c7f74dd58096375295ec44b07e149c60449270a55f013c0258fa8a55b020c03f8572a4e302142b94efb9d923e5a58fcefb20211b7eadb929c8cd3076c36f46638cd2198c58f5011a4e2068c0cb9010a55308dc11a8231213d3e467c89092a54b3ebc83e81ad20113606a358d809d9f0a6414e8ecea39f04f48e7529b8d1a1a7c14841df947a077c1eb525584fa0a1435351458d1a1a7c1475103a09a1bb483850d98d224c6a79bc68b2d592fee333866117f504be79b812ea1670774102432faa060cbc0ba50a1943213527b0d0a121b20c7c7b050ad9b423b9c6674b49875629a25a3cb4f168e169c5a44aab879a2aaa7b5c2872a553d6e375972b0cce2df27a3cac1075229fa653c43b086a4512305c60b1e863d1c18d8f48959f2b3c7b58f71063e42ca567cf6b063a0c6c7ad44a1aec212846534a6d959e0b5454a866714d92b3e5658667159d416e39f96109ed742b47b5832122053bc6027804d00923bc2818c02b2535403610181df24a935ee2268d7a9f8706840cf8f189bab013c6ea412f825e3ccc0998f469f133e240cd81971f853e2680681a11f11394e82f905b20623b9c729466b8cd632943ee52a183423dea94fd04f20b206ec7cf529d805a57c291ec1a11fed) (ReplayFast.packedGroup 6 0x2476224844507ed08f61e294312865031e063823d107f1afcb2080b908c21e1441f82ef1da920feab286bf094a1c2e9cd897e847b13e406341f987560eb459b40c78f82031c0c8818f03f208f2235c33728161cc4235859e847b044ca8293b7047a14961ea8608869740bc89c85f920f508f63c286db0226149423393b709aa54542cf85230e6254142f585bf22561eec1f2834b076a0cdc08f8ac3047a01fc9d28c7b1a5d149617c93ae8697167c39187312d8d08f69db950522561eec5618911153a314c6fd8ec108f22d3a0fcc0c703221e149d581138db6119c3608986818f1f040638371199e07e42f580c70226165c0b5852502de1e1441f823c861b425c7f9819f1e5908f636d823d018617ac2df912b0dd60f941da8375234e0c1c9a1873306721d2c1a9817d218e0c343cf93f32f8e43548a990971d1a43ec99d804d087e00dc1379478861b23ec3e99485263e247461f423d8df21a9c186845b066d044e2f5816b0a4a1eec3c291a718a6312432f8c40818f07e42f586db0b7e44ac667816b0f764fdc561811307be0f5411e8b35205e031c529423d86c61b6c0ac834b018f1bfca25934b276e031c11e96ec86972b7c3854113999e07e489587bb158617ac36d859702d614942df816f0f0a044c59a856706960bbc1f283b518f624dc91582bf04b6135455c842516b50d2e89587bb0bd616fc1a58567166a2b0c1f283b518f61a9c1328311126e2d6c3b387490e6524de59a919d241a297c35d8a728227333c0fc816b0bd6165c0b78785022620fe17783c507c9044e89587bb158617ac29285bf02b21eec56f8a5b0db6044c1a5cc6d0df20f64a8286a7236a0d5a089d3f70f760f943a4840f0226599c3b3834b0e65044e9448abf250e4a2c49b8113107e4ae432f866c926f23fc45b978725323d64a2b41f9999e05ac49b81f895833a3c8a48ee7218524de27f8503147622c60a691bd0702047a0fccccf03f2140c51d84ff0db6119c0b58785023a287c04586f71dee4e9c0ee8c6515725a04a1a41f983f2119ca1983b5199e05643dd878511622b0477b82bb04b631942df84b72b1a24da560c50309fe119c1da81590f0a4adca2f85bf096e5b1449b48b1a7e65f1c561912e907f2f5c6568b93107e2b020fcd433078a333c2818a3b09fe119c0b7816b0f0a4adc0fc88b128bf56dc63293170b323bdc0f087232a5d22c6a828503256e12dc6ea85bf261a5b1445841f986ea367404581f904ca3bda458d5050f76047c0428c5728660ed43dd8abf14b63bdc89a88b128af310432f8bd717265afc560543186f60de40454ccfa8620bd436086db0dfd2d6e5d683a916b524dea2b8937199d515e2b3945126da48bc5c4545191f61f4c9368b44a86b149496b543182d6119c90f84ff04aa319455c8525096e5c929d2cb3527494d1e56f8a5387762b141d68a52a05f44fc89d85fb20f92b7e1dd8ade98f71aa417e902f16bd0bf639b82fc95bf0ef456f470b94b623f4385886f17a22ef45eb87390eaa4d1a52dc79f26da1d5463d470b91fa23ec437917f14b65094382870b16d64d1c5af4b358b56297c59a83ad14e5297e1d483ab14bd509617f8a5ba2da296c1cc4abf975a2afc5c5938519614e9e1f282bb048919b65e88b230cda2e0a5a5cb4b07522e7a846c3b124e60eca48ad39524b917ae2f589149f5f3ebc846852d212d44ae9d2912aa73b4e749d35409a0fe45042fb9142a80f5db41bb4a6baa0a500a1bbc30706ee29ac3ae96c6a7ef020c043811f14754fd6a828aeb031d4fce60f855d18a91226a828488926b564449a53ef91f64f9e8bf87d307214cee99d807d1f5d4ec6b128336a74f44bc83a85f1226544ae89790750bf644aa48ac915276217c42f99152922b425c84d85ef212517ae2f58914a73b4e9c9ce53dd8a16141c04553ab8de24eaa9d2d3a50bee17e489453d18bee4f3e7ec819f1e254f2e12a8034a763455c2fd9158a2ab0c6c1174855a87e030c42a43d7ac4a1d74b1883d690ab0d0442a4915a2aa245484c521f8f0a487a2f5c5e90bda17ac84851558bee17e48aa53af8df234ba9d5c6f71d1703bc6974ddf9bbe3a2c63e53a78bd217b483953a5a0e617d4838539da0ee17dc8984e8b8b823a2a7c5cee3036e3ec277bc6f11f152d3e5a793851741367e62785ab17cd0cc60008ef70662367a56dc3bb15b50c7e18f826d14bd4e6661485a517d14e5600083f90176384a9c2c5cb07764d46a08918126d9495e61b8ba92b2230e449ac93515e53fee21d93509f171bdc3534b0d81de47d2575d031253a041c92b4ae3961a2b8c2d38aea9d7b3e2c75e819f1ff54a960b18c82a543113437f4f979f2e4a925b9cb910b4e2dca811d0230342067c78e50239fc2069475a4f979f2e06840cb90229f2f3e5c0cd8fe08e1f1c3c9db93169e834a847a053178db6136a73ac0dd01ae39d2739ce7320ae036472e4e7381ba035c73952bb829e598a84fc44b213d2cae21d800092eb0edc4ba427997a62e4413c8b2aa5731cec5b052298b6a33fa90bc1fd011547a62c78922a32b16cc67f516ba4ba34ec6b181971b19404691f9552a007014402b84d29ff3087401a4f93a3d236c2186c30b061a09946744f4b984a0f2c5784ef98e7e2d5a76dc77b0ea64ae49174ed58d7e59aa761d16b115138362ff87d50cf136ce8c087a295b7))) (q (ReplayFast.packedGroup 6 0x16fc25e84b70cc612b46df86a90d86023c1c487c6811f54143e387db03b6078c8738337023e04b43e3876b07ca0ed46ea8d87078a475439a8279106a0e3473292d3164e23fc43e86ef0882208416d89f523a2023c729819f1c8520d66228c5115321d4c91786d311f645fc18681f90a1d0c365c8942517a509e613c830d106a2b0c59a4835a5a624043ea88210c162dfa410ca950cba296213ccc4518a22a643a986d30c16143c13c47db8eba0c441ae4663897a000c27d84f501a2079c23080c70f0a1254353819502d622c40ca950502de2d0c1f282bb0cc619be1e2875d04ca07941ae4663832a54143e3966d0e2a1c741ae460b8c1639c413890a48c1709bc1358e6a81a3000c06380b901a214922cec5f723f241a48d98f528a4b13d417243a59f063fd48a48943229d0b96b6696ab0f8e0e24a0240d18006031c0be80b928ba079c0b7815908c211bc5a187850b7e165425e84b707ee13d46df93bf04b6116c0f0902d0a4a50c409681d502ae048432b83e5076a3bc486380d105ca1dac1d2859d03923d1474b904a8b3b0374069860b1db2236c76643a5a18e3bc47ac87db0bee1104106c7cf23a2204478590cb21ba0a6c10642e59eb24fcc5778b270f4223fc4808833100a32d40e181bf1dda030414d85f71eaa53a486e40d1a18e3d6406883a50ed6198c8768ffb0b3a0a6c1068811106a32941724663a18e3bc47ac87d90f9e20844088ac1041a3964a748f550cde198a560d0cf21a242741f4962e8cdf1dac16a8c450cbe29cc65546638ed62af48d540d18cc603740688efc8cc741540698ede874b431c77883a521da1674776820d102220d433182e4874b4744036910d22220e94864459d8876433a292c0b9011650c412243d18342069475941e782d64864ada80bb04aa11240ca828909f6590c08e92168007031c2338de10006063c0c8859d020a049407784bd097e02240c8818f018e079c05e802b2a0a1494100846a83cf06443c293c31ed6349423540038006031c6f0816b0256119c0f384bf098203a425d8c650b32477c28892b70e621c8c21683d107be0d6a2b1d09903423fd21e8c25b273a378409583e50592076c2b18c7b06a60e141e885cb19c24fcc0d481bb1f590f461e893d31581158e14a939d04ce077c9ac817d0f8e34943b585630cde17c42f48f511f5e4a1481e832116d119be693909721f643047c089a50cdd158e5ad8e790bee3fdc8a885631f0939e681f8f530c22421a5adcf8321fa426486181370cdf0374190866e83cf000c0638de102d604ac0b78b5b22c20f7c6df81e718f62e4c18586e904b60cdc0ed82d083cf00cc233878504aa079c0ed8d9d023e065414286a7097a16643918dfc83cf095423387852b5e047c0ca8281050a079c3538731097a16625adc003018e05ac1f28b5b06e231ea6dfc46718ca2ae42ca92d696b7000c1f280c702d6119c0ef812516b61114632859909b61c8c345957325ce0cfc0854d278b960d9a670cce10be217a483e4ce1a27e17b483d4b5b818e05ac00183e503be517423387850b2a12f425b83f71572095435386c5149f0df43e341df832a4f8c1444003818e077c1e2800286cf5f1c62b435381de4c32001c16b18f637840958467060e0dc46ce833902fa0d4c25f800286a716646df872306b9000e5c98d871b3a0c1c0618319076a05643c285bf0b2a12dc8d387330eba0d4c3e38789218e000c9f9836721ea2bfc5ad8d27149d2d6e6ea8e591dda53a409e83b382663eb21b3cef31f76067c8234003972613741b380890892000a1b3cb9309ba14442078081000708040ea8ce1000600f401b89c70c963a0a001cccf12021f548638dd51b0e000c577820d0c0617f44118811038e4f4440988430f9e0ecc1b390ed04de39e2001cccf120220143ea90c71baa361c7768f0916b6000c0df4b5b8bee04fc5ad4f098c06466c72c4eeda1da0a6c7fd4e599e120a6c86d4ce1999e24043ea88ff106632d43018ef3033e3eea65accb515df2bec2ae8aee996b4f4c4538c45189a4d9ca3a4c7b9bc24fdc08f81250329077e063846703be12fc26080e90b324adc1ea940526b21f1a0efc3c503bd2ad639e873f16b1077e1da80c71bc205ac095846709ba2d0c3c2866d023e077c0ca945d024a0224216844518f63754b62876b06fa1d748ea940507ae04bcb12835d0e6a16647ac83d9237216fc25e86a70d5232b466797c70f163edc47987d50c022ad48e88cb51fa1333e59387a0995b23eca2887d3280249b45cc466d88ce0dc46ce8c5d03f6165425b8ab9123a5c920efcb43018e37840b5812b02b2119c26e811f032a51740928089085a11146ea96c518f61dac3dc837d0eba4754a0281df0e6a16647ac85bf18ae4a2c59392890f3619b448087d5195a18047db8e59196b07246709352995b367c32e8c4898f7119c63d85990f8e1c6c97b4c7b88ce1e142ca84bd123a2ae412a86a70d8a1f1a5c9ce7727b52dfe9e7860296b7431c6c38b270f42281c48087d50bfa11048e68849002a4d5a59ad3d120e52afe5ca8abf166a067c5a7d065063640ea59aceed06363c2255fcfcf06363ed2001c441026a000c8e6906110920052539cbcd189a4d445bf4a5faf5231145d68667157a0e9c5c440c79686031a52dc25d07825522529c45b04ca079419b493785fe5d0236ec6dd1969) (q (ReplayFast.packedGroup 6 0xb7c55e821b172a0e9c5ec82d18cc22eb210dcabd0bd616fc8958ccf11fe24044198805043608241ae8121091206fc0428abb040e0b9210dc8a714be2b6456596b51641023e001808f07b217ac2ca816f018e086c3dc82d105d231b43649505061a33aa168c21b0f72000c04783d9041a44ac5a182d118da5414185c30b28062b0a185d403268d0b460638b430006023c1ec957704361ee42f585970f0a0bc4168830b05e22d0c1ec87b902de1494a8283b08a4b083415d876b032a47ec1b383351efe138c5a88ba315da010460743b18eba213a168d5770bd6165c0b7878505a20c2e37096ef07621352168c20d05761d74427950515be1dac895819523f60cd41688b4d07520ef456a42d189c616ac7bf421b8006023c1ec85eb0b2e16fc5a180c70f8e0c2c1748c6d2a0a14941748c6d2a0a0f642f586630dd2165c10d84cb2e65086e374957f084a2ae412d821b05a119ae10f83568cc70d2c15983568a4b31441ab820900c2087cabf96a118890c2e10685eb0b2a165c0b7816b0f0a55dc15d830b278631b4a8291a7069708345fd82db09c643da185c20d0616541408f90bd03c64bda185c2bb032a31b48fd828504fa1a9c3708bfb0696138c185434b97f60eec2718acf15890aee56d8b2c841b0d2c81785f50bee41e2047c3e5078a14943dc808f2a0a05f41f280030bd616542cb816b22562d0c06387850eba1aa4331811f010e103c1eb82890d920aec335866f04190aee600875d076a58941ae82bb0d4e1b8441046638f0a000c2f5859507ca2d0c292875d0d521ee404785970b7e44ac06386628d53030ca094663aa0a0ed40b7816b023e198c03f86e1256e13542128ab919ca5062292c0c70a4919ae354826f0cd51aa67448e5b0bf23a32337c9f10bf6393a292c525043b1d9c10e96c48a4b521c292466b95764152292cc45189a09e632f8c3c841b2aec72840d1a32e0a249e182552c85023e1f280030bd6165c0b78b43018e1e1404780d114760f1489587b90102288c561807f26863f7436483e5041a1b8435382bb0cdd08363dc83e5076a17ac2df912b0cc6333c8ea87350a4903460478a3d04ce000c2f5808f0f721dac0ca83e5076a165c0ac85bf22562d0c063878501a23dac19f84cf0dc21ba42648ef1110e198c1eb90c70912021c042812d081e080c0ea827906ce329c10689c70cba28c213cd12b0bd616fc1f283b50f72198c6678901100a1ee460083e5110e0cfc77883b50bd616fc89591d507ae431c39a81210912021c096840f04f21bb455d81be84f323ec8bf8cad194e09e2331cd9f18a2311466788fb0fa6313c9768ab5233a2d2a068c3e5078a55cc0ca80b704ce023c3dc83e5000617ac2cb8b43018e4adc26a80d10763109455c82552b7103462f592b70eba221c3b583b50b7e0ec4096815706a21ddc863873501a2198c1b38f911efe1bb455d46638bd616fc66785258a4a138c3768f55169914966008acf195a2d82068c4d52a2a3d642088d9f01a23dfc026843f23a246ac86e43b189aa545420893430eba17ac2df87772c4a1cd41ae820901a224bc6008abb0dda2b3cbdb8ccf116a32b45c540d198a222d4622408f818e1f1c047833527863f740408a3a811f000c06383e51686023c51d807f26860f1451d80830bd6103c94c8195276e0ed42cb85bf0762313429286e1188a0344628452589aa0b7c3b3821d884a4ea410e8ab885bf0b7c62843b1925e2aec172ca6d0dda2b3a16fcc45189a034632f8a73156d023e00180c70f8e06541f283b50bd6165c0ac912b0f0a099c97b96e3016e1c5438e92b7110e023c7b5833f0dc213241ae8489010e0214096840f29ae075406893f318a20b947be914d2986434a068d0c71de2221c3e387890bd616fc66788fb22fe034465282e504f33df403687dd10be20e442d9045211a0ec455d824d05bd03462f585bf199e23ec8bf88ff116e3bc444387c70f122be413c80d1211a09341d840d190ba034441d952700720b9c7b142799de23df48208abb194e51e2068c85b10ba20ec068408f87ca2d0c2f585970f8e5b8c0ca80b7256e221c97b871d0e2a1b141338789076a05642df912b2ae60a2c26a824704aa1044a8a8ab9084a023c2448351025a431c13c8c5105ca0c2e5678b9484f33d6466788ff11f622dc8bf908d10b6217441d80d104f20b962718bfa84f32b3c4bb866a81a33114173978721de1f72047c35d0412023c9f98abe811f17ac2df8ccf116a23ec6228bad22fe49cc7ad8b888007031c001808f2322063c0c88523017203440a6811f070213d404540d1a3221c8c38d918f0eee1f1a047c003018e023c25f80e90a49023e04783df011e000c06881952a0a09e4b5583d90e62551a13cc0d1032a023c0798003018e13d413c82e50616047419b823f01150b9627a8033032a05ac205811f2b6a42f48ed95c084f3023c1ec80c71686000c068816f096e36fc24a827908c212f43c286a7032a541487382e504ca0c36156835685cb0f640ca950505e246e41ab42dba04617dc1e84279832a54141ec87c703cf59b40f1c7152a810346047816b0006031c3c2945d1b7e0344b6696ab280a1f1a068c0bb097a4efc12d81e1217a04ac06841dba2fe2a640fc830c81a30f641ab408f8006031c27a84fb05ca000c27d84f501a206540f3816b02b2118426e8b43018e) (ReplayFast.packedGroup 6 0x3cb2196cd8f065a3872063c05f00060b9406383d9013a318c2ce8f96818f017c0c882e50bd603bc0c783b1012613041c383e5018e032c0a693b704a60b2450184ff149d16762ce86f1a01606b47d8459d833617dc814438785ca017c0c883b100060e1a1ffd0991f62423c843852d07fd0e1e2f584c1012603bc63180cb057e0e1c815908121350e1e2f58387277e49721d8c05f05ca1892196c5fb1c490c3638f872b06b50aee37d82f51d15039679485fb1dc1017e00182bb07620b942f580e5061a318ca828195070602e4a78849d0a0e1f1c1be83e500be38bca798326861b4e74237830d02fa0cb404e8c63247a426a196c489006e17ac1ea83d91ce614941378fed0162456488d87e7046627546b484bb22a10c362f581950172125c18685eb273a13e427a80c70f8e0f7c3b5933b02ae022c111823f1d0e326c1b688450fe60cb42f88f851bae3fda186c5eb032a4e741ec83d509f20c343e340e581ca0654a8280e505ca0ec415d80030b3a318c0ca85eb09f613d406383df09f21f1c252834b0de24e74a1b958927fa09c481f85f721851bc6080975305b51676072819505ca4e741d882bb00061672331d0fd0bee41622cecc630bd613ec1ec834b0cc60f0495b859c8cc70404ba986628d933b8c2fb8f2e8cc70d2c2ced3fd04de38da283d4330a0e50c21c4d0fd04d6430a0f3c66f1cf1039617281e70576000c0be85eb07624ff424e80b9273a13e427a80c70f8e0e243b5805f0dd203946ef85a7075626f45d340e5870e4efc156859d22323e0c86b831d045203921d2cc6305b5079e0be80030706079a1c3ce2b0bee364a1c1c107077e5a3a0f3c2e5076217ac27c87c70ed613d41ea82bb000605f424b93fd093a02e49ce846f02ae022c1c3838303ce198ca5f84bb1c8a19bc6c9438387aa05f42f5849708de1e1c1cd8c63277e0e0c25c826b0cde0e9481f943d0b39198e1ec83d527fa198c9ce4387a31a1c941c3466f8bda17dc1d2466398c65a3c81889891c6e08141358eef1f72067c81f44a5823a022c11f93b0818f13e41f280c70f8d0ec615d82e50bd60d4c0ca8101076212940b6846b01d212d406583c1255626f4a1b87310dee00d448e8510894b0b9415d85eb06a6065408080032ea61292292d0ff21f617c482b44a585ca0aec2f58353076211ac0ca44899d223a342f88e5c88d754146b443b1800649721c1c3d907825a0c71b434b9cbe17dc747430b950e4cd454542bb80060aec185432da22e3e046eb8ff28577000c15d80bb2656065419682e507b2318cabb950505b7027416d8f8a865b02ec0ca81010d8e486c90c90d904b2095425680350bca5d4c1f7957485770aec001925d1bc20cb417287c707be0f64b12940506960e0c0ca8101023e215419b827b050653dc7df438387b20f7cb1292f506964e740be827d050a4634a7b81e7064d0d2e38b871f0eed0cb615d80030bca1f1c1be87c724ba4e746f0830d032a0404b18811e861b1dac0be8c6321fe446c7c2831d1e750aee00182bb061717942f542bb89f20bd4360800305760b949ce83d503be0c2c3c3816904ae50dc674430ba4ba0c2c94e88e283bf065408081de86170bd4375826702fa02dc18581e709fe0e041c1808a861743fc84d915922963e1411a813f01ba110401e82e7235620e400487f502290b9600185e48577553c15d41e79bbe079c34783a9177d0aee00185e50de2497417a86c10dd6099c87a8c63223638bc87f909b22b2452c09e823327ea0374220803d001646aa10ec3b922d9079e5dc8ddf07521a3a0edc44907e1031e27d84f5071102766709408811f1124256405f81e60becb12823b06fd000e02f818f0322023c8c7800307be0f5404e93b7018d04161b8811e818f5414304409d829a4f0c19693c50209000e02f808f231e06440c7800307ca02749db95e9005631c4235943f0c110276b7c92f68007017c0478191031e000c8c794df0e364bdc9db83d929be1c8c398925f2a0a44ac1ae91bb018e027454a826b15763b22063c9111bf617d42fc903a813b18fc760408f818e1f1c02f818f29be119ca02814d1a4a041202fc0030bd62d0c063816f0b2e165404796c107be0f5402f92fb149e59b436187150e3a5904252939b03b633acabf809d06c1076e10682bb29821fec16d86ed21ed017e0638003011e5b04527805f0bd6165cb7187b907aa44ac5a1837b06e20de49e381db189a311455b97a92e560e9c5e6405f87aa0834b608b4305761ee41ea83df0bd6165c1bd837106f2017c0edc16b023e4fdc0ca8f67043a0d2a02fd2f70d8a017c38a871d298202dc1b0808b067e55cc14584d5083e46e2047c1db011e000c2f585971686031c3c281e705ca1b0c47a926885cb076c0638b430006023c1ec820d25f644ac3e394071586550c1dd81f914e90b7e1dd8a8084372f541dd8a7d075a2d020f3c3d9041a4bec89590bd2686079c18587c683b70f941e283e5076a000c04792fb0bd605642df912b1686031c10d87b90eba501c56181db25a623ec8bf830d05be0b9437090e7083e3dd49cd8425252e56e455c42e585ca0e9c768430d83f229844a78a7485cb2e0c32e8b8a85bf29bca128a8083b7076c47d879f0f421d5436b8b0484370f941da92fb0bd6165c0ac85bf22561f1cb94966d0d861c5438e9641094a05f4a60939b1f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145422a858911462404953839d15c90d4e5598aa90b522a22146cf1f1fc6067c83f418daa9e017a04ec05f02d22d0c0058003032a063404e913120ee3ddc2ce828d225a03bc1a98c1306ca5b041c1850702560e741d243659fb631fc29684bb224d0a3609f80df087a0a340e594e71012202c3f9889527663f947ed83652d82441a2ced10f0329063602f8371132d027602f8b43013a000c9fe8c3701a30eb45ab409d832a017c5a1910e80bf002c04e805f2c66316202fc00b00be41dc04e901d031e54140cb8fda80bf02740c7800b01a2002c04e819100be000cb19818f27fa2ea41d58ca32a0a4a9431283bb29820f14812405f813a002c02f818f01a35414602405f80160274b19805e813b063462c809d01a1164e36380bb277a13d427d82f3011607f4b90409d831a002c001929d206202742c980bb0d8e065402181010069164e62c925d22b216741c289890b265a3a2cecc35187230dc38b93811825164e080975308d506360ac8003031a002c00181590b3a164a0c6c59d031902760ac8003013a167661c85d31825164e04e965b18c9002e001800b0a4b1ee461a87bb1866103e3338c2e83cf408c98e964e8017002c5a185e480bf443c0c8400b801616fc2f294df0b26017a089d06b1faa065c80b405f8322000c02f811329be1c6c8ea87c682271b6c61c8c3703ce2ea449a8cc50dba0bbc1e293b72891017ea6f85210a4606440018113016600d4b2d840f00bd12260fd8d9c881f537c38d91d487ff0dc4b5b8d9c874b42f41f243898df20f921c3ca4f07c9002e93c800b0b7e034600180d083bf1254b8940d182b20632005c5e50b2a1e14005819501a204749a1800303be0bd41ec94030f8d077e14481df234e0f5c1a5c96b18690b963aa893685b71d74aa6400b8016179211ecb7916de16a45a3400ba4f205642df80030016063661b8ba915260eac0c640c7847a031c1d68a7a847b2de459e83ab14cd031e55983a71795002e00580c70b2e1e140be800301a208f43708c31147a5ea4617423d9ed6264a068c00324f205642df80d1031b30dc5d4885118710346001818c80bf30e461b8567258630ccac8805f2845031e2cb878524f2000c41f86db01a205f40ac8a3b0102031c1b88a2283cf30dc5d483ab1525031e5d48a930496031a068d5a11ed6495c4c9805e8017002c2f240c7ab222ea461b8b5700be1cfc17f87d6801703bc0be9279012a05642df80030f0a165c2ca84bd096e002ca2e8dbf07ee03448fa81dd018d063693c805e81a312dc2cb8595000616fc93c800b28ba0fdc25e878502fa02540ac8f6b018f40b404ecc37175230e4428805f986e2ea41d48b56801703bc0ac87c109fe13e461c83530cda08f49618ba916ae24dc579400380be0b9400580030322063c2f587bb013a0344b94943f180902760c786c50fba3012001c00b05ca017c001819118c6063c2f587bb018e0f6404e818d01a25ca4a1f859c831b063c3c086c504fa1f74a7b8608818f063c2f587bb28ba4e743dc8663018e0344b94943f031a047c017820503ce09768149099032e3fd20c6c663010a081c0c681e78bee4f4c135903e831b079c1c48a9481a353c40778de1024a4edc05e844509b600a434593c1023d031e0c785eb0f7602ec97b93c31bc2049408f8089088a00bca6b93c52ae65b8ca6084da80170b9402f8003001617ac9ce87bb0f72065408080c70912063412e852501a209bc2e693d322b106362448195020217ac9ce8449081e102c9cd97290066047ca1f9643025a05347f58c631f6e00dc84d9159218a446c06b86fa818f065408085eb273a1eec063825d01a20b6c0c6425d82020f64079834b023e5ca49e193c12aaa4f6c5c9869104b90d2e04392a91bc106361a5939d0f761ee4068866304de2a540c68a9a85b717b42f48fed1cb609bc82a425d888a5d4c8d141e7a29218fc86140c7832a04042f5939d0892103c205972925d600cc08f898f029a590c06385ed0bd22d3c34740c7ae520654a1f81010d861e0406383d911ea0b6a063c34b023e05349ce87b90cc609bc06893d30402430c88c831b14c1002e17285eb00be1eeca2e939d000605f400583df0e560cd40f38c9b1d0e031c2f8868f063643020f3c3df07b217aca2e80ef012a1e040f383d9020e04ac0ba80852aae49bc12e82fa83cf17ac0be83a50976130425a87db08de079c337888b0d1d031e8a58f850c224312005c2e500be000c005838707fe5b0417285eb096a130425d83d5013a017c3dd945d0006031cb9480bb284e326c631923c87ff0f54b608fbe870f05f42f580ef0f020f941c18d69098212d495b8e452dc64e22005c2e50bd6017c001800b0d9212ec26084b52d820f540be85eb0f765174063846f2e5202ec337942707fe0e1c50a868f03de3fb2364c3d52d820e92005c17d0bd61eeca2e80ef012a1e041f2838300164adc25a84c1057e5b8c586400b98c604bc33186c90016034c3fa90991f6241a48438f53046610e4b9e47f58bee067c7fa47dda78250fa3edc0ed24aa4c32395c2811ed91bde09a86f68e2f5c7461446fb86361fe2082c10507c91bde0a08fa08c1704f40988fce8763182c85a8e3921c50e1e7a1903720723e6c68a9146818f03bc3c0930d024a4bdc36280890e2a1c74353865323720d8202fc0c700be54140c740e581ca) (ReplayFast.packedGroup 6 0x18e431b87190b7a2f4c102820324fe45140598e61157249dc2a185a097a75ed43e185bd0d1a1a7c1458bd318f216f45dc91e903152f4ebc08b9117712f360008da51dce334a5dfd2671ad52eee135826f197d2ee631c86370b7a2ae40c54ba3832a1a7c1458b91a76e33325c4cdd30dda36ea5c0c137027a34225bfd4af16ad2b0656097f90e892dbea678197287e2da669a85fb1a712d6e0cd94ce969f35aca3e92671529202e68f85cb097e202a5a6c05300a2347a5a5cee716952af694d8abd00012d2e6d185fb1b412d1e0008cc71b16366a42ec69d0c7218dc2de92f910ba2ae25a0c6390c6e16f45438ab8967b379c2f88dec966b1c84396872f0e3216f42f085a0965b0adc6b880d919792c9e97c81810fb92c1600094b7295a356256fd4d319792b6e6718cf50bf633da56cc639271d2b5615b8d8501c235c2217c42f00012b2e000803d0fb2498c92c8d851a86503c65e4ac59af204fc6f34ab7956e5f141168d98826b33c409a41418282324c6c44ac1809e012467947eb9b5a1faa55fce2d1c3617cc6c64abd9ad635e47738cbc95771a54346971a8283050409f8d74956f5f146dd41359b1204d46914a89809a012c6944a8780ea01bc2884a818aae000a53ed1c31b3a0d5c3b3966494f7192c4f94a73986a30e461b959105f929be2ee950494771a543468a3a826729bc6ba81331a4529be098813d1a5929b63b486a90a92470a527d20f149d299e11b90ed29d11ff63fe88429477150c51d4a5f8f0a46a22aac4cb0aa92966501823b06ad293e90885e4948f3e2498d8f9e94774a846f24a31a02a065c7e74a159d7a285476981ab1f4128560cc81971d4d0d861b0835a94070d5ca1d822093ef44fc3b691088227044c4fb924f1f4527de0d0819b1f1904260a281088def44fc79681b71fe5182e3d483e4885f10bc21c8e0e881300cc20443b38dee182c1d9906493eb18d43c28467191d275617494c0821304ac0178109282d27463b48dfc939b3bec6b849c78dae0a9a4dec237046242a24d2c9a5027a47c24d2d06702723d42466d0b9224a200c74245efa6f617bc46647f5934a1fd24cbc3170221263e2a88057148d1fd668a87f5026a3cca471c04f0092238c7928eeb145a3c824b5c76d2121250e3b69054926f1bb47eb46f7827e1bda2b4c56b0ad2022a49ac9351e9204ec8394935827e04dc7b9492f9ffa17ec80d48f5a1563d5c18d8f6891c7013c0248f048bdf17c42f790708fff51fc62640598d8e01622e0c5c109c61ffa171c9d1139a0b8a466d12d0bf641da45ad19f245d22c63bd86d7049245a244ac74d0e6e251242ec05100ae4c5a36ac62f0daa256a42dc7672d8a4ea42128ff884ef1ac416a824904ed21563178eda89431284657441f8dc2107c87348518e9a1d545dd483f8e9a59a21cac73d17550e4e1c983948c9f1cfc3274361ab9a0d8241cc6d90ece55e4222953a906b0ee46d988cc843b460410e45079c0a441a076c50701da41fa410c1af1ffe06ec7c3480b9ace065c69f47f99ef237f23fac9a51a2a3d3a3eec00107f248123edc24106ad1d1e55a93548df73de41ad8dfd0e62117a0ffc24103fd1bd639797e106790aee15d85ab0de330742ae8c5285770aec5ee46dd976215745d246c9973216ac5d946919a861a2e0d88ce28cdf2d4c2ae8b5e8cdb32cc9994663932e4a7496745e984a6516a2e6c2332829167611989f68b270364119854a813b027483d809d200e06c476f454b84de152c48343a581f20e922b0c1a503624022231c25f08c5141e07686f089f740ac7fb81ad1d7513d68a08ff5035a40a21e8c3d113c1131e268944709a512963ae86a888d70c1c19c43d18b5626520f0c1e1055a09921e0c3d10e8d0e9618e8b80804b008401280bb04ca4efa1c0c381033659221c0d025034a3b2a076c0ed07010e0e1779576870349947cc81a91f1d0d9679b9578868b1a4c34d86fe835f06bc0da8fa4865347ec140802b2b110aee2ae8be8831b1bd415d40ed8336065c7f140d1899e039c37c84c6816303b492a8d2e815f393480d826f201d027604e902103323c6a04ec19b034a3b1a02fcd5b1d35002e15b8daf28a633e41a28cd28007002c0018d0500be1c64346879718b217946f68e2d122a2ea49fe83ab186d017e001800b18b217947168d910bee38a2005ccff0007000c292805f00162d0c62c400b80be481c02f8b430016000c04e91332136456409f818d08de03440be95051d223fdc06b81cb10124964a9680b11e6209bc87f81a1015e450a0c6d159213604fc068817d2a0a3a447fb80d7039620244059259112a15840c69150847b0b6c3e3418daa0a3fdc748909b226611ac0d09143078255dc25d90ff2a2a4b0413794ad229503461ce8195298235a41c18326813b017c5a1809d01a205f408e925d0006002c0c6859327fa4cbca82816d08ba08f425793d52c5908f608e831909ea13ec065808b18fe1f1c1c0876b094a577c6c38e3704de3c5472f418d9686594c92e40d180be02740b48787047a034496f87250e620ca4b1287c681a308f4001800b00be2d0c04e9505031a05b40b4811f27fa01fc85e80cb1c6e31fc9bb80d119410d4e72f8d371c7908f6001800b00be2d0c04e817d2a0a0634b2981592fb208f41a98365075a41dc7ed81a122460f04acf8ae486cb31a45fb8c830eaa)) (q (ReplayFast.packedGroup 6 0x33ba326c001007a0adc931461d9af233bc0d38dec8c331f74005800107f218d4bee80a917f62ff2308c9cd05c71facbf58c6f05c635c21bfd327266e49842d5899c80175ed4005877529990ceebff805700a626dc4e083d11a6103c629489b68017002c1f197b506fe002c19d80f1089a188c346800107f218440c187c11e7d1846bda837f19fe34144b4833b0016188c2ad87b909ba071434f872f0c6a18e419c87c10f6242fc50d9219040a080ca5793830ea6184406385cb2a962dca308c0a916b10dfe00583e312d2002c0c286390e5e0ce40c38c77040a52bc68297b50ab60cec30e85a319862d1c1bf87c10c210dfe3dd85bb217d0cee00583e30676186467f800107f24b84346800b0d3e1cbc31c896907b619343288183051e08048dd837e8ca31c84396872f0e4e1c6419c900d067e0dfa326c7b924ba080a31bc4071bd91866682800b2f6a0f8c0058187030a18642d1855b0d2a1a7c397868d0c720a3c3ba8339040a52bc18f86ff0f72184600581c50c6a031c3d88a1b0b9617fc45588a90fa645949178c4516fa2e2c39e96dc863f1cbc19c8c770fba00041fc8dbd1a16366c66397dd063e37322f6c0010e5e18e4638818312f236943088d18880f000466a8ee71b4d0cee0e9800b86fa533400540a9800218fc6cd400baf6a0df40548001007a0fe434e872f0d1a18e43e1833b029e17b43dc8407066e31c411f97e1095a277413394a519fe064492e8daf1b1a376467c800b1c6604f411b92308bdb5ed419d837d01521cbc0bf8189080e0cdc4c4823f144e039c2b49505118915ae11b822b1b55101e19d943f080d15660008cc71a9e10ec328440781520df446243438002378c66389711a9d0ceebda837d015200041fc84070ab20cec709818f0686231219dc37d01525ed420380f3089a1cbc1ec833b0ad640cc9c6433b81520df4bda87c3080e156424d97f7157a1cbc19d94af0f6216cc07986350c6e5d6c730868f0bca2b046d3823112cd101e1be80a92fee52bc39787c300020fe4390869f0d1a18d431c94a50bda1ee49708cff031e31b40ca89150686099c8db8da5134a36dc00984068bdb00041fc869d0d1a17b4254837d01525fdc3e197b50d2a1a7c3e087b10b6622641228dcf1c121a7473090a71a2517b63dc97b501521f0c5dc8ccd13aa4eda122c0b5030249da099c5b32d1502a639780a910ea25a40998339066e00041fc8639272a4e4c08d820100e62832099c0a910ea18e42f6887500020fe40548e13048a05f491697b525c2188434687b90d3e0a2c10193fd177e25a41228875015200041fc92e11c265ed49c9801b0266004c101817d245a494c31087b9007a18d49c183e50f620ed450d920b11fe10ec45b880b2f0e498a122c875015218e412285eda72a0812122c96924a61dac1228d011aea46cc6bc4245815221d43dc896900020fe4bda92530f62286c1f283b5295e080c97086211c2603bc237876b007a18d431c8637056e2e049c9818f068609141048055006a465407a938324161d4c36988ff087622dc4bb864d239e4fac6844245a4a609145448b570bda25644b3c2b70ed6000401e91950ad217946ed8b2b239d21d605497b50ed6000434f872f0d1a18e44b3844d0c2a126c596828f12d227c418c83392d0e0cdc0a7817f292a08042b780730a4e046c51384bb097e2d046ba8d8306d221d441e4b418e8a2caca4a8001007a473c6a6819d1bb527c6bda869f0d1a02a44b3849b051e185439786390e32081455e8cc3168e27c40bf943f07464bac06387b11016286a4f8c7c10152259c24d89692f6a18e434f868d051e0814a57861509ba168c2ad83e50f620ed450d8b5712e639b45ae49738b96286a4b4c7752f69259e054800107f21cbc4b3896925c60ce24b4c96701521f744b480bb15b125a600083f90e5e4b8c19e496781521f7431c8967017608124b3c37d0e3202a44b494af25d6259a4b4c00107f24b8a4b3c37d24a61a3434a86ff0b461dac1f287b1076a286c4b38b5d00020fe4a528ad5007a31bc8e78b8892cf18d44b98967192225a2101c69f0d1a0a2c00083f91bd6371c6d297a324a10496000803d17a502a605487b92f6a1dd43e1872f04062d044f883370f82113434f868d0c724eec09280812f492d063dc97b50eea1cbc19c87c1089a4eec0928081251a46948c3820724ba2f346f5420381521ee4bda87750f861dac000803d07f21cbc31c8ad5294a080c5a08319066e2e8cb438201292a01cc5ea8cff032249746d78d8d1bb2525c8e74bd5800200f49db8cff292e49745e9cd8d239e37625d1cad504ce45140be922d24ba36346e38dd9291608d4173813d269d2d0610197b501521ee43e189f1a87e57448b18cff020245aa101d7b501521ee43ba87c30e5e18e419c89f1040a080c93f823904ce451400083f90e5e0ce492994a515aa00f40c78cff068649740998a891b8e522c8d549f1af6a1a340548ba28fa3000401e82b717025cd48d58d0681531f0c05487b92f6a1f042de93bb1682460c8d240a98f7202a20a5ccc3168e1bb44f840a9af6a1dd43e1869f0d1a18e45e9817f031216f414780a90402460c73040a98e5e1c6439687210b4251ac19b8cc3287e5744099802901ea347c8c1947b000200f473091a50296032c14a80a90fa12f4e39797b50eea0ce43e187210e5a) (q (ReplayFast.packedGroup 6 0x4c66e84051979113e054814b07ba1cbc19b817f287e4dd21eec14b013202a40058bf32fee1bf44b1401b8d3a1a7c00d40a981320f8c04c872f015201a4bf0814b066e1eec088943f1189044639783370016258a054cd050132024400083f9029602940c4817f25c602a49c897e1023a262417985bd144e002c00083f90bba132c2ab844e815300041fc8091013234140a580a525c605fc0c4800b015235fc2ab40a9a5362af43978337022226f4054411196de031a052c4a117e60f640058181014a5dcc396872f02220f7468f40a5afee52bc00083f90d160294be18df9071e2d6ca3e8b3e8d171cbcbfb833916fd052e1ef8098814b533c6a1409981220264052818902fe06140a584bf144e03fc68f414b8d1a2cb4034800b000200f41fc86950c72529437f86510ab208048dd820504464c8418c811b0282289c0a597c315be0b34265826f0e8a299c6dd45598d1a1a5437f85588ca31a3434a86ff293215666618619085f2eec16640a58132061405242cd80161562052c0990122002c00083f90d2a1a74346817f014a51a42ab94b525c64a842de967d0f8d029604c8189165a1a7c346828f02fe02440058639014a12dc217865102820b34375868b040a046c25f8a268d171a7c346828f000200f41fc8cc3156e2d1c5dd8a952356013cbcb4651812202640c4817f014a12dc2178b2d0d3e1a341478001007a52646e8860b198608d45a38bbb0ca21bac17391ab106e04fc92c8d5f120e3342328c4b71ba210bc0bf81890122002c3e387a90ca211bc2028e070269101666e84048ca305fc0488b34814b002c34a868d0dfe0b3434686950dfe1a7c147800b293205346618619046a2eec3e387a90ca2029409a80ff1b8519460058635124a247c3308928814b5fac5968001007a1f6456592592f862b7cbf28b048037006c25f80a48c171a7c346828b00020fe45a742e387c20f6c1ad409985c61eec048800b01320b8c03486392642080497f85bb27762e44661861917761566a4d8a9485c7026400586950d1a0b8c2ac92a10525156634f868d030e0a3c005872f06860cf41f0896286871cbc31c868f04090b8e04c809100160b8c51d868d0d2a1bfc00083f9068659345dc434383024dd2171c0990122002c16683430016024404c87c7059a05546bd82e309432c9c0c542e381320244171869f0d1a0a2c04c800b01225dcc1228b9086872b648a280b303025dcc93b42e3889a4f6204cc5bf0122002c34f872f0d1a18e46828099030e0a3c17183e106720814198d4af0f76225a171c69f0d1a0a3c0e285a30e5e18d431c83e106720814a578b5719862d1c17184dd0c0222ac45487d322ca0cc43d98a1b245e2eb45a48b8a86631d1c5b042e380162e3a04cc0990f761dd204cc091001600041fc8099059a0b8c0c0964d10b90b8e34686950016024404c82cd0dfe12dc217800107f21cbc19c92530fd618e40c5849b07ca0b8c9db820511c652bc19888db1ad50cc615b8d1f000200f41fc863506a253a450b97cd16f90b8e2df809100160264166818b0d1a1a5437f849b0b7a1ecc2d183e5076a29cc25b842f0dd61cbc19c925304ce478c059833f141a1d1407a84bf2de217743e884a0859b182c3e340998fd6024434a869f0d1a02640c092f9164e0a3c596846f096e12fc56c8dd107aa0b345c3833081331fac048818b07aa0d0c25b849b085e374418f82e315b2327413380b30632513425f9495013235e468087271a850b8e34f868d05164edc9258b870132350c3458d7c81331fac000803d056e1f6417187f31a1a02646a8434386e20244005868d0d2a1bfc3e38d0503160f5434f8c9d051615641228347059253041a145598e4259dc2de44a19b12273457743438ca2031c1718df8863f002c59a87c685c71a440cd81a519bd052e4df8aca8123186c30b81d30b6e5fac2f3800b000218d4171831f02fe052c1ef83431b0a32f455e8d4308f65f840488bfb04ce496a1a1c1412fd6179c39782b70396202430383d924b2204c1a184a12fc20cdca1f8d1f2ff215ac4058aca8943099c63b8b05063232ec664838f075d0d0e6a7819d1bd902a655e800107f25f7456280a9134615620a5c31f1a0a05fc17185b90bce242c0a58cbd1af2350c6378d710b2635d20a5c1410d3e1a341478ad52fd6072c40492590686052cb4390c7159601346608da9120e35220a5c1410d1a1a5437f869f051e2b54bf5800b0c6a18e4a1f820524a621d456584a1112e052c1d4890892171a3434f828f0bce00041fc94991986365c11a86071216264ca1f490b8d1a1a5437f8ad5163e21d6bf5800b026a2b2ca4d8a28863f0b8c2db85af00161cbc18f83df06725fdca5787c5112d0c7e3f597eb0bce000401e83f90d3e1cbc346863915aa0a3c43a8339040a494c30387b5063e52bc6cb9263080e286c2e8895e90eb1a3434a86ff0d3e0a3c56c8abd0c32181c3da83d5080e286c0d485d112162f7a405c00b000201346d58d95145a36d23bac00b0c6a5222171c00b0e5e18e40c482e318e20cf43e2861187be258a171c5b70c0e179c3e282e302a34edc0a842e395aa06243f581812fd6000401e869f0d1a099c059828b289a13b430894c1052a0b8c9318d33009a36a2393c8591af9184656a87eb2fd6000401e8611292e498a347cad9067119466bc8d4f0332) (ReplayFast.packedGroup 6 0x18ac68c87750276004c0278cd308f6386c37e8dc7081a03640488c9913ae311c61f8c2926d61f7c31e875701f61c4a048c3e10009013e0038e231a3204ec00087750872001401e817901d6013c6b1820301f20d0c08a80b30fe651346db97fd09b20f84065979b07b65692036c0d90a9501a6003800107f203c2027c005000e17b46f54005814a006c003800b00020fe4034800525c21134a5a8007000a00041fc939500d24b84226801b001618e49908577040205545b394af015a225a002c0050036001c0058635069601b400985a5015233fc0884005800e363415b80690036002c00083f90c6a155c97f93210a4e0d2c092808b19f611347088e1b157e013c1f497731a7604c404892e1000902460278001000e10ec01e847b107a334c43887cf046e08d411884ed1bb2371c4f28da4800b0004003843b1b1a0adc34a868d0c72024437f81350402001409982671576334ca4c97d10ad6337209ac0010876001c01e83f92f4636942008231257d04ce0038005032904960008007087600f4096814f02aa052468c8dd91a7603dc11b886480d300041fc800700d203c6056877480d3006c0058635069601a403680130b4a02a40788111a5b6308a078c01b00d248a403640a9801648a49cc406d800e34f2034c013015201a400080070036002c31a834b28c6363471185f11c5a12dc70883e9009e04fc15b843b007a0fe431c87750dfa371c11a806d10c2100cbd1820515b20c6464c812481530004003801b001618d41a594631b1a388c2f88e2d096e38441f4804f027e0adc21d803d0eea1bf46e3823500da217c43084030152149c9b5865f083102a600080070036002c31a834b28c6363471185f11c5a12dc70883e90876013c15b813f007a1dd437e8dc7046a01b443084030c7a1bc4a4f924919fe1c5a052c0230042002c28489d90cbe271204cd7ff00ae015402980070c6a36dc7088d3114f50246005863517f62ff4bd48c0280371f143ba4013801618d4a4240078016001c03a80130526001c04887bb0035024600397ff0026002c02b805500e61a7c397868d0c6a18e404c8185030e05ec1d183e3051e080419e8cc3168e2eec063892127a64dc200dc00b0122006a009c00700e201d400580990aee001c0398639002601a41008099015201c403780752ffe16ec2da89c1244a2af40528a870f5a1792052c0012f862d2c56f4013800e0264005807100ea15dc003805300a203c400380990152004c34f872f014a1ea43d991730046008403a8a87295604ca052c099000e02a400587c7014a489c97c40a5969a001a009c68d0d2a001c00986ff07be5332009c007013202a4005805100a61a7c39787c700361ea48b9801307be0294078c17f1a3d004e029813500ae004c02a804700a2000401e949518de407c5b4819f15b502a6005805700a61c8439686352d76400429489fb13de197c4f94099800e015c029800b0e421cb430396bb2eee03c2048ca25293628ba00dc00b0c6a28acbd48a32800f002c390872d0e5e1c64048801b000e02a40c4817f030a168404c80692fc218dc55e811107be51a419b87af287e154c62c411180d218dc3dd80010c32052c2f990ac8133006c39080a90122002c34a8099000e062409b40998dfa0262054c007030a02a403480070036024400585bb031205fc0a094690f7618e40a5811104020224b9c414b80165fc20a0cb2d001600041fc86950d1a18e437f94a50ca2156410082232642524c0a08a131595044600083f91b2e330c2178b3c8153001c0c280a9000e006c048800b0e421cb434f868d0c7205fc147813728d20444a4c82052376046c51384bb0a9e54149cb41118d3e1a34147860b198618dc5a38bbb152a044454941378e5e1c64396801b0e42001c0bf85a101221f742de4111800217c4bf140a98312001e05483e3000d02a6003872f015201a40c3834319860cf45a38bbb07c252bc53040a9800e006c04887210e5a1a7c397868d0e3202a4147834319860cf45a38bbb080e34140bd80c70b420f84a5785c514c902a60c380078016001c05480692fc21bd41ef8330815302a4048801b000e1c8434a818b026e5fdc55e8b81260e2af494d800b00020fe43e3838305de1bf4be88b87294a525c326861d12e6101a054c00702221bf400381110f76024400d80070c7231c40c080a9022204dca57872f0e321cb439085a1067a1a742de8b57048a524c6e7870e826f0f7c00341118c7231c4397833d00161842054c0910e5e1c64396801b0e4206042d080690d3e001c31c8c71113216f204cd3070f8d001e000803d0d3e1a3404c828f165a0d0c3058cc3168e2eec54a843b081a0b3431f86eb197e340c1738137106e001ca3c409980360244390872d0d3e1cbc38c8099068601a40c092190b4216f204cc71901321cbc00d80910e421a54396868d030216840a581108133006c04887210e5a1a7c3978719030216840548099068502a639787190e5a006c39081810b42024434a868d0152052e37f849b0f7616f2054c69f0d1a0a2c00d86950d3a02a4a55849b088a4edc26d40a98d3e1a34145801b0e420244005869507aa1eac3e385bb02a1026603492190b79006e04c83e3013202a425b8b2b15820244005814b07ba51a40c4817f02821bf41ec844f2fc2099c03482e9063e5f4400d846f0ad6)))) (q (q (ReplayFast.packedGroup 6 0x564412482d52b3e229c12286ef16ae0304b138309110a220c40c92592a5a09d40f494db1d8a199c61a4337866630cc61b834b1752481cb4c815902a23082199cc3706962ea419985a3066e5a642de433786962ea423a8af3077a56444e08add1842174417e959686670d2c5d4833313820d2c5d48b43184217443cc867f16ae030c184868b11f647fc19b8be124ba476219bc9c106962ea45a184750f0e355c2f2833708ba13e4b2994c12e311a2e23a8af3077a20fcacb467f93820d2c5d48b431842174461b847515e619fc92e96d52b3e2a4a33fc5d108ea2bcc1de834b175219fc474933d0a17553c549447586960e745d4440fa7861b14a8b434b869630cc3458b572b22142c61c83bb0d1a4b4c47f88fb11661f4c2078a93132630bc0f4862d0cce197461a8c310f724f1c61b8af30e7a4bb43bf86410b4611441fc84752b662f82207c50b18720eec1a58c330d9e001461b87b9081e30d2346c5d30ba21a32285c50b0d162d5c347c783078e0dc44d486350cd35414078450b8ec61a2c5ab83c722b6234c33489928697564c3e095950d162d5cac88c350e6e1d341ba899303d21a3c57983b922f659a454988ff11f60bd40fe88b30fa630bc32092ed0c5a0d2c3bf96670db220e423a92232af2142c5f0468f8d162d5caca80f106e22b3454983bb000a1b4c9e38c308d1b304c2768c208d171a2c2928c368d175644a0088e922ca1a3461c83bb0d151a36ac8968d15e6596417f83192b2230840b18525186e3be41d4968d0fae2274579824b18721ec454987b3186a4fe464b468ba41630c45228e411825195e3dc86570f762f9a32bcbe90ca3199c5f1464dad8a015c42d463d8b960eec1d484cd129e23a447d9176898b169c262463986e22b34078461d91461f54448946f264a17fa28fcdf70f52389a279c37114f9125635d878c817313dc34985b72be6503405c870a891709649e5403f9d9e00fa1a7c61d069d10a624a848b063d0cc63df8617035d044639e8c3c81db1c741ac409181da044404842d18d820cc2149c15925e108c650c8539006907e60fc8a75075229820d7c7b50b7216bc0d78c2b035e16bc6138231035e186c30385af0f86168c2ed96dd11d2459491d829309e60eec5e18bb708520b42149c5a30bb65b74474916524760e74937920704c2098c0b4803509e60ef45808769052628fcae544f3adba23a48b2923b289e13cc62f8429191508c60d785af185906be2dc85b70b4606bc118851f17662fac1dd85d12cde058c22a870925e1161605980c92229147e31c87c30ba201a48f78baf189a0eec9b64231835e16dc2dc85a304622fac22a85d1189e1f0c62996c911f647fc1998584846306bc2db87c30b4608c45f38be90ba22252118c5d100d247bc1ce8a4115f106be2dc8c57035e181c2d785b70f8608c2214c6e125ca506c21486570a3e2862118c23117da2ed46288c5502c635542899365183e1984a0d8c4a835f16e462b861b0c0e16dc3e181af1816303493783bf240e088c13082630cc205a401a8425180d06be11885a318a20e74937920715fe091c0ac955b035d18e65f38b9902c6054231bc73d187d00060008a5e8c6b0004536462b8002293a058c0010161009600080248c3b0004a8540d18002034230cc0012401129600084a483bf00040ef418d80020632308c00124a9182e0008ef68be7000490f45ed80021aa22e0c00115d516860008eae8ad700045864559800254322a9c0011c89153e00090428a9700047b54547800238621a6c0010699151600085448a63000469741038002040a294c0011a35123e000848e8a130004b77434180020d02276c0010a611366000956a89430004676447b80024e8a227c00119d110e6000955c885f0004915441980025682206c0012ac9025e0008096880f0004a79440580024ed2201c00129ed0f76000942c874700049fd438180024f5a1a1c001100d0cf600093be813f000404f433b8002472a19bc0010a8d0cc600091b0863f0004353430b80021cca166c24d24e50ade35d88b0854f1dbc93142938d6e597c5898b150cc22c42122c2d5054d08c639b8c5484470c3c8b991e520bd080e38096dc836306ec7d04141828206c2100c001258a54320dac4672c1506ce0d28fca836331f42e78c94835f115435687792dba355499188f0833b174403441518ba23a920a5cd612b5d017e02f95da82831744b7b413b8276578c0d381a31d6504ee9829098826f4f1c5d64135846a4ac2099c427182102460768091104249947c741259e823d4a088c1a91041042e0858111036a06a40de8eb88223042c1c0900b03623b8a085c10b022206cc7ff4111833a069c75f410b870241fa078c37108d503ae7bc89d0815316942e040a58bce0c2a04cc73119b102460ce81ae80db1c8c08540698b5247bc910870108aa1c24b388580809f42cc734401b9ef24012009cae315c9002e3929052800f05e444540058d761e72000c00b002601d4038801b0aee001c34687190f2e004c04c80070036001400083f906764d6c70981792459004e00397f50eea004c0038cff003600041fc80ad24b9004e00d80130eea00140a9800b0d2a1a342bb83e32541004e0348007000a004c0bb81831ac61dd437583e3000e334c6f58dc7081a01b2009c01b001618d40038cff069600047118439007a) (ReplayFast.packedGroup 6 0x940e9802300420144029805b02ea183c312405b804a015402991e10e621c8c02d83d506b901ce01280470a02274a038c9e100af1ef401240278152174405485d30b7e00940e9805700a2014c4f585af1ad21ef42094025804a011c01387c1150d009e02384f9004a12ac4e5896113a5009602b80a9008e13741848745004a01bc3aa85c71376276428a802702ba4d6a037c057136d009e76185fc804b015c4db80a90eaa01c42df805706121d1402384dd004a009c1e88a870bfa13ac45486d722ca1e7c1da82b71271009e0548799004a011c27c87c6804b011c03884bd0f0a01bc01380750f7616d4288840b0d86597479f8917004901c602b83090e8a01c402393730152014402985cb02763fd479783db036e450202bc07100ae014c03a80730aa20a4c3a38293048a08f4510805700a601cc2a8855b0152011c26e8a0f0b860cbc2558a3926b622d2197c29300ae014c039977f0aa10a4e19b8046848b011c19b805700a601cc2a8807100ea1d1c149824501510a4e3c4805700a601cc2a8855b0152011c26e806f00aa014403a85cb0526144422e920909b6468c365832f0ea64d6c275432f8152172c02384dd188a28144a085a7077a39b2149c0a90b961e2402b805300e615442ad804709ba0154904922706fe17f48c480a9008e13749178a052e46269a039c07307b6129211ec04700de01d42eb40738bb201cc11e895125d508f62ec832f00e60a4c01096af004605d4054879900a608f2197c04709f201ce2ec804709662a1c1498021004617740ba87870f760dfc97c807100de0144029807300ea0cbc3054293808e0cdc02880530c121cb42df8527008e177425984bd0c261e24149876b0d164d6c488849309363b041ec83d5107a3eac50a818b10f208cc8b1884b06320da2149c78900a2014c30483b501521e6402387c709f20a4c1bf874d0e6e0bf48b8867b0d761ae44d0899d121a48cc168897a8c27177430980a90f3201c402b805300ea15dc49f868b244e4bac3e3468b808e01440298a870f761a2a309c7b913c1175e4a887bb25d6144219bc6210c1e0cda275d19f0f3512ae370805700aa4d12209c5a3008e13dc4f084130f2a26da054c9e900ae008c010805100a602a43da87b30e1e267c3d481750c1212961f08f78882716a44ca40a98ec60f34054430184921b52149ca0b135e47bc917879f0e9628d20b0d4db274226b2054c30f24f9011e0b080472006015c028805306020a4c20984a50f521e9c3d88c350956282c2f184d513f611744d784e30152071423144ab80ae01444cf44a593d2011c0b0878905261f1c8018301082616fc25284ab25a629041dd8917126512ae27585a3095513ae47d87d325da2712252c05305b511461d48b5e882731343d8805700a244045248a1d0956048c4c688ad0c7a28244b7858b09490c060b0804720060a4c3c4876b0f8e1e9c39b85bf00ae01442f085e309aa11741bf83012dba23cc3ea84131342280492689ec88275de42098661134d104e271866111f227ca180c9ab141249344fc42b780aa0144b59429382c2011c3d9878900ae0144255930f2e310586023900302c2057418082b7082629443a683bf00a2296c52885bf0956168c4a683bd00de015c028971912fe114423383a10526283a209c7b306031dac52187c72ef2198451c42b793221ecc51085bf00ae0144528872f122e28e44a6922f11f647fc8bf82b709561634b8c42b7941e2574472415d8f7605744e9416193c21ee44ec4047808e05843de87c5148505863e180470eae05763308774808f1dd43e180470cc22762023d0030eea1de42df922f008e16fc2eb85d913f227ac91391ef1331011e80187750ef21b4c023886b0bae1f145044047a006175c023845100ae0144b8c89d2808f400c3ba87790f8616fc91788fb23fe23f43a9877b0c5e184c2f3805700a20adc4d589af2e321cdc352899d120a011c02880530a2a50ac0ac872d02c2058c0ae8dfb082613ac442897b0e9e1f34180933f12a50ade02b8051244e4e1c7af8927056e251a3bcc7b513d11dd64e5805700aa19623abc7bd14991d1e49185768e8b27642ae89b68e6748242f2472f80ae0154b74472d80ae01440298d528b33119c2cc817b2e1d1c9e0c896eb03291c867d381a703463ab238cc0ef01791c5ea08956316bd1c4e0618bef06151c3e028805720065e0c543470b8b8a5c0a37ac5c3114223fc40a85808d53421c791819f1fd111b60d78628869b0d541a69504827b04f406e846c88c743dc7e189488193032405a8462886710cc5fc46a7a3e6045234fc31d27c2375a34ec14f2a0a03fca1f91c50a7a17b22f4c2891e6e17a234ac0cb006a0a547104691984616a4620468fa98212d420c93b68d1b035c0678ee28547092416a82a287371ae455a8792865f24440f3839b065d1a2e2de925d122119fe2e7927a8a4b198432e8bce8a17142c59d83ad075229e2285cbc5155e0e9c5ba4475889a4eb2139c6bb092a20bc139434b8186332c937433780a64a3a199c3c3238e1a6c347915a86130d2c5d4830902da05a41228c39066e30cc3d88332866f0914ac94333986a2704330885b18610c261a58ba9048a4c2461c42458a4a0d2c5d4850b066630cc23a8af3077a1b5c4e0834b17520cdc2d18b43184217443d088ff10fa20cc4168c3700d2)) (q (ReplayFast.packedGroup 6 0x17b2171d2f302d6461c2e3941d05c5022e1c886c50f72313417984131b8a16d4b3f87af175e1c6c5ae8c5107760bfc3a685cb0f3e23ec8bf96b9048e09342178af880af27d437084672d8a095402b842501150e461c8954f175d0e461c885bb056e233c6ff43918f7231342e286c527822d743d78c510e9a553c5d78163119e0bfc15b974126562be2199c0e90aa50ade15b8bed078e0adc5f68af7056e2fb417e865717d60ccc18487b117d21cdc1e48b9907860e4433096dd17ca23bc9ef85e12592223c69082f28793195c5f582b717da149c17e86ad07922b84b46866316890cce15b833287930fe41e48bdc87f30adcb8f8bec87930adc5f687af056e2fb43d88be917d61cdc17e83c90f6a0c241fc86612dba2f94477875f111e4b24b3b8d210d150fe62d1924724b90ee61b888d306ae1da4a8242b7856e152c5f442b78f722fac29187c306120e445cc82b70c7a2d1215bc7b917d6148c3e1838513120e445cc925d0612168c17e86ad07722b8436785cb077600143d08a8511fe0ba415b88b317c608f439e83f90e6214842ca8ec503f6161401a43f985fa56ac2cf81e903f6022c320865d07f2382c5f245238f861ee45f5852317ca1d4c34c873d17c51a661848beb2eea0bf2328c3bb0009148e18487b917d60ee457082fd17c61cf4498921317b90ee65f182fd0cae2fac35683b9168a255c5cc92930d310ee6291854b17d21d6432b8beb052a030c1c287770f8608045cc83b917c60dd432884ed0d87107c2b7465186120bcc92e8f932e95152e32882fc8a470bf45f2865d17c50cce3da8bec85fb2f9c3e08be929062f9c19986c30f662fb45a2852315c20bf45f145238f762fac31e83cb17310bf63d98bed0f822fa45a287bb0b960ef436b85e70e9a2fac1b586b305fa2e641c8c5a302764972199cbe706661eec5f54333948a2f743d98bed0ba61f045f486d50f0a1d4436c91a706e20ccc291852117320eec3cf88fb22fe1f4c1c88a8513260bd424596a3056e152a36acbdd05e61f045f487370f662fb4a1086c38f8a0c2234cd54f15091a5627682f28cf759bc38883bb26610bce3138c2d0f620bcc6158627185a1ecc613867b078e095c5d38c290d2a2a441d587612e3a155c3459121076e2bc234ac2f31856189c61687b3184e19ec34a462785e6095c5d3867b0c4d176e3de830885e71eec61387b905e513ce3e2860684af095c61187b918524ba43dd8257aa9e30ac1ce8af11522095c613849516aa4a4c6114495873a0806061878724de481c1df834b06ea098410084f284af30ac54882571852176c3c38495075a2d540619207077e0d2c1ba820107fd125624a88e922ca0e7457887b312da30b212bc7c11856309c3e18699184e095c6154333877e0d2c1b880f12a0a50ea12bc257066630b2331c6691351095e3c4825715224cbc57882d504921b4418486ad0f32198c1de88ff106621f44e388a72e2a1bbc05f820917be137422e86c3184a19844618c288d871b8439984d68d331e245aa87b1185a198c47d87d322fa2a4434ac7892a9e2e9c3138c2d0f620bca345c661278e309233dc7c50f86309c179cc290cce308a12bd2fd185a30ac61186b30e7a095c33188ff11f622cc3e992ed0b46497405d82f3113223b434c46638612189c2e58a41174e48bc7a5462798560c2433186271845198e61583090c7a2d541d58a910cc623fc47d88b30fa630ac1b889932cb626240f48c230e7a1acc97686410b4649741fc80bb00a256c2331c3ab1522172c309922f15e24fe46124627899a30ea30fce7520b2036472f461b8d361a4c074809e8a8b05242a246138dae5942305c3a71069181e303861b0c3e185c23645f785a65c52010c0210e2511b6010846c8be3008434a434b80420d2a245c021091508c60108230835f00840d7433180420cc22ebc0212141171e0108a808ad300842b445c18042198a2a8c0212db1000e01080028a2300849ee450d804250c2282c0210b81026601080988a030084ae344eb8042226a0b9c02102e512ce0108cb8895700844ee44a5804227fa250c0210a19113e01084a088270084673440b8042113a1e8c02111ad0dfe0108ce4866f008466d432f8042332a179c021196d0ade01087648527008428242458042319211ec02118b905760108c16827700845a140a980422b72045c021157101d60108a8280e700845254071804228fa037c02105e5015e010898680ab008450f405380422862028c021142100d60108034808f008404540278bee17d476e4025804a45042fd913c804b17c4988402383463b5a010c047004a015c038802300421404521402180e2008401281d301520154028805300de0adc1638609131a0ba40ac83bb124e22ec91f8903004d01be1e28020804f02a40378755004e1e7a038c02100a2015402384dd0152009c037875500e61ab402d82d300e101ce054806f0eaa009c02384dd00ea016c169807280eb008402b86af125a4cac4d94073804201540288071878a0b1a02dc6cf2099008e1ce80218152009c012804709ee01c4010802300d22652011c023004201c4012804709ee140403780a9128e26ac1de85a91181008e01281d3008e0144029860f0c4d008603880730d5a011c26e80a90d9e009c0378755244223fc43e86ef004a0084b72893d05aa553c48c4021808e) (q (ReplayFast.packedGroup 6 0x19e4451867a835f18540d74481aa0a4d0c0c5446187762eaa22cc1ab2f15027e36d809e88af14841fb443f81ee2f02199c0bb06651086351861a88270a24466440f81b21672202c7730a510ff67ca818a87f718ac312439b85de0e6a1f6c41304ad0f2ea1b839d14050e6e2108d4686671b1c028808f25b90cc61dd83bd15ad0c961dd8bb0864723d470b40ed8e2a03b2171c0bb0512244c9bc844900dd0b462608332854310140ba4261aa0a0e44a1f424f84fa0a142014205a4b222e2101c2f30b5231220f5c44d0c4643ca077c497089203bcac541dfa9be31aa0ecc2b32aed059e230878525f656d424581de82cb1d9c189830a827323c447f8203244102ae3c3840d04c6098403884f90d7e4e6c211854d23fa593401a81890302265a02ec17b240d00662bc820500ba2ed45b1838d003202ac9958afe81570ea417f83b717b64e1c61c405d96c6553c00c857904ae315c54f805d18a2197462583cb25262bfa02eca9f0af2095c62b83ad03de1e1c3a08ed5081a0b4c1238272803300645da805d015604e43e08c50827300645da8b63056e1ad43a0865d189604e447491f70af2095c62b9185259904e62bc825718ae16a43c540ab98aa199c32f8c5118961b6416895a705ea0cfcabc84b12dd100ee22b84590f9100665f6801911d22d8c17182a08033006431f8b6303d618ec01d805d04ce47dc5f6845513ce04e415085a907520b8c327923511e205940b38517015504e64f38b6300ba00645f691a10c7e07ac31d803b05fe099c3a0862d0efa076409c87e30a2e14642bf857b0542115417f83a905c60e5c4788251015721fc3e68481090e1f9c06d80aa8273279c22a91f70af21c2410285a905c6161c478816502ce21fc2408487087e036c09c94b683b3279c5b1805d00322fb422a91f70c7e07ac31d803b05fe099c3a0862d0efa15e428a82050fc616a4171852f0b0e23c41f6816502ce21fc3e68481090e1f9c06d94b682731f9c43187cd07da192420d401997da0e6c8fb81d9049e0944343867d16c60bfc3a089e713c60a842d483a905c623c447788b310821904192832307f604e400c80fd01f2161a00cc01927990a862bc820483b32d8c2bc82b703b223a419841d983b20adc35a845513c6279c28c851716c60bfc3a0862d0efa15e48d088bd040a16a41d489cf0f260e5c4778167108226e41928237027204543f888110f921f8432382a1042507665b182ff0e8218b43be839b03b21f8a1cdcb630af223a45f68331840a0b8e2d483a9073507665f6874b0c5a1df42bc84550d6a22f432281d9040b16c462b41d98d6a1df43168455117a1b2c5b191f705fe1d042d483a90736161c37388f111de05940b388b310821904192832313ce312c1fd8139022a19543f8820903b21f2209ec237222501761c68b630af22fb4701805d081e16f454f81ef18ae0eb485b820527e20564171864e80bb2a7c7018b6318ae0eb45b181ef17da074c2f385a90dce01744f383fd027a0cc462a86670f8a314209ed0b720ea476ca1390e5027a44122dcc5cf26bd16c612b80730719009e0138f270bf23b7a151c35704eb4b141ac42578f7a01cc3dc8e030b620c2415186ab0c5a095c367877b04ea0adc20784e308aa1bd4444887f10fa1214b8a82690cce2a6a13ace030f72558c975871d25be199c18486ab0d9e1dec54d8b5f15f607bcaf0824905aa23fcb0988b3105a21f422b845922f209d46e086ee8547095c2d887bd1c061ee418486cf00e616e415b92eb0e2a1c7461f92df1b922bd447f8073152a380c3dc8c3f077a479415194c48b731ee470183090d9e103c22a86f510fa30fc54a97151a2e0b540ac921d15e916c62ed8e0304ae01cc3dc85b1056e1eec6268a990e9a0e7435e84550b86239c57c879b116223ec38691ff2de916c670182570b86179c03987b90f5e558c97587bb0e2a30f46268a9916ba07bc32f8c450dc2291499c855726d2179486145858e761ce45ac43a184c605b41d04523ad7a0eec808440f8b4a0c22147c375008d087610e8612811716c404591870f7216c4b36918f0b8e1c5438e83e1108e0d6a045c7b90b62461c1ed85c680e7148cab1865701161ebc147808b0d9e1dec35786c50a464f0403981890aa616e42d1967f0f020bcc184845509c649d437a887d0dde0b4c207802d048e584c1fc8c148aa70954af2407381e2148a016c02d005202cc039454b84b211a418f4523aa9e015a217cf5b16bd0b8e2e28308851f1ee4bc840578f5e015c3dc8c552f1e022a145d5f90321015e3dc80571762015c5af828b0f7a0bcc04583090b860bfc1dd81631c3e48dc47d96ff22fe0adc994932b15f50a2e2da8dc50e861c7438d87150f321ef417186c50116015c2da8dc50e361d0c3de85db187e195c5d885cb09c61aac5af86cf0f320bfc1dd87a111fe23ec32e887d22fe1bbc169842f08ce167c0ac9273048e0a2c147833f02f2171c57d95c3188d10be8b696012e09015e04586c50ed610bc2da8057290d10be2178667011510be179808b0d9e176c6e482f3175623ec8bf808b0ed62d64a4382ff27f25c02045c08b0bb50fe60388390879308e43ed42cf859e0a2411c8356869316fc62c8769131d0a468dc8d4705210ce618380c32a0a15641a48338878717942a6971881171eec045437386e607f46ce43918ed2) (ReplayFast.packedGroup 6 0x33424b844902c20a14ac54161802a112424b80db1dc6034c82c80671b26058425c908f2ede21cc20b416187e202c205ac0db1dc6034c37e9058812f036c77180d320b20bbc37480b5012e0a5406d8ee301a6416400a8161088a112484381d7050253c426d416181b63b8c06990591b26005405a8097052a03340b0908703ae08fc8448047067a0e0419481af05025bca0ebd03f053607d20b0c0db002a125c5ff40b581b6005405a9087092e11245ff40b581b63b8c06990590486025c14a8065019a02d4107882310521fcc42f93e9211e11142a880451ea64ecc7d840b581b63b8c0699059002a07540eb8c71207d025ebb784b92ede12c4222829501b63b8c0699059041200540668d930c2208b4015825f012e02d41ee8381035e0b2c1178161047e5624b79804682c340fc14d8160845f5ea43db8546845b036c77180d320b25dbc25880151b26184414a95330ad6421c12d8c71207e089631f816107be0a6a06dc0db09765dba06dc01501b653020c6c03d2705036e0c684c1002a024c6c980db20b20abc2b58267050240fc14d822481b70a540c684c1002a024c0328d9301b615ac1338403050e40fc14d81d7277207c206dc295031a41a4031806504a6036c27790991022210c8d6836d06320a6c3b58207010a11d20c6cd93019a00540c69059098208241178497067a5304129822d04824222116d087207e08b431f82dd152908be6c980cd002a06342608093041202f4117825307aa0b22117d4c1002906360498243031a084c12795e88427127424680bb080e0bea0c6c4f90319036e3b687fd06d9005630f8e5f01b6425400a85e700c6019c03283df0c6241a43b6836d109a21a42b24211a56e064200ac2c304220054030c03d0f8d00561088e5f0d1a036c84a80150586018430f96051b2612d4260850904260f7c83b903f20d2502c18d842e84270f6498942118ed6005430f8e5f0d1a036c84a80612092099c0318d9320ee084481f827b0506100a108c1d707be455483440619cbe1a3406d9095058612ec30f80cd007a08443e3876b00c10846159823b25925372030c61f1cbe1a3415980150476036c84a84bb04ce018c6c983df20d241dc25a84c10a12439c81f82210636075411740159cbe1a3400a80db096a425200ace5f01b64254346861f019a084c16284f905f642f473b80610976090c11f9049211e41a481f976f03ae018c0338065042220a4408885f1086106c1b680150a4e1dac2ba9098858b084c72f80db212a187c5c982c38c3e397c06d86fd2129084e72f80db212a1a3430f8d93052a0acc15c82af080e4124109803d11c1084e72f80db212a364c21490871cbe1a3406d90950976423cbb7806527d221e44138212857b024c16182bd0ad50afe04982c5057e15aa14dd03f20d20c6c83b426985d243e212bc40d276d08b682481d701a63b8c169861f21f208b4843826904ae0a54a60426985a6187c87c849700ce20a442f94652a2a0f9c847976f082d095e31984bb211d08b6824822d04ae0194ac18817106e0b82116c63f0876412411682d305363b8c12b9583103e205c43d86752ede12ec41b90f904ae08b4173425784d641da06acf2b212a0354771424787be43e2053c53d0721022e3e2846c80af05ec36f403d87da1eec0538057007a380c184824704ae022c9c28a988117029c02b8e03007a199c0458a9484af2ebc5d586670079091e053803d048e199c5ac424796ba029e1848e03007a1e04ab180a7048e095c1c8851305e6203c47d91ff2dea0ada12bce03007a199c05395630cae189c2958c14848f029cab187bb1c060c245d782f3119e0ada053c07313260dc42358e030f321ee427685b52376171c1ed83b881172eac23096fc80b72a5400c8ab0807b1ebc3dc8c550f7201cc54d803d0b6a461c1f680a70f721eec62687bd186a022c32b85cb0d62016c16a8afa80b7138c367971500b6231c3aa885122ca184c58340a7873a0f1413387b90f763134367803d0f7a30d43c080a70b96148c5af837507fe035e2768338814f149409b408b807a1ef43d7808a807b029c01e82570f720c92053c7b90f5e315201ec7af0f72315412b803d0c4e01cc3dc87bb189a1ef461a85c325a6029c47d917f0f722ec438b82b6814f1ee454d403d8f721eec62686cf0f7a30d435784e30c4e170c33c85bb08aa27242d288a3110200f421d92750dea12142c085fd140e21f4053870d01ae04fcb8a895b05a608d4123826926d6465c494440b8f0e102c13180348b7711542d284e32c7e1bd22d8c8ef11fa4b622cec1bd03763ad22c3d14303723c72163c2c7297e0b222bfd795215e0c84882457b82e20f42207c037081d15060bf80028a73026cb418539006910be21787fe80bf576c6ad8e930346017a0a6c14d2c0514ee135832110b112a635f84a88a5f5f643f297c1181d11a62d482f2804314bc3e2814f00aa112c17b84ab05f233ec17a87c107c6155c37986f909a647f4880971908ca150429d853108d20084393452f8f7614bc0a7818900aa112cb26452f8f821f142ab817f1afd14a635f964a804b009483d976320fd0e2e188830a81cb03942e885d31541039655885cf154d009e01380e48497092c1d585c502c60e2c262839711461c1447988568a33058c2e2936f0a2f0e2c47491f70989121e6d888fb22fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec40c18185190207ac2ab87c107c254140c18177030a0f8c1ed8c812176052c398953e84970d9c184414b83be166c62c8c890496100414d8e5702960eec3368b9d1736169c149429b97ea2fc42d3829a8497446c8ab913320563a4487f86ed0b2507ae0f584ae8373169c12540238372008a23dd5ad05e5109e21391e688eb57242ac80310d425d72239cc810a8111b60a784aa82973c643768e6682831c84354402b805600bc0a5403d807a0502101c03d04050ff601e83fc88c300f48cc4445807a4c3a217c03d0d2110a601e850a883700f43784417807a1b2215dc03d0575029601e80a4843700f410d42df807a0b7a206c03d268d0d9e01e8366870f00f41c340c7807a031a204c03d1da1101e01e9362880700f45454013807a004a200c03d0a5d0fee01e92f887e300f47b043ed807a3d1a1f4c03d1ad90f9e01e8ac287bb00f4bb24397807a49721c8c03d27f90e3e01e937e871700f49454381807a4a521b9c03d25210db601e8a3686bf00f44ef4345807a2c5a19ec03d16510ce601e8ad0866f00f45844329807a2f5a192c03d19050c8601e8bbc863700f45e24311807a3182180c03d19190bb601e8c5685d700f457e42e7807a2de2170c03d193d0b7601e8bca859700f463442c9807a32c2162c03d165d0b0e01e8b1a857b00f459942b9807a31d215ac03d172d0ac601e8b6a855f00f45ba42ad807a2e2a14fc03d0b790a6e01e8c08852700f45d0428f807a2a92143c03d15650a1601e8c86850700f45914281807a2e0a13fc03d17a109f601e8c5284f700f46274271807a3122136c03d183909a601e8b6084af00f454e424f807a2eca123c03d13b5090e01e874882173d247b985fb1ee10416894912f08fa39f207fd06b0bf6447a070d12b0b1e17ba039c10b012201cc0c580ff0286541452280e107ca039c0829695077208eca6e410585660ee408f40739a5635140858091298252fc0718243276e091c0c780ff02865414082807305da3214109841d29e9091e01e84f30936128c2d086ff070d090e12982e9058e051e1a383e481c3051c1b891d7031501ae0708877107613c403582e683f7060c1f196a282fb07ec33483710c7229f41ed82f502fa5a8c1a281fd0a0613fc147417d8c7203c433487b30d8209fc0be94c107f509062bf8f5c847f1e344749165247629049178b07278e31ca117c14d032908b63a8855d0c39089601e85cb0ba631a2107c20f044a39bc1358e62844b09c413790a2841f42c4870826d1cf507de0c281770b3d07d6025976a83e724bc80c401980322e120f8c6bd0601076e48087d52c7217f20d7c149035d06fe0ac81be83af169c0b185c50e1623a4b6e87030e0a4c642c141d5849220b42398276839f05bc2ca838b04c9005e00b8fa11da606dc82e403d8f7a00f20d9c51516a506be3ae855882c3174417941198cc214ca086c661278e29a2005c00b0ca503e61ce926f240e4794a1b86a504c605a429c80350846136a06dc465006903363a880cc81ab0dc41838767078a5832066c73b05fe19fa05ac7310622043419b40b3806a01c465440b19f9641740d1910a80ef1e3c3c887030e0a19f403b8396812f1da423d409592d6418a033d1f70a2a16e434187e280cb1b44273406386e6073c36380bb0526154c28040179e06067c0d94015802e091c00b80d5002a43e403382810126018c03280cd20d2025418c94c105664124bd394eb131200cc42188110be1025600a801721f2019c14091da80cf005c06a8015012603340658067002e09a2039d4c1055e0bac12b4067802e035487c82b320920abc15c8295207e00546c993b7091e08948434017802a033404a80170166019c82c80d301963b8a033c095002a036c0318d9305020a1413e903f09b2423c0338181035e0624805945d1ea6421c07c863f0d4d019e6c98095002a02ec13e828509b2423c140903f012e412411d8073002e099c033909b0162184405a81db210e0fa423381190d22100208cc06700ca21b4433881d10e207cc20b81d50c860882058c097209208ec04a80150176005c058908708921b8420482208163364c04a801504fa0a1426c908f002e025c824823b050240fc13380650c7e1b8411081d503e6207c43088ae802f025400a80bb04ce025c824806300ca364c83b816102fa3d4c00b905905020a1415a903f016202d4190939f03ed005e00a816102fa3d4c83b809504a60a54133806300ce01946c980d31dc612ec201908f050e40fc19081190fe21fdc438883b10360b840f881f7002e197420b4161a01641dc00a809500e602ec12980db012e41240318d9302c241640698ee30582100c0eb907f22de0a1ca2e838f207e421c29d863f1ea62f245e88b9f031216ac84d41d781b606bc0c780972092033416084fd06be02420b0c2e9012b058477180d320b2025c824801501b608ec68982b11b260ad4156856b012a042a0b0c097209200540668d9301260af406540db802a1bf482c80d31dc6024c06d84f90e31036e00a86fd20b2034c7718d9301761a3a05ac63f03b6421a04bc0db1dc6034c82c8097053e0f6483f4097812e036c77180d320b2005406680b502c20a04b224161816a025c06d8ee301a6416400a903f135a208c40b8161210e18fcac194db04ce46bc14d4161a07e26b4414885f01b63b8c0699059002a) (ReplayFast.packedGroup 6 0x596196853081c3460c37c82f905de1e1404f86f307b21ecc184836707c6038418f80010b220c9a070c16f02e21be417a86f305f21e1429886fd07be1f0418487b305de0f8c52981e108b60f9caf680e1004204242838b9482a70bd41f193b702a503463e282ef0f820f641f183090aae1ecc2e393f3053e1e1437e816507f6034404e4165803e38d2029c30927a6128c1d586dc808b011420e833b0bba067a022c1070db6014c02285dd0a9a50cc1c485d7220205920cfc6db09fe252c880897f24de1412029c6db020e0114a19838909ae38d490a805302cb50dc282415387060642098cacf0bf2090203fcf071f9a067c831401980322dda035c07f00d5048e0748c7e82131c9c2d983fc81d3577c18e805e81cf04ec0b8812307a1020e0a78cfa81031bac689407f83da2d7a035c3ed16bd00de0c0964b053d00c62458eb6805f126416840258dd6018200fc01f1c021e143c38d452eaa00da00fc02500e634ac04d94c12666039caa780e9010250dc1f29175044612548f2837d0d2644d44018169006a0fbc00f8a950dfe39240fa8c8914aa0ef4546402580e64adc03f8083298255dcb4190f90212054c01b8fe321d63a0483f913d006204c413783e506fa00bcba99603032a16bc97f8025061100be6958101005e065427981f50aea1bac01281cb00d62032017c313005e1da45228360806f054c695957729820f941b8837d0662086c1448037005e516201bd6832aee530479b8289256e01fc04d97532c0606542d781f525fe0c24b5181dd04624fcc2b14031a8064adc04080832aee5a0c04d94c121d63a0489e803700625d4c27692ad004a0c242d78628806341fc7f1813101860c640188101021e05942278125112610ac4da90cd226e089c3fb41539fb6448c0d09076821353040849577256e5d5403f84810a360f941a0837d0485042608494c103160ee4a1f4109a9820d1c084957707c904261a3818b2a0a08fc1f240d98dd607d2052c09b020e50dc118934300fe0e7495b40138026029420083bd041d00760e98153003a15ba03cc0d91be9007619783db03a2074c1f0844d0896111c2ab801d02f205ec423909f0ee201e4635859702de115c3fc407980f2322415b407998b2119c263401d82a6074c0e8844d0aae111c19783db07c21dc43b9801d030e01e48ae81090aae1dc40da81df0e620d6a0dac447089a58cca7a8c59072e13ea0a5c6a1241e5dc2084c1af0d2e483c23a407983a6155c1f083db0ee2022420f8109109d00761ed844d03a60cbc0da814b032607142ad83e107c6112c2ab87c1003a162c2c692830ee21e1420f85450112213c03c87f8836b0f841ed81d30aae07142ad83e302960cbc226844b0f8200743c285450ee2111c044841f036a213a00ec193011231ac62c829f09d6007c90c8a23040e200c209805b003a031a197c1d30f62155a007c5cd001e20920c2c47f03090a3e1478a770752298a18bc5bf0af6316218ac5cb16050b7e18a831684370cc41f3401d8b960e4421485ff095622ac1dd821b05be1f4c00e8a5c850f0cbc8ba40a5814a0d2c143447f925611fc23c8e468957170c70644a388360c2224ec0eb0cd610aa24dd65b09650846a608210891f05dc2a0448d839a074402344778c1a4722218c5871fc1100e89d91570352424a1a5c34b08050fd635c85ab11d50e8e8318b7b20250d2e05285a915510cee27f97488517010c1454329acc20bca06bc78506ea035a159c18b0936063a13bc171053d09ce0ca854f0315089e113843084931dbc813423f81ce0acc11d8a4529b905f60be89928453253c47d83a90d0248e48bb42058e1a1c248b442018dd608820fac4f300c107be11481f483ab40d47d9819f1dd1010602081d503dd07b61d683a70651075662a81d51836174c13e917b2b3e2d7c24a8bb083ab09f41de917b03da2d7c1d681d483db0d2c5d841d58ef6092436882d50d6245f439f929311e2143c139882d106621f4383875303da09dc4e386ef03aa08120f7c0410d621bac59882c503de2b5c1df82012d322d7c58a83ad0e7e1744030823f054b176407c41ef80822cc424682c480831bac1e387b5186a1d8c02082c52bba2d7c1d6905b11d247dc8d0822115ae1314b3b8b1480831d8c1e387830dd601040f780c306e25514078833b0286370a0f7cb5f074e0eb4247404184921b4416a83c70f6a30d435880410c860e8c5af83f503de07b413e905b11e220b4419887d04ee1bbcb8a86772c0a22e410492592a5a0a92102d52d040a19da1fac3c700820e8c5af86eb08ee20ac4169605106223c410488a722fa0edc24743a38ec655149ef878306e218d406183a3234e4b24b3b83f48083010437582211761123e11083288083123c5af804104f9123e3b183c711a6351c4c9448d8d9e194223ec3bb2595117e3d98220879b172c50343178e620c5c22f803484430e741e6830f25ea481c8f296e1286e05a423e83df217a2aac2d6953904764b24110447d88fa0c3c93783cd286e481c0b4876306c2098c326448584860cba23ed20702d20f3423e837b1b8511f69038169079a11f214ecf55053a0c8a23ec3e5028a370a14dd39b0102439c1104293a0ae3f1c0d090e883d7169c17940b7816e57ba094c5c30b4e2512014c031005204a43fc414b83a2052a0c2cfef13fa3f9a0a5c1d30aae)) (q (ReplayFast.packedGroup 6 0x6a162c4db2d061342139c0bb04e50af61298278814323741bf80a11be1054e1838d4a8053094c01440eb82a613dc01240278dd603aa002c6eb004d0006000800482fb05f400240b7816e00120fdc1fb0009084e3758212854b1bac303429b8dd61182141cd57000909ee1b2800484f317cc00242758a220012132c6eb070d08fe950800484533b5400242278dd61812111c6eb217908863758e7684371294002420d894200120facacd000907b637583dc83d35d5c00241e7ab4a00120f2d681000907863d9800483bf594c00241dd883200120e5d579000906d637593ba83671baca55419f919600120b9c7c10009059636d800482bb1b0400241578dd60bea0a9c4f9000905463e2800482671bfc0024111842e1962030c2f3153e0adc12b85a902a101763b5806100020f9402e876b00c200041f281cd0266117c5638407074209049038159061e4bd48dd8275022104ceb0196cb023d0446203943707960d6c1e493210e9609041a48110825704ac099866705062c3c0348ae682670b1458a8b21262a2ba2095c2bd16322bb498a8b2482230ce45698ac928724d02059c37d2d3202cc3e187c101d600143d88407240e05640bd817702220904ad191bb118502ce1f287c1074250dc18792f5073e45cc85e8e7702d21a6c35288c305b65154819812b053602ca088c33915a63a9456440eb81d6044409981438b960c22099c5d12c3a0bca088c22115fd03ae11081111616172458e80eb2dca2c62075c5d101d504460b096e50629043e22e84f7121e129ca6084d70dc2457caea40eb8b9e2c2a030c22100c1039e0d98582807f00fc0d081a505323a8a070c17708e5002e392800a816b169c28c40ad8776121a011c1bb0045019635780648157147421340a3816a026204fc71d069d025e099812a800b025c6288221012e31445d7800504f6027c2d387b50611027e0028163013e09ec03b88e923ee46848c98393098a0ed43da876118cd027e04f87b504f6028c1d5800502c60c2454c85c501560bf498a8c3c815700142e2827b0b4e4cac61e8af92e165d2a051c09f04422eba04fcc51012f001413d809f175e22b404b8308813f00142e8827b092a553c1ce8b5d1532567c57c40978f8631343a680050ba209ec44e83bb12fa08a41d582fd16ba2a642db806386e2018a002c00505e609ec28d84ed16ba5a645d7809f2d560bf435c8097078e0f14628895715f1027e13d85d50bbe0c2431e8c50812f5a645d784ed16ba146cb5582fd2cea09ec35c83a905fe1cfc04b87692625025e23e8c50800b0bcc13d80970f8631343da80052d3230646288af9175e0eec2e9822916ba035413c8c44800b1ed413d87c3189a306462883bd0ea2174cb3488fb22fe00145d784952a9e2d74acf8a98800b1ed462883bd2ab609ec4b2800516ba126c54c4097861209ec04b8b5d2e5e314431e80e7175d025e60c84950cc62ebc2e4827b18a20eec3aa879f132623fc47d81e911661f4c9f38a99022230f493686b30c825d7c17e407ba88a18a2031c98900c5015617f821c808b0efc1524027878a0ba401385e8806f1cec28a877d0ea2234444692d526f900a616385e8804f05e41c34001800200a40bf80270b661f143d983d907c600dc2f28072806f00dc000802903121f043e283090de61bf401386bf05de011421c85290e3e1ca403d92bb0aa9011601b8001005205fc1ec83e30c1100de01483d92a0a50fc0a1899307720e6c02a4029804e00042d987c50de61ecc35f82ef05f20f641f180290f0e50dc0ae9333063e098c01b818b073e127c16f92810156179201bc0290f0e1bcc01386bf07b250dc0ae831f04c6000417782f926661bf40c08169095200d41f797188053009c00085b30f8a0c2437986fd0f661afc17783d907c600a4abb80370a0a1a841e1807a806f0bbc01380010b660f8c1ec82f70f821ecc1ef86fd0de61f1401495770d7e0be4940844509aa00dc29f8157088500a62d9818b29821244b2b83c30c110086083810f061a0d5c0f1889280031f043e283090dfa0f7c3d980270d7e0bbc17c83d907c6171cb7380cb000250a42f58021031e1da40148175090a49ba000c2ef05f2009c35f86fd2dce032c3d987c107c61f142e386f307be0f64000845d277a02b41e1973101d5000601386bf0dfa5b9c3d987c107c61f142e386f307be0bd417783d927fe04ec00081e104ca07940768096804f009c1ec8045286e1e1c37e82f505de0be41f19333013e1bcc37c8531032205a420584230bad027e02283d9004e1f1414f85dd02e5009e02287c10f8a009c3cc83e32d320342022c6fd0f821f1418480270f320bd417782f907b20f8c022930d2aee027c1fd83fd0b8e0084106912b081a1da406183ff09da028c1e1409f85de0114abb86fd0f8a0c2417a83e3013e31b401085ea813f38d414f404587b20f8c03986fd0f8a0c2417a82f907c6011414f83970db631b40a9819100421be40b240458f8a0bd417782f907b20f8c3c286f30df210e429883fd0322162c1308608804f009c02287850b7e0bbc17c86db0dfa1be404f9440808b009c2df804481a30a7c2e340458f8a0bd417782f907c60c2414f8c6d0dfa1be403d85eb013e0082013c0d10f8a1bf407083e305ea0a7c63683d90f660c241b382ef05ee0be40a98021041a009c2b0804503cd) (q (ReplayFast.packedGroup 6 0x1cca7c80b3016211a403a40b388061bb414940b1856e0d8c2ad846900c20bdc3a696c90b0a4cb2055c79900ea0892052ca6b1479025e3638272811702fc0d140818cba0a1203bc1630b4e145c03b407d915a5e1203ac32700790186176972f078e0adcb4287b500c2138c963807508aa0c6c1888d2b0f6209f42ae86610602027c1a296c5076e12dc89c4075856e5a143da806109c60e0496386af1a5601d418d83110f62198c13e82af0aba01f404f8661060101f62df83450da20edc12691390a3e12fc45f86891e3622ac91f860303320b3203ac7b10b4a09f4295866306420ac4128923305fe0ae4452809f247e4ca419b406187020b7416583250a2a11542dc87b10cc6227c13e80a305ce1cec04f82ff2c120b8201bc2ff006d017620f8a450add016e05881a11fa500fe80d8fd9035a4482019c2df004900ae2af807d1fe5009e019802a80431a8c12c825507f1001e0988006803f0c2427182b68033481c010801907be009a00cc021077e00fc0a89437092a553c0e9801902d20e8401a926f0d26479418792df2d320564009845f07ca0a9400f860f0c1a02ac02d82c70ff607542eb826b084a130c030405b854a02e200fc023003e06f4a608423041e039201fc1692d32008416d83bf0026117c012800100b605dc0e6803f07c20c5c2f291231ef643ac9f6910a80b7117c01082db004a00040b483bf074250dc01a926f0d26479418792df2d320f9402d8023003e1084118831680b71794055823f2569009e1df835704760f2a010c1070042009c0a28847007f05dc0bc83e3077e074cb4c83a103a249bc0bd9437006a01c435283bf061e4b7c24a954f002600fc48e850d0aee0a8ca1e820f06460e444fb8b5e807f108c4bf402780420efcaa7839d24de12140224021aa9e1254461943d06fa0efc187801325be50dc93791e504c650fc191802707c605e41078a6080270ed41ce80132a9e0c3ca1b920724de4794131802105b6230c013c75d06fa041c022812b024e025c8734021a4de098c35291e5240e0ed4a1b830f002600841ce845f007e009c011833906f60de4b4c81690bca00d421180ab09aa0094106402780b60ed4a1b926f04c6481c083803507de009a02dc3b5073a004caa79207008a50dc083926f04c6036a022c32f2d820112013d26f007e009caba404580020f92013c3b5286e49bc1319207020e00d401f86a523ca553c009802108be1e1c01396990bca108c26a846501de09840ca849304ed00fe937869323ca481c1da801300420e7422f878708725a0c1328132804f01d42a485e4803307fcac483e480271254aa7920702f20e74a17830f07c20f8c01083b508be5a640e6816902f600640138025054650f414180f90026507416840278032073490383b505fa0b6a00cc3b5286e49bc131920702d200d40e89699092a05dcaa78179073a50bc1f083e30042117c2f2842308ca0a1c4bf81e301da112462d8239004e02cc1de805b1dca0a7400c4027ad32117c01083b5286e49bc131920702d200d42f2846503a20e74211897f08920f8414380ed03c6316c08882390e6a05ec24a81772a9e05e41f180eb002609045af805d077a2e345388b77056a2d44b3081f111e100860e98151007e0e741da80730042022cb4180232a9e01141974021876a00fc039839d01020b0c1f283b5007e008c1ce8073058605440109437003e57340d481bb004e3e7414c929e81031f0c1da803f00e653e429e8243068500860a883b5286e008401f839d08be0f841ef954f00e605b404080232d82041c1a391e50cb502061da8073064e007cb4181a90376009c3708a45014a3e7c16a80e48043074c1da8021061e58f2010c3b502a2553c1ce83e50442088c152803f042e40cc9038081004203cc24a82ad0c5104aebcc83e4807f011401f40ab8ed202ac1b0403f876a50dc1d0920702d200d493786a523ca054415284952a9e183c0e9839d065e0ce401f842509aa02e6a60822e807f074c1da839d02a21f0caa79207065e0ce41bc83df08be0a9409d926f02b212542df969b029a0ed40ca94c101721fec01f812a86730ed4a1b839d14b20f92197d6c12686088c1f2432d86fa0f920d1c45d094e26020c2c93b1912068c0c24327ac3205bc0b587c302a21934a4342c3aaee008a051cc35064a0b2c16180cd05cd0266051817b01310c7eb42827d0f6a30d417985a718361ab41008663061a23a48fb919302c62ec218ac3ab15350946366862f02c61abc22a84e31be6228443f887d12b65becb9b9715049a09443329414851b159c3c741a7abb20d4c0d181a71c61008e011828c86271cdc31b430d8ace1e2a0f5c30903d6106a183c5ab0611029e0a480c3014e0d542ac41158b7e4c2c62c408d811a045217ec0f9268506f634d86a508421342011c1bd00450bee1e08fde85df14dc74a402380463aac0d38fa485371dc414d830a851b0bbc14641b18b7e02c40d481b085f31bb477a42f788f609f217ac4630dda1fea177c91b1f15054ea0183c502a50b7eb4292c6855b57440ca4281855a197414042c79e1e3aa416342d18862167479881b71fed0b1ea0f8fa2837b008c0d481bd1d3d097e2e285170fd906960ea81a503423a8207bc0f70a5a17d4219409f878e1d8469586e50ec61e0c8df938b043e132c21283df079e01b41ac809f04be) (ReplayFast.packedGroup 6 0x767ea911f224244747b780ff087a37a200bc7b10f6a00ca005c0170f52005c00a87b10f4a178c96385e1063e07341008783003a002c12185588017002c01f809b04860a8200ec1d30612128c0f5971d0dba058c12f401787b634aa00ac3c70ec2198cb9780152d0a005c00e8799040201843da82dd26561ec4051401d8402005cb428015049e0bcc136879904020184363932b258e1e0c3d8831f0dca152c1e3876304d21d442ae816307021cec17f80cd0cc2019c19e88d9006e20046ae8363253a14143fc4017802e1ec418f40178f6a5a141848017075200742e485c516c900763b586ad05e6169c0b1830d11d247dc07340178ed61ab4100801705e6169c18688f3045a08045d240178b9217145db4015802a08040fc401584021ec403580150cce09fa00ac269074e095a007c0c70852169c1c8824f074e09a2006c26d051e0eb41d58b38801744847ec81b71e2500262f282010f52001c17d87b1063e002418484a30dba5c740eb8aee80130b1c17d87b1040223dc0294007807a1dcc3e18007029206bc2b786970295001e01e87c3234a05cc3d8801d0ee21dac03a8007036a11342b7812d029e002400780170016003495780150bca12fc0b782ef046e007c74f8fa9086a444c0678e3f092e1bea00fc23705de1a7c1634015801a4abc3b5801f024a005484784350279007e00580232d064cac04d84c118b21e142d9824504b615ac0ca4017801e11340b987b10f8600743b583d900f6470400b805f1c6e31fc091908300721a7c1b78fb11d3e212462c80d3239a16cc21d8195092e050200bc2b307b25a0c9958079032a16cc0178c591b25003e3d887c3003a1dcc3b88d77002e01ec15995df20d21304b41800f062e025c0394017802e06c425f9068801300f43e18007089a15bc0a791a502e606d400e80750012007c00b81b1097e016a00fc7b10f86007403d82b31e1a5a0c995800f032a0afc39481151bb9003e2d9802f18b23772004c03d0f86001c226856f029e04b48d28173036a1ec400e876b00ea007c1ec82b300f60024b41829505824cac03c81950b6600bc62c8cd71b9636e46a08def04de003a03cc2c103660afc39481151b9636e468e8d411a1e37ba004c23708de017c71b8f17024600e406e836f108a49643f98079022e069c0048497239e10ec0a0407b803a0acc3d887c30ee61dc42f2920f097a163c054816f012e06542b583c5039d01ce15f8194803f0074003800b003200f43e1844d0ade053c8d28173036a39843d887730ee21dac03a8073003e179490784bd097e02e404b820705de49040d2401f801a002c01182c309820764ac6801f0366084c394878519fa04540c68e150c9636e200fc1950b6612642a78c59017d003625d84b70045002e74e8090800f002c00e80750ae2002c00e8075001a0f94003800b00ea01ea006c00b01b200f43e1920f0f62179400e8a470166500c202400b81b2001c01e87c30f621794907801d001600340538404801b062c1e294c08017001c01e87c3234a036a003c03d0f861ec406c85e5241e16fc0b9801d0ee61dc43b580750ab6002c6ea808307b2221c003807f046e029c0818e99222610d400690f0800f007404183d9007a05cc00386ed1f55001e00e808307b200f43e187b101b217940b9858f000e1bb4af54007810600f43e1801d0f6203642f28771241e1dcc0b880a7020604240b985950536163c1ec8e61003e4f949688007061207e42fc9102800f01d4184800704d1007e01e81730f86007a041c03d0f861ec406c85e508ce002cabf91a51cc205cc00e82f508c6055c97d801e801700f43e180d9234a398400e876b00ea020c005801705de08dc8d982c6801705cc00e83d9001601fc17c9242801708dc00e83d9110e04bc26484110f86483c3d885e50b7e05cc3b5855b001a3f047d5858f0b2a05ac0b795eb0536002c8af80c51e6a3f147cf831d0bf23c52062c04b0d3e3d8c7b28f4d178e10da006c3d9110e04bc00680c50d3e1bb474c40c5a2061bb4788400d9c9603140068936818b1bb479e400d876a0c741b78843108a1fbc3f98813298e26c400680fb01fa031416a829708d60ebc10e839916da214c447853481b300f43e191a51cc205cc00e876b00ea036401184d32bbe0f6404182371c6e31fc097805f0dda1a7c9018ff11d61036601e87c3234a05cc00e80d907b2360406dc3c5256d036600e809100ea01cc03dc1d906ad01ce00e807507c900f62ab81510aae188430b860d1e020c9c956803d00e6043c15b8469042201ec6b44073878a01ca01ec073078a155c310860d00e60f6478087b5064e00f487c86170bce4ab4938807501b20c6484290df046e0faa06cc7272982134c03d8c7f010603a413440738aae4ab403a801d00e60364306802281b30c9c00c80d9253a026c95b80db088e127206dc6e90c1a185c31084d125464af415b81852d3a02f206cc60d012101ce2ab801d29f2183403940bf9c0206846a040b98b6602e419a872b032902e6640846d260502ce233878500e618240c7818b099e16cc30893b6814f0c9c2ab875d0f0a01d405383750d86054a03ac07502a2536203ad2c700ea0df406c407586fa01d2058c327178501d60aa94432b0e01d42b9844b0aae183477f407582aa0df41f092c70aae561c306837100320c9c1ef83d5056e)))) (q (q (ReplayFast.packedGroup 6 0x12499582b7033a009c05880270092010403181ed0776019c47d87d3129e016cb6e402780c607b4004804926560adc0ce80410d9e00943a6804d07760dac03388fb0fa65b7401393f90cc20c9c5b840498012012402680510092002403186cf03da194406a8661152d014603180490e9a002436781ed00a219441b5810c80a30024024804d80320a5408c40498082002400c80630d9e07b40128a9b0ca20124035961111d2459419393c70afa2f0a024c06303da1b3c54d8651248a0022020c31303d900260f6831303da018c02083bd00ce23ec3e996dd004a0c9c004803106520ada004c04100120f6402c81ed0082018c1de806711f61f4cb08801903f1010603181ed0086019c47d87d32dba0064020404380260eec56b404180c61b3c0f68ad70ca2295c013803100860ada004c0630d9e07b43568025077a019c47f88fd11f620cc43e886f0fa65844b6e80410e9a01b402b954f00620adc0ce80090dde01940248051064e0582004c1ed00c60ef403388ff11f61f4cb0896dd008219cc367806d00ae00c415b819d2a9e20cc012806500120126026804905560934193898480cb018c0f68031056e0674013954f004a01941d4895480cb0c9c4c1400983da018c1de806711f61f4cb6e806d00ae00c415b84e108e211e447f887d00ca553cb0880410e9a23f443786ad004a074c2f382a70dda19848288d6f2a2a0024b628bac80db018c0f683bd00ce23ec3e996112dba01043a688fd10de23fc43e8833105a1b3c356802503a6179c8be8d1105aa229c98082a90dde08ac06086710492413c6b983d5209653a44a181ef26ba0d347cf405185ae0b642f386710dda0a9c23b806d07aa0142036c1d3012a183c318876d20d1015e0f68063077a019c47d87d32c225b74020866715290106020806303da006402b806d033a0adc018831514fd01b65568bc3004e1142033c0630d9e009496991eb289e48ec2e88c1b064e291435b4063807a199c01b404383da0094193804280b303c402c899280b7009c5af4059a3760ee202bc3270049012e02580490385015600c824e80a319cc0e985e705b21bb415390790c1e41fa023d38b1759011619382f28087159c19488e922ca010c0ce801c80872c540228331289d002610c96c2800b04840028031056e168c02883c500860c241cb83070012105c17585cb008e461c0d594df04da1cc4391875511aa082400883d306b9010e1938051078a1f0c0214051824200142d1805103a606443048059298101460028031056e009c2d18309072e0c1c00484170b960154175918329be09b4028806d0eaa116202ac5a300620e5c9fc918304a6537c13c871b0e46521c00391d2800b009c02a825300ae016c002827880b7015402cc32700af00c41cb8031056e1f0c9fc82f702a21984101405582b2011a028c03f05d609a412782e504d9011e0288031004e011c3e18396808f0adc2d1804680a300c415b80270b46010c023c327230e0c2418380090156105c175805504d1010e01882b7004e016c17b839708d20bcc2c2815104d200fc175824f08aa174435786cf0e9a093417f82050d0900c601385a30176010c044808505e2011c08f819507b602ec2d18043010a0224013954f05e20b8c023811f032a00c40c98057243209640ba83c90bba4d0a023c6c7017643647e484ac808702ec2d1804307c64e1c013954f0d8e1c9c00191870515010e05d8059004f168c021806300860adc3e1802702a211a4217866704f9010e01385a300860e5c05d86c70aa6011c08e811b05c614040fe802504e9011e36380bb1c7606540e681d107c6011c9f290d9011d010e01385a3070a0e5c05d86c7008601442e0819280a30e14244898906661b1c05d8051095a0fcc061811d05c601bc19581fd2432011c35181d1061606443ad807a804f0c9c07880270612168c08d918708ce155c03a8079038a060c0fb96330a420f8c2df816704360adc03382bb09c64b0caa5402788ce168c8c38027070a08f4537801107b6500a013c5a3004e0e14b12918c804f009c12285dd000d0026004824a810f0024075400580120012012c0090049020e004918a80ff0024068407b8012038203cc009091d01d600485c680e700249f940038012000a033c00906cd0186004838c80bf00241f3405b80120dca029c0090bc901160048b18807f0024176403d8012315201cc00916c500de0048c428067002454f402f80122ed2011c009183d007e0048c4a803b002457f40178f0a1c6c391851b0ab1005600483c504c9004600480070005002e06b8376801307843da87b1002e005410097090bc61ea42f0831f001200748904009ae12178c10080150016005c3da87a90bc20024a8286e50f06004400f9343020e4a7428280872d1e089c4a5842b013e011436383fa803f0044b8485e30402005400580170f6a1ea42f087b1063e027400ec30909465c7405a86dc8023005400b800b2e12178c10087b50f5217843d880092a0a24d425f84cb2eaa062c0c780e30126530400880bd061211bc24f81f30216066c837907320da1b740ad93ea8023002c1748147133500260048113097e132cba980f502021fd400e80111f463ce47eb8fd901be17ec046401183423d24838906f20e6422c07b852d20ea4ecc5fc81810fe21fdc27184e91caa21c43f480110829) (q (ReplayFast.packedGroup 6 0x9c00981730aae000401a837f006e50f41d88030806f00141f083db06ae000415e819f059e53b4b628d46806b00141f083db06ae03c401381730026155c000835b0ece00d4018815d00420b3c148403584ce46ec1d84027800a006400981730612009c3374031800a0f6c0b980130aae0c249e986f7005f0adc2d58256805b07341ed83e10b32026400bc0172a8d008e0a1830900261724011401f800a05cc00f4027800a004c0b98027061100a60028165009d009e25180730c7a1b72010c00503cd007e2b3926a802b00140b9801e80270014009918302de146c2ee846702ca1e140b98015078a0b142118243089d005600287690026146c2ee96b10f0a05cc00083e5291e090c1a0401385e600bc0148309015a0154009802f00520c2405680270e9a172c00c873714ea1aec9a4970d11d201048b293c700f9004e00283090052172c013802f015a00c402a801502b24bbc289815d0ed200640008b3713260dc4078898900260084b2d802d0c3207d40fd803503d2032c34b86a111be07941fb4031803200bc0148309015a093c002803100520c242e5801902e600e403e91ef006d00e60028309005200c40b993f90082270c01bc01f056d00c60178029061202b400c803114ea00bc01380290e9a0c242e58019075a567c2b68ad70da639fa018c02f00520c240568054805f0bcc00283090b4a0adc000822880530bcc00c802f007e0c242e28077075200e4184803f0b8a01dc0b185a700320dc44c48083000a03c44c98769003200040ae80212cb600b40f4817500e20a7c6b28618804f00140b9803d004b0bcc002801902e60c2401288ad17610096002817304f9007e0438005000202ec13d401d861216ac9b088e922ca13345d29167061100563a687370b4e4d02009c005004202da007c03f245e1e7c520936d05921d541f4400b89ba072a004c0050b665abc19381df02f201d2002c009000a00fa004c00b00121f0c18485a70026003c00285c50032020c00e9693005d002e007801905e600540058008802b001400a401b80be00cc01797bb0071004e0028013003200560078060802700541ec801300121f0c1848019001e0014019802f03721a5200ac3c500124f24004838507ca074400980c32eb208542b44013814a0022008c0190025003e0078031000e0adc18485a90089003e002800900221f0c1ba800f0cba58c402e801e8023004400c8005002700e4017897500390046002800905d20df43e183c5002a00a42f4833f0306061c1208038801f001401b40078b560092002c03b0d9e009c0078013000e010c00485e70b66001400d863d0ca20044530401b800a1b3c013800f0026001c00485e7003648ec47d87d3008616cc0548a7522fa2cdc008c01107b60292021d32b0082012a00dc0a9174a006c1dd804a80372e943288a8e80270adc00280270b56003c004801b00260eec0038ba5009224c200dc04d004e138c00285ab0d9e002400d8043000a009c46488c70fa64594936870123d901360138005001e00241da80071c3e23ec3e9926d00931cd48ea400f801e0bcc02483b5004e387c47d87d3000a13b4b5782b7156a49b2024c03b000a009cb5782b70b561b3c00485cb02725ac443e80438bee0cb2020c3bd008500ee00782f2800b003c1798041000e009c01d8e1f12021f542e586cf0092012c15b84e3000a000e2f386030bfa07142d180028097179c2d9803125f6000c26e801b838a0f32002c0490082001c013803b1c3e240440287d50036172c00484e32c4a501495984670096071430085a3000a06fc2cf404b8092002402080070036009c01d8e1f11fe21f4b1292b30d9e5c5411a82d30882138c357835f04ce23ec8bf883310fe172c2f3876b00060cb42d18483079a071c0e481350fb2477414a875d03b609a40258351275210241c582cd049a1dfc0ad815f0332114c3e582ab041609c2025c3d7051253040c08a148093010400380270076387c47f887d116e21fc00d85cb0bce1b3c004876b08ce5894a028049056e138cb8a823500960c640618669231a1ddc0fb80790eb2000cb8785a3090639b41e68441039201348e7978706d901361d184bf1429012e01386cf0b96095c134852300a901260048041000e006ca029625004e179c01d8e1f120220142e580a90b665aac97980790092463425e84b721ce009c2e586cf08120a0429183f08093056402481c502f2022c0e040498bce000a020c0412d5e003c0244041801e0104024ca4501020c02020c2b7004e00ec70f88ff10fa1b3cb8a823505a6138c2938901100a21fc2e580090ed65ac48c191870bba05642d181810096120c73683cd0c3e110409f936a8077004c1dd824e80370df4004400f8032006c1278041061202b400785a5056d003e1dd81630ba219e4402804b1c3e23ec8bf889d015a00c491b85e70032006c2bc8247001e0e44551871106060c142c4803b10860dd407880c3063200243ae837d0ed64754003805d04e2054c332869d0a860da46ee401b8036009e02083088037009c00c85d10036290447d87d30b4e0e54b6e401b80361d4c00c802700820c241ca812880831f0c004401b8ba201a415b800900320df43ae8027175a2b5c1e2821f237e1b8c9098425003602840644027801222b43e18308804b00c415b4009804a07b403180090032) (ReplayFast.packedGroup 4 0x1b5c4c5801708ce077200bc00502e62bea00ac005001205cc009801500fd0046002800f057a0c2400780070021003e002800902e6004c00785a300e9003e00281730032003c0fc828c801f00140b980230032004c4749165001e4b0c3cf922f00820eec09b400f801a0c2401188f30faa17fc47491a10032006a006c005002605cc18480732586006436e84a30046009c1dd817d0f3e4fbc9e94009800a006400981730612002400684a300e61b74456971d00490036002800d0026002402983e107b6008c0b98557000244c488c90fd1fea13d4119843f02ee3e0a006c0050026002402983e1039a008c0b98557000219a49a1943f004e40a4898911921fa0e947c1400987c20f6c0e680090e62005a004c005002600b423383db039a0714011801902e6000418481f701e2009c004934329c24bcc2d182b70bfe22ac45487d322ca007c01f800f245e01041dd80468013001423381f701e2009c1f083db038a008c00c8173061200242d185b30bfe0adc45588a90fa6459400f803f001e48bc02083bb0cd62eb2004c00507c20f6c1ab8013005a119c0fb80f1004e07440b985570032000418494df02f200240b782b7006212fc26592b7020a00840148215001a0ec4246802f085a445c74690fb1fd600ac2074031800a0f841ed835701e2))) (q (ReplayFast.packedGroup 3 0x53a2005c005001205cc009800700ea008c0789505001a155c0bf825d00a616cc15b818902fa00640008309007e00cc04180af07ea065c7ec4007800e09a4002800f02e6001c009803f25860034011855700320004184824f05d600443d189010faa000c0b2800a802300fc12782eb0c16095a007c00704d200140b980070022003c0028173000e09f2008c58504f9003e0028019049e0bfc009826d007e0c24007838f0f0a119c0ee938504ad003e01f802310aa4f1c1384007800a00340048023002605cc00083090ace003c0038075002a1e142d98011056e4b0c2d886b924d621bc9a688e9076a45941f2879b06c6) (q (ReplayFast.packedGroup 2 0x5414006855702fe097402985b3056e00041b883e5076a05f400c827d153600f45d883ab0039000e00280070026008c0789505001a00240b9855700ea05fc12e920f00a6162c2f6874b0b660adc1b883b300020f941da85a306320c24005879f11f624043e987d5263e000c2ff824706be139426f8a31046e) (ReplayFast.packedGroup 0 0x28151000a000c00481730026001c03a802301e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35576 : (runProg 6 (evenMask 217) (s35576,get4 s35576 0) p35576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h42 h52 h64 h78 h91 h94 h96 h103 h106 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z7299,(R u1 Z4 1)⟩,⟨(R Z913 u114 114),Z4624,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1735,(R Z5696 u114 114),Z1735,Z1735⟩,⟨(R Z2478 u64 64),Z6592,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),Z3677,Z7461,(R u68 Z169 68)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨Z1945,Z5819,Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z6853,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R Z7688 u94 94),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5277,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2064 103),Z6110,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2914 57),Z6979,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4385,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1431 96),(R Z5405 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2316,Z6318,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7163,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,Z7365,(R u65 Z24 65)⟩,⟨Z966,Z4668,Z966,Z966⟩,⟨Z1799,(R (R Z5761 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u128 Z2497 128),Z6664,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3738,(R Z7502 u94 94),(R u65 Z218 65)⟩,⟨Z1147,Z5157,Z1147,Z1147⟩,⟨Z1969,Z5848,Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z6903,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z4172,(R Z7736 u94 94),Z493⟩,⟨Z1305,(R Z5300 u114 114),Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z7009,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4488,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1497 u94 94),Z5530,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,Z6378,Z2347,Z2347⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,Z7411,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z4715,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R (R Z5777 u42 42) u106 106) u114 114),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2585,Z6750,Z2585,Z2585⟩⟩,⟨⟨(R u15 Z289 15),Z3806,Z7557,(R u15 Z289 15)⟩,⟨Z1172,Z5190,Z1172,Z1172⟩,⟨(R u103 Z2013 103),Z5978,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2783 117),Z6924,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4236,Z7788,(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),Z5336,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2221,Z6224,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7050,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4564 u42 42) u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1581 96),Z5559,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,Z6466,Z2402,Z2402⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7228 u94 94),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3613,Z7437,(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R (R Z5078 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5794,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u52 Z2671 52),(R Z6796 u94 94),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R Z7643 u94 94),(R u4 Z353 4)⟩,⟨(R Z1204 u32 32),(R (R Z5248 u42 42) u106 106),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2042,Z6040,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6942,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z614 15),Z4286,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1393 91),(R (R Z5380 u42 42) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2264 u42 42),Z6276,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3037 121),(R Z7108 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4584 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5665 u42 42) u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u103 Z2441 103),(R Z6542 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z7303,(R u1 Z9 1)⟩,⟨Z917,Z4636,Z917,Z917⟩,⟨(R Z1760 u106 106),Z5703,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2484,Z6614,Z2484,Z2484⟩⟩,⟨⟨(R u68 Z173 68),Z3696,Z7468,(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),Z5131,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1950,(R Z5827 u114 114),Z1950,Z1950⟩,⟨(R u53 Z2736 53),Z6869,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4135,Z7701,(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5283,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,Z6126,Z2071,Z2071⟩,⟨(R u57 Z2921 57),Z6987,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4406,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1438 96),Z5409,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2321,Z6330,Z2321,Z2321⟩,⟨Z3158,Z7176,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7389,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4679 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1808 103),(R (R Z5765 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2502,Z6678,Z2502,Z2502⟩⟩,⟨⟨Z244,Z3758,(R Z7512 u94 94),Z244⟩,⟨Z1154,Z5165,Z1154,Z1154⟩,⟨Z1973,(R Z5858 u114 114),Z1973,Z1973⟩,⟨Z2753,(R Z6907 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z535 91),Z4179,(R Z7754 u94 94),(R u91 Z535 91)⟩,⟨Z1317,Z5305,Z1317,Z1317⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z7023,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4499,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1507,(R (R Z5544 u42 42) u106 106),Z1507,Z1507⟩,⟨Z2356,Z6402,Z2356,Z2356⟩,⟨(R u128 Z3247 128),Z7195,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,Z7420,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4720,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R (R Z5781 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2621 52),Z6760,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u103 Z323 103),Z3827,Z7583,(R u103 Z323 103)⟩,⟨Z1177,Z5200,Z1177,Z1177⟩,⟨(R u103 Z2020 103),Z5994,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2805 u114 114),Z6928,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u68 Z581 68),Z4242,Z7809,(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),Z5356,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2228,Z6242,Z2228,Z2228⟩,⟨(R (R Z2998 u106 106) u114 114),(R Z7072 u94 94),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4570 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1588 96),(R Z5566 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u15 Z2408 15),Z6482,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3317,Z7235,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3633,Z7441,(R u4 Z155 4)⟩,⟨Z1079,Z5083,Z1079,Z1079⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5800,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u52 Z2678 52),Z6800,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,Z7656,(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),Z5255,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6950,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4295,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5384 u114 114),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2276,Z6284,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7119,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z864,(R (R Z4588 u42 42) u106 106),Z864,Z864⟩,⟨(R u1 Z1663 1),(R (R Z5669 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2455,(R Z6552 u94 94),Z2455,Z2455⟩,⟨Z3376,Z7269,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3477,Z7340,(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R Z4650 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,(R (R Z5753 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2489,Z6638,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z180 1),Z3722,Z7474,(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),(R (R Z5149 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1959,Z5833,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z6878,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,(R (R Z4152 u42 42) u106 106),Z7713,Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5287,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,Z6142,Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R Z6995 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4416,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1469,Z5413,Z1469,Z1469⟩,⟨Z2330,Z6338,Z2330,Z2330⟩,⟨(R Z3182 u64 64),Z7180,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7400,(R u65 Z32 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4689 u114 114),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u4 Z1825 4),(R (R Z5769 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6714,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3778,(R Z7522 u94 94),(R Z254 u14 14)⟩,⟨Z1160,Z5171,Z1160,Z1160⟩,⟨(R u103 Z2004 103),Z5866,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2757 53),Z6911,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4187,(R Z7760 u94 94),(R u4 Z551 4)⟩,⟨Z1330,Z5311,Z1330,Z1330⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7031,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4506,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5548 u42 42) u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2382,Z6422,Z2382,Z2382⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7199,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,Z7426,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z4732,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,(R (R Z5785 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2659,Z6781,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z339 4),Z3835,Z7613,(R u4 Z339 4)⟩,⟨Z1181,Z5206,Z1181,Z1181⟩,⟨(R u103 Z2024 103),Z6010,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2810 53),Z6934,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4266,Z7827,(R u68 Z589 68)⟩,⟨(R u91 Z1384 91),Z5362,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨(R u57 Z3002 57),Z7078,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4575 u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1637 96),(R Z5575 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2417 15),Z6506,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3325,Z7244,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z7447 u94 94),(R u68 Z161 68)⟩,⟨Z1093,Z5087,Z1093,Z1093⟩,⟨Z1926,(R Z5806 u114 114),Z1926,Z1926⟩,⟨(R u52 Z2683 52),Z6824,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,Z7667,(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R (R Z5269 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2055 u39 39),Z6070,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2893 128),Z6964,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4302,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5392,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2291 u106 106),Z6302,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 Z3084 128),(R Z7131 u94 94),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z885,Z4602,Z885,Z885⟩,⟨(R u65 Z1692 65),Z5683,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6570,Z2461,Z2461⟩,⟨Z3412,Z7280,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7356 u94 94),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),Z4658,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,(R (R Z5757 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2493,Z6656,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z208 65),Z3732,Z7480,(R u65 Z208 65)⟩,⟨Z1134,(R (R Z5153 u42 42) u106 106),Z1134,Z1134⟩,⟨Z1964,(R Z5839 u114 114),Z1964,Z1964⟩,⟨(R u117 Z2744 117),Z6895,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4160,Z7724,(R (R Z466 u14 14) u42 42)⟩,⟨Z1288,Z5291,Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z6154,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z7003,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4480,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1473,(R (R Z5522 u42 42) u106 106),Z1473,Z1473⟩,⟨Z2342,Z6358,Z2342,Z2342⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,Z7404,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4704,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R (R Z5773 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6721 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3794,(R Z7528 u94 94),(R u78 Z269 78)⟩,⟨Z1165,(R Z5180 u114 114),Z1165,Z1165⟩,⟨(R u103 Z2009 103),Z5962,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2761 53),Z6917,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4216 u42 42) u106 106),Z7782,(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),Z5331,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2214,Z6214,Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R Z7043 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4558 u42 42) u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1568,Z5552,Z1568,Z1568⟩,⟨(R u78 Z2390 78),Z6440,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7212,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3599,Z7431,(R u4 Z143 4)⟩,⟨(R u117 Z1059 117),Z5068,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z5789,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2663 u116 116),Z6787,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R Z7633 u94 94),(R u4 Z346 4)⟩,⟨Z1192,(R Z5229 u114 114),Z1192,Z1192⟩,⟨(R u103 Z2028 103),Z6030,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2833 117),Z6938,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z599,(R (R Z4276 u42 42) u106 106),Z7843,Z599⟩,⟨(R u91 Z1389 91),(R (R (R Z5376 u42 42) u106 106) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨(R u121 Z3027 121),Z7087,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z833,(R (R Z4580 u42 42) u106 106),Z833,Z833⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5585,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2432 103),Z6518,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3351,(R Z7252 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,Z7455,(R u68 Z165 68)⟩,⟨Z1101,Z5107,Z1101,Z1101⟩,⟨Z1935,Z5812,Z1935,Z1935⟩,⟨(R u53 Z2721 53),Z6834,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,Z7675,(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),(R (R Z5273 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2059 103),Z6086,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z2900 128),Z6973,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4374,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5401,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2295,(R Z6310 u94 94),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7140,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z892,Z4608,Z892,Z892⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨Z2469,Z6582,Z2469,Z2469⟩,⟨Z3418,Z7295,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,Z7300,(R u1 Z5 1)⟩,⟨(R Z914 u114 114),(R Z4628 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1736 u42 42),Z5698,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2479 u64 64),Z6602,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3690,Z7462,(R u68 Z170 68)⟩,⟨Z1115,Z5114,Z1115,Z1115⟩,⟨Z1946,Z5821,Z1946,Z1946⟩,⟨(R u53 Z2731 53),Z6856,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R Z7691 u94 94),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z5278,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2066 103),Z6114,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2917 57),Z6983,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4389,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1432 96),(R Z5406 u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2318,Z6322,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7164,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,Z7366,(R u65 Z25 65)⟩,⟨Z970,(R Z4674 u114 114),Z970,Z970⟩,⟨(R u103 Z1802 103),(R (R (R Z5762 u42 42) u106 106) u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2498,Z6674,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z219 65),Z3739,Z7503,(R u65 Z219 65)⟩,⟨Z1151,Z5158,Z1151,Z1151⟩,⟨Z1970,Z5852,Z1970,Z1970⟩,⟨(R u117 Z2750 117),Z6904,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4174,(R Z7738 u94 94),(R u15 Z506 15)⟩,⟨Z1310,(R Z5301 u114 114),Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7013,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4491 u114 114),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1498 u94 94),Z5531,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2348,Z6382,Z2348,Z2348⟩,⟨Z3237,(R Z7192 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3581,Z7412,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4716,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5778 u42 42) u106 106) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6753,Z2613,Z2613⟩⟩,⟨⟨(R u15 Z295 15),Z3809,Z7558,(R u15 Z295 15)⟩,⟨Z1174,Z5192,Z1174,Z1174⟩,⟨(R u103 Z2014 103),Z5982,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2787 117),Z6925,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4238,Z7791,(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),Z5339,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2222,Z6234,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z7068,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4566 u42 42) u106 106) u114 114),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1583 96),Z5563,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2404,Z6470,Z2404,Z2404⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7229,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,Z7438,(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z5079,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5795,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2672 52),Z6797,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3863,(R Z7647 u94 94),(R u68 Z361 68)⟩,⟨Z1205,Z5250,Z1205,Z1205⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R u117 Z2845 117),Z6943,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4287,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1394,(R (R Z5381 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2266 u42 42),Z6278,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7110,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4585 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5666 u42 42) u106 106) u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u103 Z2444 103),(R Z6546 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z7304,(R u1 Z10 1)⟩,⟨Z930,Z4640,Z930,Z930⟩,⟨(R (R Z1762 u106 106) u114 114),Z5704,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2485,Z6618,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z174 68),Z3716,Z7469,(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),Z5136,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1951,Z5829,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z6871,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4142,Z7702,(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5284,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R Z6130 u94 94),Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z6988,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4407,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1439 96),Z5410,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2322,Z6332,Z2322,Z2322⟩,⟨(R Z3179 u64 64),Z7177,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7392,(R u65 Z29 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4680 u114 114),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1815,(R (R Z5766 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2507,Z6680,Z2507,Z2507⟩⟩,⟨⟨(R Z249 u14 14),Z3759,Z7513,(R Z249 u14 14)⟩,⟨Z1155,Z5168,Z1155,Z1155⟩,⟨Z1974,(R Z5859 u114 114),Z1974,Z1974⟩,⟨(R u53 Z2754 53),Z6908,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4182,(R Z7755 u94 94),(R Z541 u79 79)⟩,⟨Z1322,Z5308,Z1322,Z1322⟩,⟨Z2196,Z6186,Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z7024,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4500,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1509,(R (R (R Z5545 u42 42) u106 106) u114 114),Z1509,Z1509⟩,⟨Z2362,Z6406,Z2362,Z2362⟩,⟨Z3263,Z7196,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3586,Z7423,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R (R Z5782 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u52 Z2623 52),Z6761,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z328 u79 79),Z3829,Z7584,(R Z328 u79 79)⟩,⟨Z1178,(R Z5202 u114 114),Z1178,Z1178⟩,⟨(R u103 Z2021 103),Z5998,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z583 68),Z4246,Z7812,(R u68 Z583 68)⟩,⟨(R u91 Z1378 91),(R Z5357 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2232,Z6246,Z2232,Z2232⟩,⟨Z2999,Z7073,Z2999,Z2999⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4572 u42 42) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u91 Z1590 91),Z5570,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u15 Z2411 15),Z6484,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3319,Z7239,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R Z7444 u94 94),(R u4 Z157 4)⟩,⟨Z1087,Z5084,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z5801,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2679 52),Z6801,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,Z7657,(R u68 Z371 68)⟩,⟨Z1212,Z5256,Z1212,Z1212⟩,⟨(R Z2051 u39 39),Z6054,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2859,Z6952,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z632 78),Z4296,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1418 u27 27),Z5388,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2278,Z6294,Z2278,Z2278⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩,⟨⟨Z873,Z4592,Z873,Z873⟩,⟨(R u1 Z1666 1),(R (R Z5670 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2456,(R Z6554 u94 94),Z2456,Z2456⟩,⟨Z3378,Z7274,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3483,Z7347,(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R Z4651 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1779,(R (R Z5754 u42 42) u106 106),Z1779,Z1779⟩,⟨(R u128 Z2490 128),Z6642,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3726,Z7475,(R u65 Z202 65)⟩,⟨(R Z1128 u94 94),(R (R Z5150 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1961,Z5834,Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z6884,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z4153,Z7719,Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5288,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z6996 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4474 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1470,Z5415,Z1470,Z1470⟩,⟨Z2332,Z6340,Z2332,Z2332⟩,⟨Z3183,Z7181,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,(R Z7401 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R (R Z5770 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6716,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3780,(R Z7525 u94 94),(R u78 Z262 78)⟩,⟨Z1161,Z5176,Z1161,Z1161⟩,⟨(R u103 Z2005 103),Z5869,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2758 53),Z6912,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4200,(R Z7763 u94 94),(R u4 Z554 4)⟩,⟨Z1334,Z5312,Z1334,Z1334⟩,⟨Z2210,Z6206,Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z7038,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4508,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5549 u42 42) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u78 Z2383 78),Z6426,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7206,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,Z7428,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z5059,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1877 53),(R (R Z5786 u42 42) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2660 u116 116),Z6782,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,Z7618,(R u4 Z340 4)⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨(R u103 Z2025 103),Z6014,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2817 53),Z6935,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4268,Z7833,(R u68 Z590 68)⟩,⟨(R u91 Z1385 91),(R (R Z5373 u42 42) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨(R u57 Z3010 57),Z7079,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4576 u42 42) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1638 96),Z5582,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2420 15),Z6510,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3331,Z7245,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R Z7448 u94 94),(R u68 Z162 68)⟩,⟨Z1098,Z5103,Z1098,Z1098⟩,⟨Z1928,Z5808,Z1928,Z1928⟩,⟨(R u52 Z2684 52),Z6825,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,Z7669,(R u68 Z379 68)⟩,⟨(R u96 Z1222 96),(R (R Z5270 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨(R u128 Z2894 128),Z6966,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z645,Z4307,Z645,Z645⟩,⟨(R u91 Z1422 91),Z5393,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2292 u106 106),Z6304,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3090 128),(R Z7132 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z887,Z4604,Z887,Z887⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6578,Z2463,Z2463⟩,⟨Z3413,Z7283,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7357 u94 94),(R u65 Z20 65)⟩,⟨Z956,Z4659,Z956,Z956⟩,⟨(R Z1790 u39 39),(R (R Z5758 u42 42) u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u128 Z2494 128),Z6658,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3733,Z7483,(R u65 Z212 65)⟩,⟨Z1135,(R (R Z5154 u42 42) u106 106),Z1135,Z1135⟩,⟨Z1965,(R Z5842 u114 114),Z1965,Z1965⟩,⟨(R u117 Z2745 117),Z6898,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4162,Z7727,(R u78 Z472 78)⟩,⟨Z1299,Z5296,Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z6158,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z7004,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4482,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1487,Z5524,Z1487,Z1487⟩,⟨Z2344,(R Z6362 u94 94),Z2344,Z2344⟩,⟨(R Z3232 u64 64),Z7188,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,Z7406,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4710,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R (R Z5774 u42 42) u106 106) u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2573 52),Z6725,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u78 Z274 78),Z3800,Z7534,(R u78 Z274 78)⟩,⟨Z1166,Z5183,Z1166,Z1166⟩,⟨(R u103 Z2010 103),Z5966,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2762 53),Z6920,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4218,Z7783,(R u4 Z561 4)⟩,⟨Z1338,Z5332,Z1338,Z1338⟩,⟨Z2216,Z6218,Z2216,Z2216⟩,⟨(R u57 Z2950 57),Z7044,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4560 u42 42) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1569 15),Z5556,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2394 78),Z6450,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7222,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3601,(R Z7434 u94 94),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z5071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1893 u39 39),(R Z5790 u114 114),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2665,Z6788,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z347 4),Z3859,Z7638,(R u4 Z347 4)⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z6034,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6939,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z611 15),Z4277,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1390 91),(R (R Z5377 u42 42) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z7089,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4581 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5586,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2435 103),Z6522,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3352,(R Z7254 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,Z7456,(R u68 Z166 68)⟩,⟨Z1103,Z5108,Z1103,Z1103⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨(R u53 Z2724 53),(R Z6839 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3882,Z7678,(R u1 Z395 1)⟩,⟨Z1231,(R (R Z5274 u42 42) u106 106),Z1231,Z1231⟩,⟨(R u103 Z2060 103),Z6090,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2901,Z6976,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z682 78),Z4376,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5402,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2296,(R Z6312 u94 94),Z2296,Z2296⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7142,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,Z4612,Z895,Z895⟩,⟨Z1718,(R Z5693 u114 114),Z1718,Z1718⟩,⟨Z2472,Z6584,Z2472,Z2472⟩,⟨Z3420,Z7296,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,Z7301,(R u1 Z7 1)⟩,⟨(R Z915 u114 114),Z4632,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1738 u42 42),Z5699,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2482,Z6606,Z2482,Z2482⟩⟩,⟨⟨(R u68 Z171 68),Z3691,Z7464,(R u68 Z171 68)⟩,⟨Z1118,(R (R Z5128 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1948,Z5822,Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z6858,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3926,(R Z7693 u94 94),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5281,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2067,Z6118,Z2067,Z2067⟩,⟨(R u57 Z2918 57),Z6985,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4391,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1433 96),(R Z5407 u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2319,Z6326,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7167,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,Z7367,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z4676 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1803 103),(R (R Z5763 u42 42) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2499 128),Z6676,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z225,Z3741,Z7507,Z225⟩,⟨Z1152,Z5163,Z1152,Z1152⟩,⟨Z1971,(R Z5854 u114 114),Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z6905,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4175,(R Z7745 u94 94),(R Z517 u27 27)⟩,⟨Z1313,(R Z5302 u114 114),Z1313,Z1313⟩,⟨(R Z2131 u106 106),Z6176,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z7017,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4494,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1499,(R (R Z5542 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2350,Z6386,Z2350,Z2350⟩,⟨(R u128 Z3243 128),Z7193,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3582,Z7417,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1018 u116 116),Z4718,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1851 68),(R (R Z5779 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2618 52),Z6756,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R Z304 u39 39),Z3823,Z7561,(R Z304 u39 39)⟩,⟨Z1175,Z5194,Z1175,Z1175⟩,⟨(R u103 Z2016 103),Z5986,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2788 117),Z6926,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4239,Z7797,(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),(R (R Z5353 u42 42) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2224,Z6236,Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z7070,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,(R (R (R Z4568 u42 42) u106 106) u114 114),Z758,Z758⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5564,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u15 Z2405 15),Z6474,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7232,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3621,Z7439,(R u4 Z153 4)⟩,⟨Z1070,Z5080,Z1070,Z1070⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5796 u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u52 Z2673 52),Z6798,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R Z7648 u94 94),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),Z5251,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2045,Z6044,Z2045,Z2045⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6947,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z618,(R Z4290 u114 114),Z618,Z618⟩,⟨Z1409,Z5382,Z1409,Z1409⟩,⟨(R Z2268 u42 42),Z6280,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3039 121),Z7112,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4586 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5667 u42 42) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2450 u79 79),(R Z6548 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3373,Z7266,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,Z7334,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z4642,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5706,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u128 Z2486 128),Z6630,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z175,Z3718,Z7470,Z175⟩,⟨Z1125,Z5137,Z1125,Z1125⟩,⟨Z1954,Z5830,Z1954,Z1954⟩,⟨(R u117 Z2738 117),Z6874,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4144,Z7707,(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5285,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z6134,Z2073,Z2073⟩,⟨(R u57 Z2926 57),Z6989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4408,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨Z2323,Z6334,Z2323,Z2323⟩,⟨(R Z3180 u64 64),(R Z7178 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z7398,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4683 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R (R Z5767 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6690,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3762,Z7516,(R Z250 u14 14)⟩,⟨Z1156,Z5169,Z1156,Z1156⟩,⟨Z1975,(R Z5860 u114 114),Z1975,Z1975⟩,⟨(R u53 Z2755 53),Z6909,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z546,Z4184,(R Z7756 u94 94),Z546⟩,⟨Z1328,Z5309,Z1328,Z1328⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z7027,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4502,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1518,(R (R Z5546 u42 42) u106 106),Z1518,Z1518⟩,⟨Z2376,(R Z6410 u94 94),Z2376,Z2376⟩,⟨(R u128 Z3292 128),Z7197,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3587,(R Z7424 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4724,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R (R Z5783 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z6774,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3830,Z7602,Z334⟩,⟨Z1179,Z5204,Z1179,Z1179⟩,⟨(R u103 Z2022 103),Z6002,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2807 53),Z6932,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4248,Z7818,(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),Z5358,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2233,Z6250,Z2233,Z2233⟩,⟨(R u57 Z3000 57),Z7076,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4573 u42 42) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u91 Z1592 91),(R Z5573 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2413,(R Z6494 u94 94),Z2413,Z2413⟩,⟨Z3321,Z7242,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R Z7445 u94 94),(R u4 Z158 4)⟩,⟨Z1088,Z5085,Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R Z5802 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u52 Z2680 52),Z6803,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,Z7660,(R u68 Z372 68)⟩,⟨(R u96 Z1213 96),Z5257,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2052 u39 39),Z6058,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u52 Z2878 52),Z6954,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u78 Z633 78),Z4298,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5389,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2289 u106 106),Z6298,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u52 Z3072 52),Z7124,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z875,Z4596,Z875,Z875⟩,⟨Z1680,(R (R Z5671 u42 42) u106 106),Z1680,Z1680⟩,⟨Z2458,(R Z6558 u94 94),Z2458,Z2458⟩,⟨Z3380,Z7275,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7348,(R u1 Z16 1)⟩,⟨(R u91 Z948 91),(R Z4652 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1787 u39 39),(R (R (R Z5755 u42 42) u106 106) u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2491,Z6644,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z206 65),Z3727,Z7476,(R u65 Z206 65)⟩,⟨Z1129,(R (R (R Z5151 u42 42) u106 106) u114 114),Z1129,Z1129⟩,⟨Z1962,Z5837,Z1962,Z1962⟩,⟨(R u117 Z2742 117),Z6886,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4154,Z7720,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),Z5289,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),(R Z6997 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4476 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1471,Z5416,Z1471,Z1471⟩,⟨Z2334,Z6350,Z2334,Z2334⟩,⟨(R u128 Z3196 128),Z7182,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z7402,(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4700,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5771 u42 42) u106 106),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6717,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3787,(R Z7526 u94 94),(R u78 Z263 78)⟩,⟨Z1162,Z5177,Z1162,Z1162⟩,⟨(R u103 Z2007 103),Z5954,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2759 53),Z6913,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4206,Z7773,(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),Z5328,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2211,Z6210,Z2211,Z2211⟩,⟨Z2946,Z7041,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4554 u42 42) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1553,(R (R Z5550 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u78 Z2384 78),Z6430,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7210,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,Z7429,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z5061,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R (R Z5787 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u116 116),(R Z6783 u94 94),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3840,Z7623,(R u4 Z341 4)⟩,⟨Z1186,Z5223,Z1186,Z1186⟩,⟨(R u103 Z2026 103),Z6018,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2819 53),(R Z6936 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4273 u42 42) u106 106),Z7834,(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),(R (R Z5374 u42 42) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z7083,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z811,(R (R Z4578 u42 42) u106 106),Z811,Z811⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5583,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2428,Z6512,Z2428,Z2428⟩,⟨Z3337,(R Z7248 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,(R Z7449 u94 94),(R u68 Z163 68)⟩,⟨Z1099,(R (R Z5105 u42 42) u106 106),Z1099,Z1099⟩,⟨Z1929,Z5809,Z1929,Z1929⟩,⟨(R u52 Z2689 52),Z6826,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z387,Z3879,Z7673,Z387⟩,⟨(R u96 Z1223 96),(R (R (R Z5271 u42 42) u106 106) u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2057 103),Z6078,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2895,Z6971,Z2895,Z2895⟩⟩,⟨⟨(R Z651 u79 79),Z4310,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1423 91),Z5395,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2293,Z6306,Z2293,Z2293⟩,⟨(R u128 Z3097 128),(R Z7133 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z888,Z4606,Z888,Z888⟩,⟨(R u65 Z1700 65),Z5689,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2465,Z6580,Z2465,Z2465⟩,⟨Z3415,Z7284,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7359 u94 94),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),Z4660,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1796 103),(R (R Z5759 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2495,Z6660,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7496,(R u65 Z213 65)⟩,⟨Z1137,(R (R Z5155 u42 42) u106 106),Z1137,Z1137⟩,⟨Z1966,Z5843,Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z6901,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4167 u114 114),(R Z7734 u94 94),(R u78 Z478 78)⟩,⟨Z1300,Z5297,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z6160,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7005,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4484,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1495 u94 94),Z5525,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z6370,Z2345,Z2345⟩,⟨(R Z3233 u64 64),Z7189,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7407,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4713,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R (R (R Z5775 u42 42) u106 106) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u52 Z2574 52),Z6728,(R u52 Z2574 52),(R u52 Z2574 52)⟩⟩,⟨⟨Z277,Z3801,Z7536,Z277⟩,⟨Z1167,Z5184,Z1167,Z1167⟩,⟨(R u103 Z2011 103),Z5970,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2763 53),Z6921,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4224,Z7784,(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),Z5333,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2219,Z6220,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7047,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4562 u42 42) u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1573 15),Z5557,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2395 u106 106),(R Z6454 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7224,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3602,Z7435,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z5074,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5792,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u52 Z2667 52),Z6789,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,Z7639,(R u4 Z351 4)⟩,⟨Z1198,Z5232,Z1198,Z1198⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6940,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z612 15),Z4282,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1391 91),(R (R Z5378 u42 42) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2248,Z6273,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7091,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4582 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1649 96),(R (R Z5663 u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u103 Z2438 103),Z6524,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3353,Z7259,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3661,Z7457,(R u68 Z167 68)⟩,⟨Z1105,Z5111,Z1105,Z1105⟩,⟨Z1939,Z5816,Z1939,Z1939⟩,⟨(R u53 Z2725 53),(R Z6843 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3883,Z7679,(R u1 Z396 1)⟩,⟨Z1235,(R (R Z5275 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u103 Z2061 103),Z6092,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u128 Z2905 128),Z6977,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4382 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5403 u114 114),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2299,Z6314,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7146,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z901,Z4614,Z901,Z901⟩,⟨Z1724,(R Z5694 u114 114),Z1724,Z1724⟩,⟨(R Z2475 u64 64),Z6588,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3422,(R Z7297 u94 94),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7302,(R u1 Z8 1)⟩,⟨(R Z916 u114 114),Z4634,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1739,Z5701,Z1739,Z1739⟩,⟨(R u128 Z2483 128),Z6610,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3692,Z7465,(R u68 Z172 68)⟩,⟨Z1121,Z5130,Z1121,Z1121⟩,⟨Z1949,(R Z5826 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z6860,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4122,(R Z7694 u94 94),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5282,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2068,Z6122,Z2068,Z2068⟩,⟨(R u57 Z2920 57),Z6986,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4404,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1435,Z5408,Z1435,Z1435⟩,⟨Z2320,Z6328,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7173,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,Z7385,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z4678 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R (R Z5764 u42 42) u106 106),Z1805,Z1805⟩,⟨(R u128 Z2500 128),Z6677,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z228,Z3756,Z7509,Z228⟩,⟨Z1153,Z5164,Z1153,Z1153⟩,⟨Z1972,(R Z5855 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z6906,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4176,(R Z7751 u94 94),(R u91 Z529 91)⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z7022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4496,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1505,(R (R Z5543 u42 42) u106 106),Z1505,Z1505⟩,⟨Z2351,Z6390,Z2351,Z2351⟩,⟨(R u128 Z3245 128),Z7194,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z88,Z3583,Z7418,Z88⟩,⟨Z1023,Z4719,Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R (R Z5780 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2620 52),Z6758,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u103 Z317 103),Z3826,Z7567,(R u103 Z317 103)⟩,⟨Z1176,(R (R Z5198 u42 42) u106 106),Z1176,Z1176⟩,⟨(R u103 Z2018 103),(R Z5990 u94 94),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2789 117),Z6927,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4240,Z7805,(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),Z5355,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2226,Z6238,Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z7071,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4569 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5565,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2407,Z6478,Z2407,Z2407⟩,⟨(R u128 Z3311 128),Z7234,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,Z7440,(R u4 Z154 4)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5798,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u52 Z2677 52),Z6799,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R Z7649 u94 94),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),(R Z5252 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,Z6046,Z2046,Z2046⟩,⟨(R u117 Z2847 117),(R Z6949 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z619,(R Z4291 u114 114),Z619,Z619⟩,⟨(R (R Z1415 u27 27) u32 32),Z5383,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2274,Z6282,Z2274,Z2274⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7114,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z859,(R (R Z4587 u42 42) u106 106),Z859,Z859⟩,⟨Z1659,(R (R Z5668 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2454,(R Z6550 u94 94),Z2454,Z2454⟩,⟨Z3375,Z7268,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3473,Z7338,(R u1 Z13 1)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨(R (R Z1764 u106 106) u114 114),Z5707,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u128 Z2488 128),Z6634,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3719,Z7471,(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),(R (R Z5148 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,Z5832,Z1957,Z1957⟩,⟨(R u117 Z2739 117),Z6875,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4150 u42 42) u106 106),Z7708,(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5286 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2076,Z6138,Z2076,Z2076⟩,⟨(R u57 Z2927 57),(R Z6992 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4414,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1450,Z5412,Z1450,Z1450⟩,⟨Z2325,Z6336,Z2325,Z2325⟩,⟨(R Z3181 u64 64),Z7179,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z7399,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4684 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5768 u42 42) u106 106) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6692,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3763,Z7518,Z251⟩,⟨Z1158,Z5170,Z1158,Z1158⟩,⟨Z1976,Z5864,Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z6910,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4186,(R Z7759 u94 94),(R u4 Z548 4)⟩,⟨Z1329,Z5310,Z1329,Z1329⟩,⟨Z2206,(R Z6194 u94 94),Z2206,Z2206⟩,⟨(R u121 Z2943 121),Z7028,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4504,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5547 u42 42) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2378 78),Z6418,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7198,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,Z7425,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z4725,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1865 u116 116),(R (R Z5784 u42 42) u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2658,Z6779,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z335 4),Z3833,Z7607,(R u4 Z335 4)⟩,⟨Z1180,Z5205,Z1180,Z1180⟩,⟨(R u103 Z2023 103),Z6006,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4258,Z7824,(R u68 Z587 68)⟩,⟨(R u91 Z1381 91),Z5361,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2236,(R Z6254 u94 94),Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z7077,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4574 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u91 Z1597 91),(R Z5574 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u15 Z2414 15),Z6502,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3323,Z7243,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,(R Z7446 u94 94),(R u68 Z160 68)⟩,⟨Z1090,Z5086,Z1090,Z1090⟩,⟨Z1924,(R Z5804 u114 114),Z1924,Z1924⟩,⟨(R u52 Z2681 52),Z6820,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,Z7661,(R u68 Z373 68)⟩,⟨(R u96 Z1217 96),(R (R Z5268 u42 42) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2054 u39 39),(R Z6062 u94 94),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2883 u64 64),Z6956,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4300,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),Z5390,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z6301,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),(R Z7128 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z882,(R Z4600 u114 114),Z882,Z882⟩,⟨(R u65 Z1689 65),Z5675,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z6560 u94 94),Z2459,Z2459⟩,⟨Z3382,Z7279,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R Z7353 u94 94),(R u1 Z17 1)⟩,⟨(R u91 Z952 91),Z4655,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1788 u39 39),(R (R Z5756 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z2492 128),Z6654,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7479,(R u65 Z207 65)⟩,⟨Z1132,(R (R Z5152 u42 42) u106 106),Z1132,Z1132⟩,⟨Z1963,(R Z5838 u114 114),Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z6892,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4158,Z7723,(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6150,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z6998 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4478,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1472,Z5417,Z1472,Z1472⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,⟨(R Z3209 u94 94),Z7184,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,Z7403,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4703,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u4 Z1831 4),(R (R Z5772 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6719,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3789,(R Z7527 u94 94),(R u78 Z268 78)⟩,⟨Z1163,(R Z5179 u114 114),Z1163,Z1163⟩,⟨(R u103 Z2008 103),Z5958,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2760 53),Z6914,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4214 u42 42) u106 106),Z7779,(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),(R (R Z5330 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,⟨(R u57 Z2947 57),Z7042,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4556 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),Z5551,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u78 Z2389 78),Z6434,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3302 128),Z7211,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z7430,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5063 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R (R Z5788 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2662 u116 116),Z6785,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,Z7624,(R u4 Z345 4)⟩,⟨Z1189,(R (R Z5225 u42 42) u106 106),Z1189,Z1189⟩,⟨(R u103 Z2027 103),Z6020,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2821 53),Z6937,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z595,(R (R Z4274 u42 42) u106 106),Z7837,Z595⟩,⟨(R u91 Z1388 91),(R (R Z5375 u42 42) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2240,Z6266,Z2240,Z2240⟩,⟨(R u57 Z3013 57),Z7086,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4579 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1640 96),Z5584,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2429 103),Z6514,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3341,(R Z7251 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,(R Z7450 u94 94),(R u68 Z164 68)⟩,⟨Z1100,Z5106,Z1100,Z1100⟩,⟨Z1931,Z5811,Z1931,Z1931⟩,⟨(R u52 Z2690 52),Z6831,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3880,Z7674,(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),(R (R Z5272 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2058 103),Z6082,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2899 128),(R Z6972 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4311,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1424 91),Z5396,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2294 u106 106),Z6308,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3102 u116 116),(R Z7134 u94 94),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z890,Z4607,Z890,Z890⟩,⟨Z1706,Z5691,Z1706,Z1706⟩,⟨Z2467,Z6581,Z2467,Z2467⟩,⟨Z3417,Z7287,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7364,(R u65 Z22 65)⟩,⟨(R u91 Z961 91),Z4666,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1797 103),(R (R Z5760 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2496 128),Z6662,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3737,Z7501,(R u65 Z214 65)⟩,⟨Z1146,(R (R Z5156 u42 42) u106 106),Z1146,Z1146⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6902,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4171,(R Z7735 u94 94),(R Z490 u106 106)⟩,⟨Z1302,(R Z5298 u114 114),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z6170,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7006,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4486,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1496 u94 94),(R Z5526 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2346,Z6374,Z2346,Z2346⟩,⟨(R Z3234 u64 64),Z7190,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,Z7408,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z4714,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R (R Z5776 u42 42) u106 106) u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2576 52),Z6749,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z281,Z3803,Z7553,Z281⟩,⟨Z1169,Z5185,Z1169,Z1169⟩,⟨(R u103 Z2012 103),Z5974,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2782 117),Z6923,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4226,Z7787,(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),(R Z5334 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2220,Z6222,Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z7048,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4563 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5558,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨(R u128 Z3307 128),Z7227,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3603,Z7436,(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),Z5076,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5793,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2668 52),Z6790,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,Z7640,(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z5233,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2041,Z6038,Z2041,Z2041⟩,⟨(R u117 Z2843 117),Z6941,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z613 15),Z4283,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u91 Z1392 91),(R (R Z5379 u42 42) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2249,Z6274,Z2249,Z2249⟩,⟨(R u121 Z3036 121),Z7107,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4583 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5664 u42 42) u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2439,(R Z6538 u94 94),Z2439,Z2439⟩,⟨Z3355,Z7260,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3675,Z7458,(R u68 Z168 68)⟩,⟨Z1108,Z5112,Z1108,Z1108⟩,⟨Z1942,(R Z5817 u114 114),Z1942,Z1942⟩,⟨(R u53 Z2728 53),(R Z6845 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,Z7682,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5276 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2062 103),Z6102,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2908 u116 116),Z6978,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4384 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u91 Z1429 91),(R Z5404 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2308,Z6316,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7159,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z911,Z4622,Z911,Z911⟩,⟨(R Z1734 u42 42),(R Z5695 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2477 u64 64),Z6590,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3424,Z7298,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35576 ok35576)
