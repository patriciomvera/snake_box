import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s37535 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16980549813) (lf 8117396131735627300876) (lf 90119)) (node (lf 123156108083344) (lf 8053293063) (lf 7231970450385677025328) (lf 123156108083344)) (node (lf 9224227824150619963546) (lf 1080958476622889004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108003719927611542) (lf 9372081021903331885156) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1646761) (lf 8523751521) (lf 7305766415188206534670) (lf 1646761)) (node (lf 11879653543) (lf 981897977524863054) (lf 11879653543) (lf 11879653543)) (node (lf 4228259873) (lf 9371954894725486215220) (lf 4228259873) (lf 4228259873)) (node (lf 6376087639) (lf 1022424877485293588) (lf 6376087639) (lf 6376087639))) (node (node (lf 1812127763) (lf 3391789) (lf 8117261029244364079126) (lf 1812127763)) (node (lf 105015240155279) (lf 1035922479140667420) (lf 105015240155279) (lf 105015240155279)) (node (lf 1908937) (lf 9371927876426256826426) (lf 1908937) (lf 1908937)) (node (lf 1908841) (lf 1022421580024102948) (lf 1908841) (lf 1908841))) (node (node (lf 102264984453258) (lf 3342685) (lf 882790195668746266) (lf 102264984453258)) (node (lf 9002857885867424759972) (lf 1135030259721961500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101173905) (lf 1035941172046774350) (lf 15101173905) (lf 15101173905)) (node (lf 1957999) (lf 1022438076188426328) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1204363) (lf 17114783959) (lf 8560280119092047478796) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1144008872278605868) (lf 891813887597920312) (lf 88255274378863047984037892)) (node (lf 8389107757) (lf 918829989548884014) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139))) (node (node (lf 1155085) (lf 3260675) (lf 6789095454835348815892) (lf 1155085)) (node (lf 12550774955) (lf 1144031962157006934) (lf 12550774955) (lf 12550774955)) (node (lf 13356277955) (lf 8855274924974350483510) (lf 13356277955) (lf 13356277955)) (node (lf 6510321697) (lf 1022425977131155478) (lf 6510321697) (lf 6510321697))) (node (node (lf 10182836931263069331460) (lf 3506487) (lf 7969786155846221561878) (lf 10182836931263069331460)) (node (lf 7583703087) (lf 98964099989532) (lf 7583703087) (lf 7583703087)) (node (lf 8043708269824413548682) (lf 9372080998813587701818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992019110461608) (lf 1044959919260631078) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 18143888187405) (lf 3391851) (lf 747685505382268960) (lf 18143888187405)) (node (lf 105015777091751) (lf 8043564137036567134252) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 9298167937122211463254) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 6493920523659648335884) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 122887) (lf 2072827) (lf 8117243010447808053262) (lf 122887)) (node (lf 56628003282983) (lf 1080962875541815348) (lf 1044943972181196870) (lf 56628003282983)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 68725987057755) (lf 137998105296908) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 5301739535) (lf 3326221) (lf 6936723450620822208532) (lf 5301739535)) (node (lf 90673421238059478307602444) (lf 1144037459715145824) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15369609413) (lf 8855446061760190873654) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1022421579353014298) (lf 1876069) (lf 1876069))) (node (node (lf 963870385950048390) (lf 3293509) (lf 990874387702579222) (lf 963870385950048390)) (node (lf 3691421747) (lf 1008918473160097820) (lf 3691421747) (lf 3691421747)) (node (lf 14832738445) (lf 1008918474770874444) (lf 14832738445) (lf 14832738445)) (node (lf 1941675) (lf 1022435875017654328) (lf 1941675) (lf 1941675))) (node (node (lf 6375612443) (lf 3375485) (lf 8560136014899087638560) (lf 6375612443)) (node (lf 9076653869361651826838) (lf 8264979109117012951084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564237461) (lf 9298167939321234718810) (lf 14564237461) (lf 14564237461)) (node (lf 958547) (lf 5903651734897633214476) (lf 958547) (lf 958547)))) (node (node (node (lf 598041) (lf 2089087) (lf 7969714093854136991758) (lf 598041)) (node (lf 8486285992611741450374) (lf 1008908580038639674) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 139103053766861) (lf 1022425976594284558) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 2214731789) (lf 3522845) (lf 8117423157731438084116) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 131949449314311) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466157489704943750) (lf 8855355991966666555450) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1130506871300915232) (lf 1892455) (lf 1892455))) (node (node (lf 10805780629) (lf 3539279) (lf 6789194537325686030362) (lf 10805780629)) (node (lf 33538661720085) (lf 981902372551442460) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714439) (lf 963883578008715342) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 1044959920737026108) (lf 7315693645) (lf 7315693645))) (node (node (lf 6375858191) (lf 100064618266652) (lf 855774095462613028) (lf 6375858191)) (node (lf 101716906541208) (lf 8855419034664868462636) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641372183) (lf 9298194964217533874272) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8560009903114404757516) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 155659) (lf 2023543) (lf 7969840193544191967244) (lf 155659)) (node (lf 123156108083344) (lf 139646903238684) (lf 846773493277622320) (lf 123156108083344)) (node (lf 4094124085) (lf 1144008871808794668) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210438467608) (lf 1135033558257041510) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1812045835) (lf 8389599329) (lf 891790797853736974) (lf 1812045835)) (node (lf 12416524453) (lf 113258758340686) (lf 12416524453) (lf 12416524453)) (node (lf 4094107681) (lf 9371972909123995729972) (lf 4094107681) (lf 4094107681)) (node (lf 69825364418639) (lf 1044959918052671508) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14161191059) (lf 3408175) (lf 6789122477532624715798) (lf 14161191059)) (node (lf 105015105904783) (lf 1144008871808172060) (lf 105015105904783) (lf 105015105904783)) (node (lf 5167996995) (lf 9298167921729048674362) (lf 5167996995) (lf 5167996995)) (node (lf 57731273498665) (lf 1022438072698765348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 981886983751221386) (lf 3457381) (lf 972862188216320026) (lf 981886983751221386)) (node (lf 9002857885867424645268) (lf 125352379449372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080987069697327304) (lf 1135020364117508174) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 7584210991) (lf 138003474006108) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1597587) (lf 16577650871) (lf 6789068429939049660430) (lf 1597587)) (node (lf 125906229436579) (lf 1008901982968873006) (lf 855787289602146364) (lf 125906229436579)) (node (lf 68723570810909) (lf 9298122879135705120814) (lf 68723570810909) (lf 68723570810909)) (node (lf 104576584825608357357895706) (lf 1022408384273760268) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 8117261028144852451348) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 119855828107354) (lf 12550758563) (lf 12550758563)) (node (lf 14161600707) (lf 8855355989767643299894) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 137998776385558) (lf 15101304993) (lf 15101304993))) (node (node (lf 810731505810817156) (lf 3391803) (lf 8117396137233185439766) (lf 810731505810817156)) (node (lf 132503030849709) (lf 1008906378532012060) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249124504285601153036) (lf 9298086866831360507980) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080992018976014504) (lf 1130506872374657072) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 51129505521677) (lf 3285391) (lf 8117360113933724549152) (lf 51129505521677)) (node (lf 135802102669479) (lf 9371729710346070769708) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 9371972927815693402198) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 7969660049559096819724) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1171591) (lf 2072701) (lf 6493947546356924235790) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 1144013270325116980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341883) (lf 9372080992216517935150) (lf 8523341883) (lf 8523341883)) (node (lf 68725718605853) (lf 1022401787338113038) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 96216999387275) (lf 3227925) (lf 8117360107336654782484) (lf 96216999387275)) (node (lf 95119232770189) (lf 125352379449349) (lf 95119232770189) (lf 95119232770189)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 1022435873004388378) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3825410071) (lf 3227975) (lf 6789122479731647971354) (lf 3825410071)) (node (lf 12550840499) (lf 112158239719452) (lf 12550840499) (lf 12550840499)) (node (lf 130305886822541) (lf 1026932873280389196) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 855787289937690684) (lf 1958059) (lf 1958059))) (node (node (lf 4228128783) (lf 3506557) (lf 8560145022098342395936) (lf 4228128783)) (node (lf 66524279136309) (lf 9371783753541599313964) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443482261) (lf 1080983765390327898) (lf 16443482261) (lf 16443482261)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091)))) (node (node (node (lf 1253511) (lf 140204511772910) (lf 6789149494732342476814) (lf 1253511)) (node (lf 1384489) (lf 1144016568860000314) (lf 1384489) (lf 1384489)) (node (lf 140200551833775) (lf 8855364995867386429492) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353229) (lf 137998239514638) (lf 16980353229) (lf 16980353229))) (node (node (lf 10805715087) (lf 3522847) (lf 891794096388620308) (lf 10805715087)) (node (lf 1433647) (lf 1144046255808168048) (lf 1433647) (lf 1433647)) (node (lf 7047028807) (lf 9298086856935755857978) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 1022425977802244128) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14563942553) (lf 3490135) (lf 792718203121172506) (lf 14563942553)) (node (lf 101716973740181) (lf 1135024762163740700) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405532684431) (lf 8412697195586731589710) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315497005) (lf 124807321206846) (lf 7315497005) (lf 7315497005))) (node (node (lf 10551960982613844475918) (lf 119855693643804) (lf 7231952430489609371686) (lf 10551960982613844475918)) (node (lf 94905178124558541550600218) (lf 8486511174787770613804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038389123694614) (lf 9372026976508780085344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 738667311011233804) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 548899) (lf 8121147447) (lf 8117423153333391573004) (lf 548899)) (node (lf 12013838499) (lf 837764097616855084) (lf 891809489551409200) (lf 12013838499)) (node (lf 33539064504349) (lf 819750797746552878) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272279) (lf 1144046255204139120) (lf 15101272279) (lf 15101272279))) (node (node (lf 11476770955) (lf 1024097) (lf 5682272796012252938260) (lf 11476770955)) (node (lf 15637881001) (lf 1144027564110495822) (lf 15637881001) (lf 15637881001)) (node (lf 499745) (lf 9371981916323250487348) (lf 499745) (lf 499745)) (node (lf 1843297) (lf 1022408384944848918) (lf 1843297) (lf 1843297))) (node (node (lf 12013756563) (lf 3522863) (lf 7969714098252183502870) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 1080959575597105180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980291) (lf 8855473085556978401338) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 1022418281623388198) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 33537319477275) (lf 3457383) (lf 6125057710773940551712) (lf 33537319477275)) (node (lf 31339772698647) (lf 1135033558256893980) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080987069697294480) (lf 8855419057754612645974) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8523735119) (lf 5534662810227242549260) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 172037) (lf 8121032761) (lf 5682272792713718054926) (lf 172037)) (node (lf 125906229502117) (lf 1135002772669693998) (lf 990895278423507004) (lf 125906229502117)) (node (lf 139100906021037) (lf 8855446057362144362542) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733373595) (lf 1022420478901846028) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 112711552835723) (lf 3227913) (lf 6493974571253223391252) (lf 112711552835723)) (node (lf 33538393350181) (lf 1026943867054456837) (lf 33538393350181) (lf 33538393350181)) (node (lf 55530505183301) (lf 927841586850152502) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 1130491477735243802) (lf 827491) (lf 827491))) (node (node (lf 100615582834835) (lf 3522875) (lf 8117414151631694954518) (lf 100615582834835)) (node (lf 132503030833297) (lf 1144014369366392860) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758980237) (lf 9298122895628379537484) (lf 13758980237) (lf 13758980237)) (node (lf 811083) (lf 1022435874480783408) (lf 811083) (lf 811083))) (node (node (lf 51131384569877) (lf 3424627) (lf 7231952427191074488352) (lf 51131384569877)) (node (lf 105015642742935) (lf 9371756731943835041836) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352197) (lf 9298239994716249522262) (lf 14564352197) (lf 14564352197)) (node (lf 16175194345) (lf 5682272791614206427148) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 57349) (lf 114852565098911132447113276) (lf 7231817309306648477710) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1008906381015384118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1040447) (lf 8264961099116549947444) (lf 1040447) (lf 1040447)) (node (lf 68725718491165) (lf 1022407284896333838) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 927820697673220230) (lf 3162391) (lf 7010591491709087449108) (lf 927820697673220230)) (node (lf 103915728511117) (lf 1080990363332509798) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768159698950) (lf 1035927977907241014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134705812644005) (lf 137999044821018) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5972893717) (lf 3391821) (lf 7969714100451206758426) (lf 5972893717)) (node (lf 12282388643) (lf 981897974504865820) (lf 12282388643) (lf 12282388643)) (node (lf 52232104534031) (lf 9298239989218691383372) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056363) (lf 972880880249536572) (lf 2056363) (lf 2056363))) (node (node (lf 4228079639) (lf 3473791) (lf 990879885260718112) (lf 4228079639)) (node (lf 94300641405253634983526424) (lf 9371864818334892130348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098999269854691476) (lf 1144034160576233562) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023669) (lf 8559982881516640485388) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1253509) (lf 1148555360443678910) (lf 792711606051405838) (lf 1253509)) (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 139650796044462) (lf 963869284357554228) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338139) (lf 1022405086275698708) (lf 6510338139) (lf 6510338139))) (node (node (lf 11879456909) (lf 3309861) (lf 5903651740395191353366) (lf 11879456909)) (node (lf 91277957943850287122169894) (lf 139647037456504) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512069) (lf 8855401027962940342330) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 124805307940896) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6107144219) (lf 3293529) (lf 828747000140202010) (lf 6107144219)) (node (lf 103916265447589) (lf 1080983764853276700) (lf 103916265447589) (lf 103916265447589)) (node (lf 13893214353) (lf 9371927887421373104206) (lf 13893214353) (lf 13893214353)) (node (lf 16175177901) (lf 1022435875822960708) (lf 16175177901) (lf 16175177901))) (node (node (lf 6509830173) (lf 125353386082332) (lf 855775194974240806) (lf 6509830173)) (node (lf 105016045559979) (lf 9371954890327439704108) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804250415255) (lf 1035953266674679908) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389599349) (lf 7010555458514021908492) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1335429) (lf 7986798679) (lf 891789698342109196) (lf 1335429)) (node (lf 1351717) (lf 1080958477495304236) (lf 7010609525898806263864) (lf 1351717)) (node (lf 4094074925) (lf 837765196256067630) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509721) (lf 1022395190134030348) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624270987) (lf 925793) (lf 8117243013746342936596) (lf 13624270987)) (node (lf 3959791659) (lf 1035945571099918422) (lf 3959791659) (lf 3959791659)) (node (lf 401441) (lf 1135006070466347060) (lf 401441) (lf 401441)) (node (lf 53332690018337) (lf 1022420479572934678) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 29139004465171) (lf 3522869) (lf 738672808569372694) (lf 29139004465171)) (node (lf 1450033) (lf 819754091852234780) (lf 1450033) (lf 1450033)) (node (lf 14698537163) (lf 9298239979323086733370) (lf 14698537163) (lf 14698537163)) (node (lf 108807751488355205353373736) (lf 1022424878693253158) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 51129237069845) (lf 3211625) (lf 8117306070738196004896) (lf 51129237069845)) (node (lf 93696104730989123407757334) (lf 1144046255204073500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151171) (lf 8412724221582542372950) (lf 5839151171) (lf 5839151171)) (node (lf 17114734831) (lf 8117206980551277395980) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1220741) (lf 1024123) (lf 6936651389728249266190) (lf 1220741)) (node (lf 8412526040113556504708) (lf 837768495663366196) (lf 891817186132803646) (lf 8412526040113556504708)) (node (lf 138551150198964) (lf 1026916380605972526) (lf 138551150198964) (lf 138551150198964)) (node (lf 9224362949183415074970) (lf 1022435872064864268) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 918828891447050372) (lf 3178765) (lf 7969714097152671875092) (lf 918828891447050372)) (node (lf 59926403915789) (lf 123154362990688) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940561512800755716) (lf 9298122883533751631926) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876195) (lf 1022418280818081818) (lf 1876195) (lf 1876195))) (node (node (lf 819738705199775878) (lf 3424579) (lf 8560145016600784257046) (lf 819738705199775878)) (node (lf 1080961229026328720) (lf 102262634922012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832738501) (lf 981896877006602316) (lf 14832738501) (lf 14832738501)) (node (lf 1958125) (lf 846777891659677752) (lf 1958125) (lf 1958125))) (node (node (lf 85837127663781805736280076) (lf 3375481) (lf 7010609512704666730528) (lf 85837127663781805736280076)) (node (lf 7010591510958326464662) (lf 9297978762848117375020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832836805) (lf 9372081014206750490710) (lf 14832836805) (lf 14832836805)) (node (lf 132507057856689) (lf 6936651388628737638412) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 204817) (lf 1139548161054703804) (lf 6789122473134578204686) (lf 204817)) (node (lf 100617059360931) (lf 1144014369836744758) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 7600896326860307644468) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890977997) (lf 846754801915494414) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1187857) (lf 3162395) (lf 7969840197942238478356) (lf 1187857)) (node (lf 130304812884133) (lf 1144040758115811430) (lf 130304812884133) (lf 130304812884133)) (node (lf 7896134315035445444742) (lf 9372026953419035902006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 1022413883174158368) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10268893333) (lf 3408207) (lf 8117306067439661121562) (lf 10268893333)) (node (lf 1482805) (lf 1080977167783411740) (lf 1482805) (lf 1482805)) (node (lf 12322920488879339913230) (lf 9372081008709192351820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584194661) (lf 1130524465366270012) (lf 7584194661) (lf 7584194661))) (node (node (lf 6375858203) (lf 95666437472284) (lf 6789194542823244169252) (lf 6375858203)) (node (lf 101717040857256) (lf 8855401020266358947884) (lf 101717040857256) (lf 101717040857256)) (node (lf 1761367) (lf 1026943868396666976) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 7010483400919983849484) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1384593) (lf 1040509) (lf 828740403070435342) (lf 1384593)) (node (lf 3825606697) (lf 1135019265344110668) (lf 3825606697) (lf 3825606697)) (node (lf 516157) (lf 8412724202890844700724) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 1022418280415428628) (lf 6510338127) (lf 6510338127))) (node (node (lf 1450129) (lf 3227943) (lf 7010456384819777716246) (lf 1450129)) (node (lf 105015240155307) (lf 837764092583575580) (lf 105015240155307) (lf 105015240155307)) (node (lf 1646789) (lf 8412697184591615311930) (lf 1646789) (lf 1646789)) (node (lf 9076870068535266394310) (lf 1022413883442593828) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6107389979) (lf 3440987) (lf 8560136011600552755226) (lf 6107389979)) (node (lf 134702591025317) (lf 1026943867054456860) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174932113) (lf 9371954909019137376334) (lf 16174932113) (lf 16174932113)) (node (lf 16980484301) (lf 1022435875957178438) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214830105) (lf 131948911755271) (lf 7231952435987167510576) (lf 2214830105)) (node (lf 105015911276699) (lf 9371972904725949218860) (lf 105015911276699) (lf 105015911276699)) (node (lf 972895731106496662) (lf 9298240002412830916708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566517) (lf 6936804511016068513804) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 155655) (lf 2007269) (lf 828739303558807564) (lf 155655)) (node (lf 15033704600) (lf 9060679708) (lf 7305757426680649449520) (lf 15033704600)) (node (lf 9224218816401005428890) (lf 9298239971626505338924) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 1080990362460094566) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767374980) (lf 1040497) (lf 7969849201842958352398) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 1008919575154917454) (lf 12416524455) (lf 12416524455)) (node (lf 516145) (lf 8486529193584326639668) (lf 516145) (lf 516145)) (node (lf 69825364451407) (lf 1022425976996937748) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10134659219) (lf 3457325) (lf 693636812295585814) (lf 10134659219)) (node (lf 131404458762415) (lf 1080958476085461020) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638143177) (lf 8486511182484352008250) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 1022424878559035428) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 119857170497674) (lf 3318163) (lf 8117459189826991996954) (lf 119857170497674)) (node (lf 9002857885867424759956) (lf 1144037459110920220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174915729) (lf 1080977168320561230) (lf 16174915729) (lf 16174915729)) (node (lf 7584211047) (lf 124809066037336) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1335435) (lf 17114783927) (lf 5534689832924518449166) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 837765197128482862) (lf 972878680890736696) (lf 88255274414891845003001860)) (node (lf 8389107741) (lf 927837188803641390) (lf 8389107741) (lf 8389107741)) (node (lf 52233044189211) (lf 1022405085738827788) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 24740957921293) (lf 3293443) (lf 6936669407425293664276) (lf 24740957921293)) (node (lf 11611234443) (lf 1008926172358901850) (lf 11611234443) (lf 11611234443)) (node (lf 13624713411) (lf 837769594302578742) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 1022435872735952918) (lf 6510288929) (lf 6510288929))) (node (node (lf 99516071190675) (lf 3522871) (lf 792716004097916950) (lf 99516071190675)) (node (lf 7583703085) (lf 1135006070465789980) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 7896134317226884448332) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1022418282294476848) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 33537319477269) (lf 3457387) (lf 6789194540624220913696) (lf 33537319477269)) (node (lf 105015777091735) (lf 8264925065921484406828) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 9371954913417183887446) (lf 1728659) (lf 1728659)) (node (lf 16040911023) (lf 6789068428839538032652) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 188423) (lf 2089211) (lf 675618015739559950) (lf 188423)) (node (lf 56628540153895) (lf 98964972961844) (lf 990910671586295896) (lf 56628540153895)) (node (lf 4228341815) (lf 9372026949020989390894) (lf 4228341815) (lf 4228341815)) (node (lf 53332555816989) (lf 1044959917515800588) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 3154239499) (lf 3162383) (lf 6789194534027151147028) (lf 3154239499)) (node (lf 103915728511147) (lf 1035953267547095140) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412634141899923931268) (lf 1008906380142968886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 1130507970409906202) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1253401) (lf 3342661) (lf 1044917583902130198) (lf 1253401)) (node (lf 3959857203) (lf 1026932871938015260) (lf 3959857203) (lf 3959857203)) (node (lf 15906480269) (lf 9298167931624653324364) (lf 15906480269) (lf 15906480269)) (node (lf 1958115) (lf 1022438074040942648) (lf 1958115) (lf 1958115))) (node (node (lf 2214780943) (lf 3416479) (lf 7305766425083811184672) (lf 2214780943)) (node (lf 9076653868811560468630) (lf 8855274919476792344620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443449493) (lf 9371954915616207143002) (lf 16443449493) (lf 16443449493)) (node (lf 958515) (lf 6493947545257412608012) (lf 958515) (lf 958515)))) (node (node (node (lf 598057) (lf 8523604031) (lf 8117288046444081840142) (lf 598057)) (node (lf 8486322021408760414342) (lf 1026922978548154426) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309487) (lf 9371783757939645825076) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 1022435872199081998) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473613) (lf 3408159) (lf 855765299369590804) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 131950456012912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 918836586618650682) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1022421579755667488) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12416393365) (lf 3408215) (lf 6936768489915630878746) (lf 12416393365)) (node (lf 93091568025198314593337380) (lf 1008923970718318620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893165199) (lf 9298122896727891165262) (lf 13893165199) (lf 13893165199)) (node (lf 7315693613) (lf 1022424880303865918) (lf 7315693613) (lf 7315693613))) (node (node (lf 10551816850932691550222) (lf 102263507337244) (lf 891802892481642532) (lf 10551816850932691550222)) (node (lf 1531963) (lf 981879284820557868) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 9371981940512506298464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 6789140486433576091660) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 286731) (lf 8523817079) (lf 8117414146134136815628) (lf 286731)) (node (lf 2617548835) (lf 139646432673799) (lf 8560136023695180660784) (lf 2617548835)) (node (lf 4094124077) (lf 9372080991117006307372) (lf 4094124077) (lf 4094124077)) (node (lf 12691900403601495359512) (lf 1144040757646000230) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 1812062219) (lf 1024121) (lf 972855591146553358) (lf 1812062219)) (node (lf 15637749925) (lf 1135020364721520718) (lf 15637749925) (lf 15637749925)) (node (lf 499769) (lf 8855473082258443518004) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 1022401787874983958) (lf 6376054863) (lf 6376054863))) (node (node (lf 10403111059) (lf 3440943) (lf 6936696430122569564182) (lf 10403111059)) (node (lf 105015105872015) (lf 1008901980485435420) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107537483) (lf 9371954898024021098554) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642343) (lf 124805576376356) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 981886983751221386) (lf 3359079) (lf 990876586725834778) (lf 981886983751221386)) (node (lf 1499191) (lf 1144039658134208540) (lf 1499191) (lf 1499191)) (node (lf 1008919579920498832) (lf 1144027563506466894) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523735143) (lf 1044959922884509788) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597603) (lf 1144050110474928310) (lf 6936642382528994508814) (lf 1597603)) (node (lf 99517413531813) (lf 1080959577006932014) (lf 7969885255928744820796) (lf 99517413531813)) (node (lf 68723570745373) (lf 8855419035764380090414) (lf 68723570745373) (lf 68723570745373)) (node (lf 104576584816600607743361050) (lf 1022413881831981068) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 693635712783958036) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 1144034161046044762) (lf 12550758539) (lf 12550758539)) (node (lf 14161633475) (lf 918834387595395126) (lf 14161633475) (lf 14161633475)) (node (lf 15101272225) (lf 1044959918186889238) (lf 15101272225) (lf 15101272225))) (node (node (lf 1237015) (lf 3440955) (lf 828744801116946454) (lf 1237015)) (node (lf 132503030849705) (lf 1080963973643681820) (lf 132503030849705) (lf 132503030849705)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 1022421580829409328) (lf 893003) (lf 893003))) (node (node (lf 51131384602653) (lf 3457393) (lf 792721501656055840) (lf 51131384602653)) (node (lf 135802102669463) (lf 6862999537914772619308) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 1035945570093285462) (lf 14698569923) (lf 14698569923)) (node (lf 1974385) (lf 8117234002149041668108) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1237127) (lf 8389566557) (lf 6789095451536813932558) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1144013269854748679) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 7600878312461798129716) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057741) (lf 1130488178395004942) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 113811198713999) (lf 3277077) (lf 792714904586289172) (lf 113811198713999)) (node (lf 103915460059277) (lf 125353252028516) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217785703672605851654) (lf 8855464076158700388406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 1022438072027676698) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5972893719) (lf 3260743) (lf 6936696432321592819738) (lf 5972893719)) (node (lf 12148170915) (lf 1135019264605519900) (lf 12148170915) (lf 12148170915)) (node (lf 130306960629901) (lf 9371972922318135263308) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 882808887701962812) (lf 1859787) (lf 1859787))) (node (node (lf 6375612431) (lf 3539325) (lf 891800693458386976) (lf 6375612431)) (node (lf 8120639543) (lf 8265060173910305767468) (lf 8120639543) (lf 8120639543)) (node (lf 16443285653) (lf 9298239996915272777818) (lf 16443285653) (lf 16443285653)) (node (lf 811059) (lf 7969687071156861091852) (lf 811059) (lf 811059)))) (node (node (node (lf 1384583) (lf 1148555360443678910) (lf 747675609777618958) (lf 1384583)) (node (lf 2751782949) (lf 1144016568389681159) (lf 2751782949) (lf 2751782949)) (node (lf 105015844192430) (lf 927840487338524724) (lf 105015844192430) (lf 105015844192430)) (node (lf 1135030266232520908) (lf 1044959917650018318) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 11879456911) (lf 3178789) (lf 8117540251321749930004) (lf 11879456911)) (node (lf 26941189316623) (lf 138547391594616) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973286981) (lf 8043744288718243676218) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 1022435873407041568) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14564139161) (lf 3539287) (lf 6936804518712649908250) (lf 14564139161)) (node (lf 103915996995749) (lf 1144031961552699420) (lf 103915996995749) (lf 103915996995749)) (node (lf 1071970524325265550) (lf 8855419053356566134862) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175177957) (lf 138001460740158) (lf 16175177957) (lf 16175177957))) (node (node (lf 10551960982613441822734) (lf 123154228576284) (lf 828753597209968678) (lf 10551960982613441822734)) (node (lf 94905178115550791936065562) (lf 8855446056262632734764) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 1135030259722158176) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 6936723446222775697420) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523800679) (lf 855760901323079692) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1008900883457245228) (lf 990888681353740336) (lf 11476983971)) (node (lf 33539064438813) (lf 9297978763947629002798) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564384969) (lf 9372081028500401651824) (lf 14564384969) (lf 14564384969))) (node (node (lf 13624254603) (lf 8121098337) (lf 5903633724897170210836) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 981902375571374166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 3825606689) (lf 1080962874669400116) (lf 3825606689) (lf 3825606689)) (node (lf 53332690051161) (lf 1022413882503069718) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14161240211) (lf 3244337) (lf 8117288050842128351254) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 95665565057052) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698520779) (lf 1035930176930496570) (lf 14698520779) (lf 14698520779)) (node (lf 108807456308923179341512744) (lf 846767996055027750) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 51129505521691) (lf 3506535) (lf 6493992592248802672672) (lf 51129505521691)) (node (lf 34638307581975) (lf 1144040757645852700) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069563076752) (lf 981902374564741206) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8523735087) (lf 5682236762817187397644) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 303109) (lf 8120901689) (lf 5903633721598635327502) (lf 303109)) (node (lf 6641602578041397330052) (lf 1144009971790233646) (lf 8560280145480326545468) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 1008901982096457774) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126020867820241098) (lf 1022421578413490188) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 774698310208405636) (lf 3260681) (lf 6789122476433113088020) (lf 774698310208405636)) (node (lf 26941055082509) (lf 1026943867054456839) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953832472922519257092) (lf 9298086854736732602422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 1022407285701640218) (lf 843875) (lf 843875))) (node (node (lf 118207768879251) (lf 3350935) (lf 846759199626461206) (lf 118207768879251)) (node (lf 797232803100295312) (lf 963872580610506780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121509793849541) (lf 8265123241897275113548) (lf 121509793849541) (lf 121509793849541)) (node (lf 811051) (lf 1022438073504071728) (lf 811051) (lf 811051))) (node (node (lf 51131384569869) (lf 3506547) (lf 8117396142730743578656) (lf 51131384569869)) (node (lf 135802505322663) (lf 8264961094718503436332) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564352149) (lf 9372026971011221946454) (lf 14564352149) (lf 14564352149)) (node (lf 132507192074417) (lf 5903633720499123699724) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 139271) (lf 139104664395965) (lf 8117261024846317568014) (lf 139271)) (node (lf 100617059377319) (lf 1026920779524898870) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 819754096281436212) (lf 34638576148527) (lf 34638576148527)) (node (lf 12839366271999406604316) (lf 1022408384407977998) (lf 12839366271999406604316) (lf 12839366271999406604316))) (node (node (lf 7600842263877932630150) (lf 3211543) (lf 8117396136133673811988) (lf 7600842263877932630150)) (node (lf 130304812916909) (lf 126451891093509) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211393167559) (lf 9298194941127789690934) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 1044959918455324698) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3825475609) (lf 3440973) (lf 8117288053041151606810) (lf 3825475609)) (node (lf 12282388627) (lf 1008919572671741980) (lf 12282388627) (lf 12282388627)) (node (lf 52232104501263) (lf 9372026965513663807564) (lf 52232104501263) (lf 52232104501263)) (node (lf 1663147) (lf 1022435875286089788) (lf 1663147) (lf 1663147))) (node (node (lf 6375563287) (lf 3506559) (lf 8560280130087163756576) (lf 6375563287)) (node (lf 101717107974313) (lf 8265069181109560524844) (lf 101717107974313) (lf 101717107974313)) (node (lf 1098997070428668052) (lf 9372081016405773746266) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056437) (lf 6493974566855176880140) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384581) (lf 8523849849) (lf 6936804512115580141582) (lf 1384581)) (node (lf 3288670245) (lf 112159112495180) (lf 3288670245) (lf 3288670245)) (node (lf 139650796011694) (lf 9298122882434240004148) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690001999) (lf 1022407285298987028) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1187981) (lf 3326245) (lf 6493947550754970746902) (lf 1187981)) (node (lf 91277957943850287122169870) (lf 1144052852743716988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1646791) (lf 963872582892437562) (lf 1646791) (lf 1646791)) (node (lf 128108608413863) (lf 137999447474208) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 32437539397643) (lf 3342681) (lf 7969840201240773361690) (lf 32437539397643)) (node (lf 103916265447573) (lf 119854821228572) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101190345) (lf 8855446074954330406990) (lf 15101190345) (lf 15101190345)) (node (lf 16980484325) (lf 1022438074846249028) (lf 16980484325) (lf 16980484325))) (node (node (lf 270361) (lf 126450682527751) (lf 891803991993270310) (lf 270361)) (node (lf 105016045559963) (lf 8855464070661142249516) (lf 105016045559963) (lf 105016045559963)) (node (lf 118211661586583) (lf 9298194966416557129828) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 8117360102938608271372) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1138823) (lf 7986798647) (lf 8117540246923703418892) (lf 1138823)) (node (lf 55528894308389) (lf 94566926450732) (lf 7305757431078695960632) (lf 55528894308389)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 15101272265) (lf 1022398488668962828) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476885643) (lf 3162371) (lf 675621314274443284) (lf 11476885643)) (node (lf 3959808043) (lf 117656804851798) (lf 3959808043) (lf 3959808043)) (node (lf 11806195463340117327904) (lf 1144013269855305780) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 6510338081) (lf 1022421579084578838) (lf 6510338081) (lf 6510338081))) (node (node (lf 83417800140907063963435012) (lf 3408183) (lf 747680007824130070) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 837768490630152220) (lf 3288719405) (lf 3288719405)) (node (lf 13893197963) (lf 9372026955618059157562) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404901) (lf 1022425978204897318) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 33537051025421) (lf 3309929) (lf 6494001599448057430048) (lf 33537051025421)) (node (lf 93696104730988573316399126) (lf 138546787581980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586627) (lf 8486511197877514797142) (lf 6107586627) (lf 6107586627)) (node (lf 16175194319) (lf 639588119208902668) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1351813) (lf 1040507) (lf 7010438366023221690382) (lf 1351813)) (node (lf 8412526040113757855876) (lf 981883683739484212) (lf 972881979425620030) (lf 8412526040113757855876)) (node (lf 138551150198956) (lf 9371972905825460846638) (lf 138551150198956) (lf 138551150198956)) (node (lf 1126020317460381850) (lf 1022438071088152588) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 918828891648401540) (lf 3195149) (lf 8117288049742616723476) (lf 918828891648401540)) (node (lf 90671650296583557193433100) (lf 1135030260326170720) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931139) (lf 8855419040162426601526) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 846761398985261082) (lf 1892579) (lf 1892579))) (node (node (lf 963853893275631750) (lf 3178821) (lf 882787996645490710) (lf 963853893275631750)) (node (lf 1080961229026295952) (lf 1135009369000722460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15906480325) (lf 9298140910026889052236) (lf 15906480325) (lf 15906480325)) (node (lf 1941731) (lf 1022420481854636088) (lf 1941731) (lf 1941731))) (node (node (lf 2214813719) (lf 3449251) (lf 7969840204539308245024) (lf 2214813719)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443482329) (lf 8412724223781565628506) (lf 16443482329) (lf 16443482329)) (node (lf 16175177905) (lf 7010438364923710062604) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 335889) (lf 1139548161054572732) (lf 6936696425724523053070) (lf 335889)) (node (lf 127005875298467) (lf 918836587491065914) (lf 127005875298467) (lf 127005875298467)) (node (lf 8523341883) (lf 7896044232040197341236) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218715) (lf 1022421578547707918) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1140973581) (lf 3375389) (lf 8117414150532183326740) (lf 1140973581)) (node (lf 130304812884109) (lf 1144040758250029158) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 1135007169977974838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 1022418281220735008) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10805780631) (lf 3440975) (lf 738675007592628250) (lf 10805780631)) (node (lf 33538930286629) (lf 113257751363612) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644899552838074382) (lf 8043744299713359953998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 103360737558588) (lf 7584194637) (lf 7584194637))) (node (node (lf 4228046863) (lf 95666571690012) (lf 6936768495413189017636) (lf 4228046863)) (node (lf 101717040857240) (lf 963864886311043116) (lf 101717040857240) (lf 101717040857240)) (node (lf 52232775721031) (lf 9371972933313251541088) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 7969714092754625363980) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1646737) (lf 8523817073) (lf 7010609502809062080526) (lf 1646737)) (node (lf 7046832169) (lf 1144026464464650316) (lf 7046832169) (lf 7046832169)) (node (lf 4228325425) (lf 8486511179185817124916) (lf 4228325425) (lf 4228325425)) (node (lf 8523620447) (lf 846758100450377748) (lf 8523620447) (lf 8523620447))) (node (node (lf 1204243) (lf 3309863) (lf 7231817313704694988822) (lf 1204243)) (node (lf 97318524510351) (lf 918828887084204060) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564270277) (lf 8855419042361449857082) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1022418281489170468) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 85232590957988797898440714) (lf 3473755) (lf 8117423161029972967450) (lf 85232590957988797898440714)) (node (lf 103915996881045) (lf 1035951066443415580) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101173961) (lf 8486529207877977800782) (lf 15101173961) (lf 15101173961)) (node (lf 16980484269) (lf 1022438074980466758) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214830097) (lf 131950455947292) (lf 828759094768107568) (lf 2214830097)) (node (lf 105015911211163) (lf 8855473077860397006892) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004270019068054) (lf 9372026978707803340900) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852564533) (lf 7010591487311040937996) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 286727) (lf 16443547829) (lf 8560117989505461846028) (lf 286727)) (node (lf 15033704592) (lf 138546786828295) (lf 7969840213335401267248) (lf 15033704592)) (node (lf 9224227823600260169882) (lf 9372026947921477763116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769431) (lf 9298240003512342544486) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1138699) (lf 1040481) (lf 8117423154432903200782) (lf 1138699)) (node (lf 15637749927) (lf 1080977169192976462) (lf 15637749927) (lf 15637749927)) (node (lf 516129) (lf 8855464075059188760628) (lf 516129) (lf 516129)) (node (lf 6376087631) (lf 1022435872601735188) (lf 6376087631) (lf 6376087631))) (node (node (lf 10403094675) (lf 3506477) (lf 8559982887014198624278) (lf 10403094675)) (node (lf 131403519221903) (lf 94566053412892) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1022425978070679588) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 119859250946194) (lf 3514795) (lf 891797394923503642) (lf 119859250946194)) (node (lf 9002839869819446395028) (lf 1035953265466703900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16175079625) (lf 9298239990318203011150) (lf 16175079625) (lf 16175079625)) (node (lf 8523751535) (lf 1044959922616074328) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1597579) (lf 16577781975) (lf 5682263785514463297550) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 918829990421299246) (lf 990893079400251448) (lf 88255274414894044227608580)) (node (lf 33538661785629) (lf 9298086850338686091310) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584825608357357961290) (lf 1130491476795719692) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 42334217805837) (lf 3416479) (lf 7010456383720266088468) (lf 42334217805837)) (node (lf 12550791339) (lf 1080983766396960858) (lf 12550791339) (lf 12550791339)) (node (lf 14161584323) (lf 9297996782744185028662) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 1022438071759241238) (lf 15101305049) (lf 15101305049))) (node (node (lf 12147925139) (lf 3309881) (lf 6936804516513626652694) (lf 12147925139)) (node (lf 91882494582086001678942224) (lf 1144013269854748700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132458639373) (lf 8855365009061525962828) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 846773493613166640) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 51129505521685) (lf 3506539) (lf 6936768493214165762080) (lf 51129505521685)) (node (lf 135802505339063) (lf 783720901215895596) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698602707) (lf 1026938370838528086) (lf 14698602707) (lf 14698602707)) (node (lf 17114718415) (lf 6936642381429482881036) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 319495) (lf 2056411) (lf 8559964868217642598414) (lf 319495)) (node (lf 56628003266595) (lf 98965107179572) (lf 1044953867785846872) (lf 56628003266595)) (node (lf 4228341807) (lf 1135002771931463726) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605901) (lf 1022398488803180558) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 5301985295) (lf 3178773) (lf 6936768486617095995412) (lf 5301985295)) (node (lf 97318390292621) (lf 1035953267681312868) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 1022424877887946778) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1677910037) (lf 3162439) (lf 6125039693076896153626) (lf 1677910037)) (node (lf 3959873587) (lf 1035940071326973980) (lf 3959873587) (lf 3959873587)) (node (lf 130306960629957) (lf 9371954907919625748556) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056431) (lf 124806918553656) (lf 2056431) (lf 2056431))) (node (node (lf 4228128791) (lf 3441021) (lf 8117423164328507850784) (lf 4228128791)) (node (lf 1515577) (lf 837764096744439852) (lf 1515577) (lf 1515577)) (node (lf 16443482309) (lf 8855464095949909688410) (lf 16443482309) (lf 16443482309)) (node (lf 974931) (lf 6789095450437302304780) (lf 974931) (lf 974931)))) (node (node (node (lf 79791760605869320014184452) (lf 115457101795695841518534718) (lf 720654012013346830) (lf 79791760605869320014184452)) (node (lf 8486322024707362447494) (lf 102263507845178) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551866551) (lf 8265060178308352278580) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980386013) (lf 1022438071222370318) (lf 16980386013) (lf 16980386013))) (node (node (lf 3288604689) (lf 3440927) (lf 8117450179329202356244) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 1135039056419192944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899528773) (lf 8855364999165921312826) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1130507970812559392) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14563877013) (lf 3424599) (lf 7010555466210603302938) (lf 14563877013)) (node (lf 93091568025198314593337364) (lf 1080981565829988380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040714383) (lf 9371909873022863589454) (lf 16040714383) (lf 16040714383)) (node (lf 8389501005) (lf 1022435875420307518) (lf 8389501005) (lf 8389501005))) (node (node (lf 10551960982613844508694) (lf 102263641554972) (lf 6936768496512700645414) (lf 10551960982613844508694)) (node (lf 94905178124558541550665770) (lf 9371927868729675431980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 1080987063925211232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 6936714439023520940044) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 548875) (lf 8121147495) (lf 846753702068322316) (lf 548875)) (node (lf 11208532131) (lf 139647037456412) (lf 8117423173124600873008) (lf 11208532131)) (node (lf 4094124061) (lf 810743598491795502) (lf 4094124061) (lf 4094124061)) (node (lf 103972048137830297584074776) (lf 9372081023002843512934) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 9597722763) (lf 8389533793) (lf 990869989656068110) (lf 9597722763)) (node (lf 12416589993) (lf 1135020364855738446) (lf 12416589993) (lf 12416589993)) (node (lf 4094042145) (lf 1035926878395613236) (lf 4094042145) (lf 4094042145)) (node (lf 8523604055) (lf 1130488178931875862) (lf 8523604055) (lf 8523604055))) (node (node (lf 12013723795) (lf 3457327) (lf 7010483406417541988374) (lf 12013723795)) (node (lf 131403384938639) (lf 1026916379263352860) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107553867) (lf 1026922977675739194) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755017) (lf 1044959919126413348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 18143888236565) (lf 3408231) (lf 8560280126788628873242) (lf 18143888236565)) (node (lf 34638441930791) (lf 1080990361923141660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080977173958426768) (lf 9372081009808703979598) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7449927759) (lf 127558583386206) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 7158066364012550996100) (lf 8121131065) (lf 8117234003248553295886) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 95666438078510) (lf 891816086621175868) (lf 125905692598437)) (node (lf 103916399665325) (lf 981880384332185646) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 1022418279878557708) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81000834017453136196747268) (lf 3178761) (lf 8559982885914686996500) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1144034160575987719) (lf 1417261) (lf 1417261)) (node (lf 8338874188302428700867) (lf 9371864823832450269238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 720660609418657818) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 5838921751) (lf 3473723) (lf 7305757412386998288406) (lf 5838921751)) (node (lf 132503030849681) (lf 100063611633692) (lf 132503030849681) (lf 132503030849681)) (node (lf 13758980293) (lf 8855401037858544992332) (lf 13758980293) (lf 13758980293)) (node (lf 892971) (lf 1022424879364341808) (lf 892971) (lf 892971))) (node (node (lf 33537050976269) (lf 3482023) (lf 6936804522011184791584) (lf 33537050976269)) (node (lf 105015642841239) (lf 810742498980167724) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 9298194958719975735382) (lf 14698569875) (lf 14698569875)) (node (lf 7584161841) (lf 666609716973174796) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1368199) (lf 8389566525) (lf 6936669404126758780942) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 837769595174993974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516151) (lf 7896026217641687826484) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 1022405085873045518) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 113811198697611) (lf 3293461) (lf 8560081965106489327636) (lf 113811198697611)) (node (lf 103915728511141) (lf 1135032459349426276) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 9371972910223507357750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1130524463084568602) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214797333) (lf 3293511) (lf 7010483408616565243930) (lf 2214797333)) (node (lf 12148170899) (lf 1144026463994478620) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 9371981929517390020684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 1022424880169648188) (lf 1859755) (lf 1859755))) (node (node (lf 6375858209) (lf 3383707) (lf 8117540257918819696672) (lf 6375858209)) (node (lf 3825639449) (lf 8855355984270085161004) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854691524) (lf 9372026973210245202010) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 679987) (lf 8117261023746805940236) (lf 679987) (lf 679987)))) (node (node (node (lf 1646727) (lf 140204511772862) (lf 6936768483318561112078) (lf 1646727)) (node (lf 3288670247) (lf 1026932874287022156) (lf 3288670247) (lf 3288670247)) (node (lf 1144019321196298414) (lf 9298086853637220974644) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034775) (lf 1022399588717477908) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1187983) (lf 3195173) (lf 990873288190951444) (lf 1187983)) (node (lf 34637770711055) (lf 138547525812344) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 1022438072430329888) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269787) (lf 3211609) (lf 7010591495007622332442) (lf 1269787)) (node (lf 103915996995733) (lf 1008926169741606940) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101190349) (lf 981897976518230094) (lf 15101190349) (lf 15101190349)) (node (lf 16980517101) (lf 1044959920871243838) (lf 16980517101) (lf 16980517101))) (node (node (lf 1318945) (lf 125353251864604) (lf 8560118003799113007142) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 1008900882584829996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415303) (lf 1144037459111116896) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 6789194529629104635916) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1138821) (lf 8523800663) (lf 8117450174931155845132) (lf 1138821)) (node (lf 12013854883) (lf 1026915281966759980) (lf 8560280138883256778800) (lf 12013854883)) (node (lf 68723570860077) (lf 9371765740242601426990) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384921) (lf 1144052852273938552) (lf 14564384921) (lf 14564384921))) (node (node (lf 10403045515) (lf 991345) (lf 6789077440436839301140) (lf 10403045515)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 466993) (lf 9298239976024551850036) (lf 466993) (lf 466993)) (node (lf 6510338141) (lf 1022418280549646358) (lf 6510338141) (lf 6510338141))) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 720658410059857942) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 1135002771930857500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 9298194943326812946490) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1022420480646676518) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 15944730714125) (lf 3539303) (lf 6789140497428692369440) (lf 15944730714125)) (node (lf 93696104730989123407855654) (lf 131949449314332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 5903597691702104670220) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 565253) (lf 66527500640313) (lf 6493929531958414721038) (lf 565253)) (node (lf 8412490009117514285188) (lf 1144009971924451374) (lf 1044938474623057980) (lf 8412490009117514285188)) (node (lf 103916332548268) (lf 9298167915131978907694) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126020867820241050) (lf 1022424876948422668) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 918813498284261508) (lf 3293449) (lf 6936696429023057936404) (lf 918813498284261508)) (node (lf 33538393350157) (lf 1035951068523839584) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681079912863791333380) (lf 8855401025763917086774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 1022408385213284378) (lf 811075) (lf 811075))) (node (node (lf 118209782161559) (lf 3375425) (lf 8117423158830949711894) (lf 118209782161559)) (node (lf 1080961229026328744) (lf 1008908577555300380) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 112713566560397) (lf 8412697194487219961932) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 124806381682736) (lf 614443) (lf 614443))) (node (node (lf 85835946946058649289785356) (lf 3539315) (lf 828750298675085344) (lf 85835946946058649289785356)) (node (lf 135802505322647) (lf 8855256905078282829868) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832787605) (lf 1135024762164019286) (lf 14832787605) (lf 14832787605)) (node (lf 16175194289) (lf 6493929530858903093260) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 204807) (lf 139104127525053) (lf 693632414249074702) (lf 204807)) (node (lf 127005338443943) (lf 100064484589622) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228341815) (lf 9297978767246163886132) (lf 4228341815) (lf 4228341815)) (node (lf 12839492374438441746460) (lf 1022413881966198798) (lf 12839492374438441746460) (lf 12839492374438441746460))) (node (node (lf 927837190414786694) (lf 3277079) (lf 828743701605318676) (lf 927837190414786694)) (node (lf 130304007577741) (lf 126452763656294) (lf 130304007577741) (lf 130304007577741)) (node (lf 118211393151171) (lf 1080963974181027894) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307497435301) (lf 1022407286104293408) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5972959257) (lf 3457357) (lf 720660609083113498) (lf 5972959257)) (node (lf 12550824099) (lf 1026933971449659420) (lf 12550824099) (lf 12550824099)) (node (lf 12322920488879339946054) (lf 1135019264605880396) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224444023323630321834) (lf 990895278759051324) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 4228079631) (lf 3539327) (lf 1044923081460269088) (lf 4228079631)) (node (lf 101717107974297) (lf 927836089292013612) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269451923604) (lf 8486529217773582450784) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007267) (lf 6789122472035066576908) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1646725) (lf 8523849841) (lf 7010591488410552565774) (lf 1646725)) (node (lf 3825541157) (lf 112159246712908) (lf 3825541157) (lf 3825541157)) (node (lf 1144019321196298414) (lf 8855419039062914973748) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701911) (lf 1022408384810631188) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11879587985) (lf 3162407) (lf 6789095455934860443670) (lf 11879587985)) (node (lf 91277957943850287122137102) (lf 1144052852877934716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564270279) (lf 9298122885732774887482) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1044959918857977888) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 50029725442059) (lf 3359067) (lf 8117414153830718210074) (lf 50029725442059)) (node (lf 134702859493557) (lf 1135026961187029020) (lf 134702859493557) (lf 134702859493557)) (node (lf 16175079631) (lf 1008919574282502222) (lf 16175079631) (lf 16175079631)) (node (lf 15906676941) (lf 124807723860036) (lf 15906676941) (lf 15906676941))) (node (node (lf 270353) (lf 126452897726492) (lf 6936804530807277813808) (lf 270353)) (node (lf 103916399648923) (lf 1026915281094344748) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804116066455) (lf 9371981942711529554020) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 792710506539778060) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1204359) (lf 7986667575) (lf 8560262104693537964044) (lf 1204359)) (node (lf 55528894341157) (lf 1135001673023848492) (lf 846777891324133432) (lf 55528894341157)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 15101272217) (lf 1022399588180606988) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624369291) (lf 3195139) (lf 5903651739295679725588) (lf 13624369291)) (node (lf 11745468587) (lf 1135024762902249558) (lf 11745468587) (lf 11745468587)) (node (lf 4765294659) (lf 9372080995515052818484) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 1130507970141470742) (lf 6510321753) (lf 6510321753))) (node (node (lf 10182728842672787832836) (lf 3424567) (lf 6936768487716607623190) (lf 10182728842672787832836)) (node (lf 62125695688749) (lf 1008905279020367900) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698504387) (lf 1135009369001230394) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 1022435873809694758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 51129237069837) (lf 3342697) (lf 6936723457217891975200) (lf 51129237069837)) (node (lf 105015777091763) (lf 139646433427484) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761491) (lf 8855446079352376918102) (lf 1761491) (lf 1761491)) (node (lf 16175194287) (lf 5682263784414951669772) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1613957) (lf 1007707) (lf 7231799294908138962958) (lf 1613957)) (node (lf 1368103) (lf 981883680853491719) (lf 990896377935134782) (lf 1368103)) (node (lf 1135011022429913260) (lf 9298194936729743179822) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810525) (lf 1130524462145044492) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3244301) (lf 720657310548230164) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 1135030260460388448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15369543875) (lf 981884782378696758) (lf 15369543875) (lf 15369543875)) (node (lf 1859779) (lf 1022420479841370138) (lf 1859779) (lf 1859779))) (node (node (lf 7896026202252887867526) (lf 3195205) (lf 891795195900248086) (lf 7896026202252887867526)) (node (lf 1080961228892078224) (lf 1144016568389681180) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13758931085) (lf 8412724216084984234060) (lf 13758931085) (lf 13758931085)) (node (lf 2056429) (lf 1022421581366280248) (lf 2056429) (lf 2056429))) (node (node (lf 2214813711) (lf 3187075) (lf 8117414157129253093408) (lf 2214813711)) (node (lf 9076653869361651925142) (lf 7896044227642150830124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832836757) (lf 8855446081551400173658) (lf 14832836757) (lf 14832836757)) (node (lf 16175145137) (lf 8117243009348296425484) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 598033) (lf 1139548160517701820) (lf 7010483402019495477262) (lf 598033)) (node (lf 127005875364007) (lf 963872580610506759) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 8264979113515059462196) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1130507969604599822) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214731791) (lf 3473693) (lf 846758100114833428) (lf 2214731791)) (node (lf 6936768500368374268044) (lf 131949449314309) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 1144014369366933558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 846764697520144416) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12416393367) (lf 3457359) (lf 8117315074638915878938) (lf 12416393367)) (node (lf 33538930286613) (lf 1135020364117164060) (lf 33538930286613) (lf 33538930286613)) (node (lf 13893198023) (lf 8265105228598277226574) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 124807186989116) (lf 7584194605) (lf 7584194605))) (node (node (lf 6375530511) (lf 98964972404764) (lf 792723700679311396) (lf 6375530511)) (node (lf 833265998702641304) (lf 9298122878036193493036) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232775720983) (lf 8855473106447699329120) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 8117288045344570212364) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1384601) (lf 8523817057) (lf 8117414147233648443406) (lf 1384601)) (node (lf 7046897705) (lf 963883578881130574) (lf 7046897705) (lf 7046897705)) (node (lf 4228325409) (lf 1008905280631341108) (lf 4228325409) (lf 4228325409)) (node (lf 52232909938767) (lf 1022420479438716948) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1543675923) (lf 3326247) (lf 7305604289999667413014) (lf 1543675923)) (node (lf 105015240155303) (lf 981879282806915100) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012101) (lf 981886981401952314) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 846766896543399972) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 120409073868947) (lf 3490139) (lf 855768597904474138) (lf 120409073868947)) (node (lf 134702322458773) (lf 1080987063388209180) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174915785) (lf 1026933972792016974) (lf 16174915785) (lf 16174915785)) (node (lf 15906480301) (lf 124807858077766) (lf 15906480301) (lf 15906480301))) (node (node (lf 6509830173) (lf 8053293061) (lf 8560118009296671146032) (lf 6509830173)) (node (lf 9224227824150620029098) (lf 1035922480349102124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076770979996205891734) (lf 1135032458745413732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 7305739392490930634764) (lf 16980549861) (lf 16980549861)))))) (node (node (node (node (node (lf 548871) (lf 2007221) (lf 7010609501709550452748) (lf 548871)) (node (lf 123156108083344) (lf 138547525812252) (lf 8117414165925346115632) (lf 123156108083344)) (node (lf 1548349) (lf 1135001672419835948) (lf 1548349) (lf 1548349)) (node (lf 66526963769417) (lf 9372026979807314968678) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1006739467) (lf 8389599345) (lf 855762000834707470) (lf 1006739467)) (node (lf 11879653541) (lf 1080977169327194190) (lf 11879653541) (lf 11879653541)) (node (lf 4094107697) (lf 1026919679140855860) (lf 4094107697) (lf 4094107697)) (node (lf 8523604059) (lf 1022438071625023508) (lf 8523604059) (lf 8523604059))) (node (node (lf 12013707411) (lf 3359023) (lf 6493974572352735019030) (lf 12013707411)) (node (lf 96218744414351) (lf 1135001672419213340) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 1008908579166224442) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498697) (lf 1022435873675477028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 119859250946186) (lf 3375461) (lf 8117540254620284813338) (lf 119859250946186)) (node (lf 9002857884217955877012) (lf 1080989262411497500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16175079569) (lf 9372026966613175435342) (lf 16175079569) (lf 16175079569)) (node (lf 7584211023) (lf 124809334472796) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1335443) (lf 16577781943) (lf 5903624714399380570126) (lf 1335443)) (node (lf 99517413499043) (lf 981880385204600878) (lf 1044936275599802424) (lf 99517413499043)) (node (lf 68723570810925) (lf 963865985822670894) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608357357961242) (lf 1022407284762116108) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 7969687075554907602964) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 119855693889626) (lf 11745452171) (lf 11745452171)) (node (lf 13624729795) (lf 9371783759039157452854) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 124804636852246) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12147957909) (lf 3359035) (lf 7010591492808599076886) (lf 12147957909)) (node (lf 97318524526737) (lf 837769590141796380) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124504285601153092) (lf 927853681478058060) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080992019110232232) (lf 1022420481317765168) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 33537319477261) (lf 3539307) (lf 7010555469509138186272) (lf 33537319477261)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 9298185951520720978006) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 7010429357724455305228) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 581639) (lf 2056379) (lf 5903651735997144842254) (lf 581639)) (node (lf 56628540203047) (lf 1135006071070359604) (lf 1044956066809102428) (lf 56628540203047)) (node (lf 516155) (lf 1144009971320422446) (lf 516155) (lf 516155)) (node (lf 51133398229021) (lf 1022399588314824718) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 81605370723237347941498886) (lf 3195157) (lf 7010555462912068419604) (lf 81605370723237347941498886)) (node (lf 103915460059301) (lf 1080989263820882020) (lf 103915460059301) (lf 103915460059301)) (node (lf 56630687948871) (lf 9371954895824997842998) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1022425977399590938) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214797335) (lf 3211591) (lf 6493974574551758274586) (lf 2214797335)) (node (lf 12282405043) (lf 1080976068271767580) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 8855464088253328293964) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 1044959920468590648) (lf 1958091) (lf 1958091))) (node (node (lf 6375612439) (lf 3473789) (lf 855771896439357472) (lf 6375612439)) (node (lf 3825655861) (lf 9297996777246626889772) (lf 3825655861) (lf 3825655861)) (node (lf 14832672917) (lf 1035947769116541018) (lf 14832672917) (lf 14832672917)) (node (lf 974899) (lf 6936669403027247153164) (lf 974899) (lf 974899)))) (node (node (node (lf 1187975) (lf 140204310388927) (lf 8560009904213916385294) (lf 1187975)) (node (lf 8486322024707295297670) (lf 1135009369605242938) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866543) (lf 918833288083767348) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103322218701) (lf 124804099981326) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 9731956877) (lf 3490079) (lf 8117459186528457113620) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 1144046255673950320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973286983) (lf 927843785873408058) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 1022424878290599968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12416458905) (lf 3473751) (lf 8117360110635189665818) (lf 12416458905)) (node (lf 101716973740197) (lf 117655797940252) (lf 101716973740197) (lf 101716973740197)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 1022438074443595838) (lf 8389500973) (lf 8389500973))) (node (node (lf 10551960982613844508686) (lf 117656804573212) (lf 792724800190939174) (lf 10551960982613844508686)) (node (lf 94905178124558541550665754) (lf 8412724198492798189612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215052822) (lf 9298240000213807661152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 8117306059743079727116) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 286739) (lf 8121147479) (lf 8560136003903971360780) (lf 286739)) (node (lf 11476967587) (lf 783720902088310828) (lf 855780692532379696) (lf 11476967587)) (node (lf 8389107771) (lf 8855256906177794457646) (lf 8389107771) (lf 8389107771)) (node (lf 12691900407449987383320) (lf 1135039055815180400) (lf 12691900407449987383320) (lf 12691900407449987383320))) (node (node (lf 10403029131) (lf 1024113) (lf 1044913185855619086) (lf 10403029131)) (node (lf 15637815465) (lf 1144027563976278094) (lf 15637815465) (lf 15637815465)) (node (lf 499761) (lf 9298194940028278063156) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1022405086409916438) (lf 8523604047) (lf 8523604047))) (node (node (lf 14161207443) (lf 3506479) (lf 7231844335302459260950) (lf 14161207443)) (node (lf 131404458745999) (lf 1035923578652311580) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893214411) (lf 9371972912422530613306) (lf 13893214411) (lf 13893214411)) (node (lf 66527500754985) (lf 1022413883576811558) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 18143888236557) (lf 3424615) (lf 1044919782925385754) (lf 18143888236557)) (node (lf 34638441930775) (lf 126451891093532) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080987069697327248) (lf 8265123247394833252438) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7449927727) (lf 5460875833932270125068) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 106501) (lf 8121032793) (lf 666610816484802574) (lf 106501)) (node (lf 125906229469349) (lf 1135002772535476270) (lf 972880879913992252) (lf 125906229469349)) (node (lf 139100906021045) (lf 8412724199592309817390) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510733439179) (lf 846753702403866636) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 81000834017453136398098436) (lf 3211529) (lf 6051252713483388846100) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 1144034161180262490) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 8855364996966898057270) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1022405086678351898) (lf 1859683) (lf 1859683))) (node (node (lf 84023517546404981246148614) (lf 3506491) (lf 7969840199041750106134) (lf 84023517546404981246148614)) (node (lf 132503030833321) (lf 1135007169977434140) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832738507) (lf 963882478497087564) (lf 14832738507) (lf 14832738507)) (node (lf 909355) (lf 1022425978875985968) (lf 909355) (lf 909355))) (node (node (lf 51129237020685) (lf 3391859) (lf 7010591498306157215776) (lf 51129237020685)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832836819) (lf 1080981566367072342) (lf 14832836819) (lf 14832836819)) (node (lf 13577312605488510992432) (lf 8559955859918876213260) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1630343) (lf 8389369917) (lf 7010456380421731205134) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 963870384875814966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 516143) (lf 8043600170231632674868) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 1130491476929937422) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 783705509597364358) (lf 3326229) (lf 6936804515414115024916) (lf 783705509597364358)) (node (lf 97318390243469) (lf 1144039658604183652) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768226848774) (lf 8855473083357955145782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644037) (lf 124804905287706) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3825410069) (lf 3342663) (lf 7231844337501482516506) (lf 3825410069)) (node (lf 12550856883) (lf 963883575726948380) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 1080976068808933452) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 891816086956720188) (lf 2056395) (lf 2056395))) (node (node (lf 1812127759) (lf 3408255) (lf 972865486751203360) (lf 1812127759)) (node (lf 8120639541) (lf 918828890037256236) (lf 8120639541) (lf 8120639541)) (node (lf 990910679371776148) (lf 1135026961187274842) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 111830139851395718072385586) (lf 693631314737446924) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1187973) (lf 140204511707326) (lf 7010555459613533536270) (lf 1187973)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 139650796044470) (lf 8043744285419708792884) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690034767) (lf 1022401787740766228) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10805715085) (lf 3260709) (lf 8560280123490093989908) (lf 10805715085)) (node (lf 91276186993368266130636814) (lf 139646903238776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047159881) (lf 8412679170193105797178) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 1130524463487221792) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3959660571) (lf 3277145) (lf 8117396139432208695322) (lf 3959660571)) (node (lf 99517816152213) (lf 1026940568519524380) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174932173) (lf 9298140911126400680014) (lf 16174932173) (lf 16174932173)) (node (lf 16175177933) (lf 1022425980218163268) (lf 16175177933) (lf 16175177933))) (node (node (lf 270365) (lf 125351036682247) (lf 846767995719483430) (lf 270365)) (node (lf 105016045559987) (lf 9298167914032467279916) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 9372081019704308629600) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 6936768482219049484300) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1204357) (lf 8523800631) (lf 8117459182130410602508) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1026915279751708679) (lf 1044931877553291312) (lf 8338730055520019054755)) (node (lf 68723570860061) (lf 8855274920576303972398) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622509769) (lf 138001326563388) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476787339) (lf 991329) (lf 6936651393026784149524) (lf 11476787339)) (node (lf 3154485291) (lf 1026938371845161046) (lf 3154485291) (lf 3154485291)) (node (lf 466977) (lf 9372026952319524274228) (lf 466977) (lf 466977)) (node (lf 6510338137) (lf 846759199962005526) (lf 6510338137) (lf 6510338137))) (node (node (lf 1220629) (lf 3473717) (lf 8560009908611962896406) (lf 1220629)) (node (lf 8781505959233624260750) (lf 1144009971319816220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893198019) (lf 1080966173204283450) (lf 13893198019) (lf 13893198019)) (node (lf 108807751488355205487591464) (lf 1022421580158320678) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 33537051025429) (lf 3178857) (lf 6936714450018637217824) (lf 33537051025429)) (node (lf 93696104730989123407855638) (lf 1135039055815114780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 9371927891819419615318) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 6936615359831718608908) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1155205) (lf 113643491687329514818043960) (lf 6789077437138304417806) (lf 1155205)) (node (lf 8412526037914533249156) (lf 819754097153851444) (lf 882809986878046270) (lf 8412526037914533249156)) (node (lf 1135011022429913260) (lf 9371954891426951331886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126020867820175514) (lf 1022425976460066828) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 7527046280383705464964) (lf 3326217) (lf 7010483405318030360596) (lf 7527046280383705464964)) (node (lf 33538124849165) (lf 123154228772960) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940559313576148996) (lf 963870383869182006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811043) (lf 1022413882771505178) (lf 811043) (lf 811043))) (node (node (lf 118209782145171) (lf 3547567) (lf 855766398881218582) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 1080966172666970140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121509793849485) (lf 8855419052257054507084) (lf 121509793849485) (lf 121509793849485)) (node (lf 109412288176133264657432618) (lf 1044959919931719728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 85837127663781805736280084) (lf 3252619) (lf 8560118000500578123808) (lf 85837127663781805736280084)) (node (lf 135801968320663) (lf 819749698234925100) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161584277) (lf 1144031961552978006) (lf 14161584277) (lf 14161584277)) (node (lf 16175177961) (lf 6789077436038792790028) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 204805) (lf 1139548161054703836) (lf 6493974567954688507918) (lf 204805)) (node (lf 127005875314855) (lf 1135007170581987382) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228341807) (lf 9371765743541136310324) (lf 4228341807) (lf 4228341807)) (node (lf 15101305051) (lf 1022418280012775438) (lf 15101305051) (lf 15101305051))) (node (node (lf 927837190347636870) (lf 3326231) (lf 7010609506107596963860) (lf 927837190347636870)) (node (lf 103915460010125) (lf 1135033558861054054) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023109831) (lf 9298239977124063477814) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 1022408385615937568) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5973155865) (lf 3490125) (lf 8560009910810986151962) (lf 5973155865)) (node (lf 12550824083) (lf 1035941170838618140) (lf 12550824083) (lf 12550824083)) (node (lf 12322920488879339945998) (lf 1144026463994839116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 1022438074309378108) (lf 1941613) (lf 1941613))) (node (node (lf 6375563279) (lf 94567060045852) (lf 6789149506826970382372) (lf 6375563279)) (node (lf 833265998702641304) (lf 8265105209906579554348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1098999269854576788) (lf 8855464099248444571744) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007251) (lf 6936696424625011425292) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1253521) (lf 8523849825) (lf 8117396132835138928654) (lf 1253521)) (node (lf 7046766629) (lf 1135019265209892940) (lf 7046766629) (lf 7046766629)) (node (lf 4228358177) (lf 981883682867068980) (lf 4228358177) (lf 4228358177)) (node (lf 6510338135) (lf 1022413882368851988) (lf 6510338135) (lf 6510338135))) (node (node (lf 1319057) (lf 3211559) (lf 6936669408524805292054) (lf 1319057)) (node (lf 91277957943849737030778894) (lf 810742494416699420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012103) (lf 8265123232001670463546) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 1022408385884373028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 50031738724379) (lf 3391835) (lf 846761398649716762) (lf 50031738724379)) (node (lf 101716973625493) (lf 1144034160575987740) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101190289) (lf 9298167932724164952142) (lf 15101190289) (lf 15101190289)) (node (lf 15906676909) (lf 1044959921273897028) (lf 15906676909) (lf 15906676909))) (node (node (lf 794657) (lf 131950321729564) (lf 7010591507102250238000) (lf 794657)) (node (lf 103916399583387) (lf 9298185928430976794668) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004270019068102) (lf 1080989262948466788) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566565) (lf 8560081960708442816524) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1335431) (lf 17114783975) (lf 990868890144440332) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1135001673158066220) (lf 855785090578890808) (lf 88253503491431971867082756)) (node (lf 4094009373) (lf 8855355985369596788782) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627905540248) (lf 1022401787203895308) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7453250302387237781643) (lf 3227907) (lf 6493947549655459119124) (lf 7453250302387237781643)) (node (lf 11611234467) (lf 1144031962022789206) (lf 11611234467) (lf 11611234467)) (node (lf 97322144410151951708749891) (lf 8043618185729653817398) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332555800609) (lf 1022424877619511318) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10182836929063844724740) (lf 3473719) (lf 7010555464011580047382) (lf 10182836929063844724740)) (node (lf 3288719401) (lf 1080962874132037660) (lf 3288719401) (lf 3288719401)) (node (lf 14698504331) (lf 1144016568390189114) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461640) (lf 1022438072832983078) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 51131384569883) (lf 3359083) (lf 7010510433512864399392) (lf 51131384569883)) (node (lf 101717107957911) (lf 1144052852273938460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794259) (lf 1008923972329013334) (lf 1794259) (lf 1794259)) (node (lf 17114718439) (lf 5903624713299868942348) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1105927) (lf 1007675) (lf 7969669057857863204878) (lf 1105927)) (node (lf 30239724216359) (lf 1008905281503756340) (lf 1044939574134685758) (lf 30239724216359)) (node (lf 138551150149804) (lf 1080959576134516782) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555817037) (lf 124803965763596) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 3154255887) (lf 3260685) (lf 8560009907512451268628) (lf 3154255887)) (node (lf 90673421238059478307651596) (lf 1144037459580928096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758963909) (lf 9371927874227233570870) (lf 13758963909) (lf 13758963909)) (node (lf 1859747) (lf 1130506870898262042) (lf 1859747) (lf 1859747))) (node (node (lf 963870386017198214) (lf 3260741) (lf 972859989193064470) (lf 963870386017198214)) (node (lf 1466419) (lf 981896874993221660) (lf 1466419) (lf 1466419)) (node (lf 15906611405) (lf 8486511192379956658252) (lf 15906611405) (lf 15906611405)) (node (lf 1941707) (lf 1022424879901212728) (lf 1941707) (lf 1941707))) (node (node (lf 4228128795) (lf 3219847) (lf 846764697184600096) (lf 4228128795)) (node (lf 9076626847213796245654) (lf 8043618180232095678508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449541) (lf 1008926171352268890) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367919587504) (lf 675616916227932172) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 335897) (lf 9335178535360133824700) (lf 7231844330904412749838) (lf 335897)) (node (lf 6715398561535624495238) (lf 981886979388424199) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523341879) (lf 837768494790950964) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 1022424877082640398) (lf 16980353243) (lf 16980353243))) (node (node (lf 3288473615) (lf 3490077) (lf 8560136008302017871892) (lf 3288473615)) (node (lf 8707709976289488486564) (lf 131950321795184) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466157489772093574) (lf 9372080996614564446262) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 1022420480244023328) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14563877015) (lf 3490127) (lf 747682206847385626) (lf 14563877015)) (node (lf 31339638464533) (lf 1144027563506122780) (lf 31339638464533) (lf 31339638464533)) (node (lf 13893197967) (lf 8855401038958056620110) (lf 13893197967) (lf 13893197967)) (node (lf 8389501029) (lf 1044938474623098940) (lf 8389501029) (lf 8389501029))) (node (node (lf 6375858199) (lf 98965106622492) (lf 846766896207855652) (lf 6375858199)) (node (lf 101717040758936) (lf 8265123224305089069100) (lf 101717040758936) (lf 101717040758936)) (node (lf 48934106488855) (lf 1035951067651424352) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 720652912501719052) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1646745) (lf 1040505) (lf 846754801579950094) (lf 1646745)) (node (lf 11342766245) (lf 963883579015348302) (lf 11342766245) (lf 11342766245)) (node (lf 516153) (lf 9298167918430513791028) (lf 516153) (lf 516153)) (node (lf 69825364451415) (lf 1022421578950361108) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1812111379) (lf 3375405) (lf 7969687076654419230742) (lf 1812111379)) (node (lf 97318524477583) (lf 1008900880973791260) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777865) (lf 9298140900131284402234) (lf 1777865) (lf 1777865)) (node (lf 9076870067985174806694) (lf 1022420480512458788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 120409073868939) (lf 3539291) (lf 8117450182627737239578) (lf 120409073868939)) (node (lf 6936804533563976614036) (lf 123153356161052) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16175079629) (lf 9371972923417646891086) (lf 16175079629) (lf 16175079629)) (node (lf 9298240007367613317292) (lf 1044959921408114758) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805772432) (lf 8926461980) (lf 7010609521500759752752) (lf 10805772432)) (node (lf 9224227824150620029082) (lf 9371981911925203976236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108004270018969750) (lf 1144039658134372452) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072821) (lf 7969822179145682452492) (lf 2072821) (lf 2072821)))))))
set_option maxRecDepth 524288 in
private def p37535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb45908a430ef21db46338c930c8e0294191901f242603c405d52d7908e217442d87390eda1f44649886925ad4bf63b88519263124464888b212636211c995873f0a2618c463392fd07e64c8491e865125b2326297ed32b0a26319c48886310e7e2c84452931b108e4bf442e92310ca23262995c911164205fc452931b108e291499f8c6b26560fcc97e934b193221e464d8467268230329a5c65b10b61f5c319532b914a211c9958c992693196c9a3c59f0c654cae43c888f26554cfe93d88a4a5fb108c20f8c99175a196c97e4911914a211c488851f0cae18da488d33f1932244428c8c6b0e8e2914423931b268e31c443c8c9b267621a460680d7103e0314646924d098e42229a3d31126252446423933f193218ec3ef887919362444434534583de04b406281e8a607211c3f6835506ae4c0c31d5321a64211442268c9b1046314a9a1c5ab00594c86228844f19364c84606534181ae031483f533f914a211c32d859f0c694cf61528754a677211c15284670f4e21c43f08404a67316742fd53378fb21fb42e85331908e0a9423387a707fa1f844384975939a25d2452c8a518fa2c840f8931b040646fc23c88850916471c64d91b5265f11941ec48a596424cbc63b817118fa07c498d8847040645541f98885114a326a997d32f0cbe4cc299ac847055605fc201533198fa2c840f893312636080c8e8533389ae0812998d32f18fa211c590864d0c86319c63b859f0a264922997cc99265b224463e532b9926326c994c79910dd4c9e0629064a6471e6c95553218f4e21c298fc10b028122964378643107a4c6c42387810f4a1e7c6358c8d0a1a18a44bb88a512b215542638c71104221b298ec7ff0ba10ce62d085a300590cd619c807906694c6e98d8c71263e4c8463b851926394c8698d868118e14c7e98d8c71263e1a0463b531fa63e4c6c63892e91936211c990863b0c6605f4590867718fa196c64c932310dd4c960f7910ca64731c4522846507e6314c0a0812d03de108c354910aa6434c7c9748c9b108e1f7c434531fa63631c49748c9b0f4a4c763458c6aa6374ba464d8847263631dc2d2931d0e8e1e943cc863318d6324c33c8c7d0cb64b8a98ed2e9193620844238868a6374ba464d8821108e1a1463587a510d117fe30885f98bfe1f7c2fc53198f361d5228bc51b0a2e00b2374c6b30dd14c5e35d87a109ae209437f53158a1e4bda989c87919354c464108868a61f119c435530d88d221aa985c6bb0d7e09824cfc8ab133e1cda974c88319264c2c3b692e8a617211c43c888519324b6c63e49a18e6e0bc44d089c3121125f64ab89851209229e453897ca613270c4bb53078a3e4c0a982c09d02fa4c0e28e802ca6031454288802c8b1f163c4bb52ff8052060a255c09d0956044c01652fd8ef6217297dc6bd0d7e00b24aac9ad12a949c63339270a5f31d74294c507014a14a297bc77d25554bd635c87fd0ee61b6210ac215069e099a488c79925c122a64548910a5e7242c4c7c9bb131d4bc614b831d05e10f6e1ed8736a5df131c37452ed82f24552975c73712f626b44d152e990f23262973c34507c94b9614d834507d94b8e4478c98a5c3223c64952df90ea326a96ec7ff0cbe215a96dc66525b31ffc42b52d79106326a96ac16b07c14b4e2d28600a5a3035c06a809501d203ac8d3911f03764592967c975139a2702486c9ad1219274648689ad13a14b3606b80d5004201dc09d52cb806e041c09448b3935222ca964c4a109b54b1e01d827f041a08da1c4c3a307ad0dfe1bf87d907114b1607a82088213169431a41078212041c3f752c386920ff2960c139105204ea95fc34707794af601c834706a604a2102c8270409158627985610b194aee3f087ed0bed4ae601c816301051bd635d86f50ea94ade1068234a56b0e0c1bf880505161c92959c80707054ac602784a70a1e1362957c04d053a0a7c13052ad8d721af426152ab908e0a843aa52a982d6140c953519184da09cc8c852a7809a0a0c04152a5820a04a2951c46b0f4e11ba950c10502c604a294fc5130ea94a760b381fea537013c27b8082a5330b4419e52978d76210c40f87eea52b0b5c0595293820a0ddc0945291816602d43be82dea51f0fcc0c0528d81de07fa059c037016523b64df88eca51709fc026820d04c54a26026828104c925164de8944a50f15ec04149299252270c47147c190721cac31483e712ea1f0c45589c110a11cae41c8927125e22ac45389c112fa189c31487c10e562142942c457018a079a941c3eb25031f34315481790821dcc3fe885888bf20ec40b845f10c949fe2808082a4fb26c44dd892aa4f7167c32b9267908a499a93cc7a90ad549de4e689268b1f22944e745898b1201ec2c7524fa49e18ea93ac4d500591b5e35c86d6a4e720a43f752718ef22172937c83b08b605bc209829907d149b60bc83eca4d704b40f25269908a1694933c5190c65497e422925ea4cb1ae426086dea4c7270c494526186860f9292fc51924bb169431d43db938626821ecc3db00fa0f6292dc34507d549661a7835504c5495e41e817907d1495620f80a51fad494e20f9251814a06e2927c5ab0b5a00b2102c6bb0f46097437f4203840601dc102524d894e1382925c82310e1492632f86328ce719cc28384c70aa91c8603b807d06791c7e38f80810e41) (ReplayFast.packedGroup 6 0x98a133c04d04cd137602784dc89c3013c27044db809e136a26cc04f09b1137e02784dea49b013c926486d908621b2437c84310dd21c64218870a497210c9254265809a099211ac03b0469496602692588c6f211431b4635908a18d2202c847080918ee422863a8c6721143194639908a18e2440c8451101216e420885a817300dc05c40b5806e02d210bc6bf042d12b635e84ac825300e409440d38092034a06bc04901ad1bfe35d86fe8277012c09d413d809604f20a0c04b028104fe025813e81ab012406a40cf8092033a068c04901a102de01b80b6817700dc05d4139809604e236cc6b90db11b7635c86dc8dfb1aec37e46fb8d761bea37cc6bb0df108ce01d8232847700ec11d4237807608da11cc03b0471130e01e84c287fb211c1fe43ff908e0ffa200c8470801100e42384028db71ae436d46df8d721b7a42fc84110bd2176420885c90b3210442c48579082215a9e9c04927a54ba642292e8a7331dc49cc534d908a4d32985c04d26154ab601e92aca7cb222c66a4869908621a244dc89b00254f8e0678097180702643aa4ba798060c841918ba69807310418d8c02a7c331141908e0ea7bf137435e84a90fdd4f762d385a900594f6e3a6874b013e4bea9ecd1e523ea0e4488e53d7a7ae46b424a91a4a7af125c24c91f4a7ab00a40108520a7a703b42af93cea7a3157425384daa79f026406853cd854a118c18a53cb8092013418953c98ec6087415e53c7809e17e29e2c6bf0e9a08dc17053c38a0e155a9e0c495093246d28b0c49709323fb40c79160a6e3009428d9370a77f16742e953bda02243840d091c4a77705a410453b9831a06847e653b782d60f5a9dad3b5034a06a47d653b5a1da068480f514f9fb242dc0d791c4a21f012c02683c2a0bf417c88781cf229d45fe8a99113039e418a872c01b003a060a80ad0e522fe065480a49278d661e3c40d82470dcd22ae4558926a5e74bcc1784903935a240a9d9c1ef276339c471193af832a3aba9d6c4c71ef94eae8a390b1032a3f4a8ebc44b06820f1c358878f1036091c8eb83950e02248c373893713294ea614d92e6a4c30a6c93053a788ca21aa9d2c5970cfe189a4aec9ad12b94e8e9d08fd7032a452a9d0c18d03423f1a9cfd09d204e075c85e4917843a245a9cec34306c526269a39396922f1d8c35887fb08320d041e386c906c626244d68916a7370a6420592e6a73300dc01d8329053a0b829c3c31b270d4e5e1a083c707294e563f685d2a7272434496539188720b9293ed27d0f9d241e4e68906a71f09ac7905377a6ee01929c6c2fb060210129c5c06526ee02ba8f6c79d054a118c18b51e980de01cc199486b8f3221aa8ebc03b007a475c8f686c523d14e263cb86faa70f0a5c178538591222afa9c1c9ad13114e064218847060211c29bfc78b0dc922c64db88b100c94df60ae8082a6f70bf413048d1937a23424d7c9c3135e1f3a9bcc96d118f26fc4635377917622ba53fc5e10aa629fa9bac049009e15aa9b9c15f02714dc626e856aa6df161c041536d86860d1462a491d937624725d7c41b083e2eba4d8c9bb13621f3a461c9bd11854d869b693611b294db633f86891add22ee4df88baa6d705a407a8082a6d303dc0415367a4c6246a9b2c60f11670194459896ea6c703b4041418782d6020a0c2c187004206129b0c6831ac54d7e194934b8f3a0c52987c3e9249218b22ebc3c30776042c0ae813a8b9f173c3eb85d6a5bb12a425085cca5b7210c3d3930ea49324c449b897e975b210c40f879f10d5270640e934a9347211496e496590824b6a4afc9bb12c91cf639e88a518bd22062cf92488f0b26144af473d938232643bd8bad05321dcc64386b10ef2319c3b68c93107e1d5c39e87390f0a326c43788690882207c4118c8d18a61e0c1a2888118ee142c39b89a3135a24b49364881938232643c28c9b0e7a1ce443487df0e7e49223c2c9c119321de463387850a16220463b4785938232643b68c930f0a1dec5d682990ee6321c358877918ce20fc3ab8737134626b4496897b110231dc9af841316414d7e9418b20a69303e40415283907e05dc32392829103270464c876d1926220463e873f0e7a4d22970c937126127064e08bad0ee24b829a3c91f132326b44c849c1907e10549af89cd13824b843ab873f0e7a1dbc3b58c67190e1fdc428863d0c8a4d1c63b535f882a249c98982990e7a1ce49738c53104621a29aec31b05e54d6e93b89c0a5cf20fc22192e6a50320fc223817926a60f9c39a9280a6b3165c3368624a6af20fc0bc86710c514d56040833ca6a7111c92b5351a5f61d52977c6b325dd4d3e07580d0a69b1d2c3f48638a69704b41cd5341898e1b9299fc76d10b14ce632685298ed214a2995c28d07c14c6e27e8082a5d3144c2cf865d0c7123664de88d8a5c722cc03252df85161c9a492c98312494b662cb85e49223184499c48a5a636211c48888a525d2326c988886918e23034522881f1046323462983d9025a091c96c91eb2236125c09f815b23414b669448267004e05048918495225522964528c9925b2324c3cc9312a5b322949714911914a326496c879d1222324a96cc8a519324c4c96bc84708ce21ba909c6f30e4922ae45588fe92231e9c96f48a5914a19944888c772636211c96b843124264b62990c9a30e6d4c663cc8868a427)) (q (ReplayFast.packedGroup 6 0x49044c98cd724c220bc4b185e2a80f32bc66a868527eb4fd49d386590c2e32bc03f807b2802208460780d5271603149fbc4f7211620bc84753e588522142923c5fb271a18ea922c4b312860192920c4c70f1a20643598993285a4982665c7730ffa215a4dcc94b137132a604a80ce8cb333549d3942b196a196434586810d1a32bc65d8cd9248a4c3a32cccd527ea333c32c93a7284250ac66a93e519ae490498787d10fbe4fdc65d93ed12ca1994654877319961c14a039246a48332d4a108cd5199e32bc26f84c7248250b638293f9199550ae66a93f519aa4c4439c888b12ca335aa14c10b284f057409c5425a71600a426d542385221c8aa10c2910e4d507e14683d6932714342cb898d13264c243c289690c5a156c0e785e8a83b22bc47d8248a83719942e853fb92be25e24b1c96327f64c249f58ca8a82b058c094540b854a0ff29fed2cf0c5124c622d89310f8d4f8e04a80d6976b041c09446598cb24e9c9fe8bb4a48b1f7c9f14bb5a74e2ed403e8cd50e4e489c30e9222a44f20cc4179226a44749149114659a74e2ed4a058caf00ee1a14345868f197632d466c85a526221d1c31986590b19502e5da807d0e4e33546578077199e5054a058cb509be131c9108831248150566579415181d4b3e9678850a83304bc46888a0a82f200c36b541581aa031483c8831211d504e3bc8856a82302549a74cc1812a03425dad3a7198233545da940fa7ea1e9c43487d10fbe222c66b865b0c66503639f8856a81750049fa5409821606025daccc119762ed4343868119b2500465a4bb599aa4e9c66093f5197633543d392d7280221a44378ca1196a1f4422081790b2e222c66b89650cca4fb43bd885b19522ed4203850b05324b2aa03c647165526b631f850b1359501632e94038b3e18caa00c7a726214ffe3d3886ea4a307c492853fb8e021c1466593b98eea200c26086d6a7431de4330885699834ee49fd8cc1274232bc9fed3fd19b21a343438cb5197649a432d8cd710e633529fed3fb19824c3c9f78cd50fbe32d43408cbb27c71464319865b27c54e869fd8cc10d0a1a2c3478cbb196a336498888210e8e4e829fdc67b0cee19e466c8cb527de32ba9fcc77312c94fde28c865b0c654ee666a93a71116335c6678cd512ca1dcc3bd8ccb0e3e1c1419a93b8a7eb21fc66c53f381da03529d0c5a50c6618ec35293a0a7e325744bd53ef8f4a4c42922c83124894fb63bc866910ad4fae2cb86450a1618929f4c6590c654f9e3a38868a7c7222c66b53c5851e1c8a9dcd227092a485a9d3ccc1112e33529d2c50d0c494e862fd938d821604e29c5c5f90bee16a409c537f8b4a18ca9b8d37119b14dee3af8850a6e321fc66a535d85360fb29acc28f0e4d4d164ad895f0bc54d0607580d4a643128426e530f8f4a21a2986c0bd26b94bc644d88a0a5cb00bc9c552cd889a4d12965c83f261d4a6602493e2a5271ae49e2528380364dc2887c50b2505175e88785d6a5230584965524f908a493a936c0372521498640c9340a4b720fc93646738f1a19ca4e7c843274d2736421930c938706949dc49bf908e4e324dec1a3274126ee41f9260936f1acc9bf49b5809a4dea4d9c83b274926b641e9358871305741c449ab8f124bc24d4c04b2599269e22992e4934b058c949499d811e4a3a4c5c0f125310fa641f83e88d8f1ac4363411b8062046a372c6b30dc908860198220844700cc111421f8066087a25ac035096912ce01a84b2896f00d425b40ab805e02aa056c02f0159029e01780a6815300bc05440af805e02ba097c043025d047e018811e818f0104063424b808a092a126c04504990926022824884a3011412841218062048225cc035097108960198224849f0114127411d806204724c2c83f24b5132e02384ca899b011c26644c9808e1322268c04709a1133e02384ce8dcf1acc3734901938624024a8c9c312a1252e4e6898a802726a4009493f935224fa477c9a911dd22fe4d488be929326a44a5489f936e227a47cc9b711f123264db88c8926f26dc4a44923926e248a48cc937123123a649b88e891c324dc4704969930a25a24abc98512ad239e4c288e691bf261446f499b935a4c824c0c9ad1355127e4dd849e922b26ec48a4933926626024a1c9331285260e499899c92e724cc4b9494f9266253a49ec983133523ee4c188fa91e3260c478489d937e227249cc9bf1279226e4de889a91eb26f447a47cf936a1f3a45bc9b30f9d1cde4d38736916b269439b449f9272127a032c8b700c922be45a8064915b22bc03248a1915a0192009c8a10025228e4518012913f227c009489d913a004a498c931126e275443247c78d0e116c0bc83e70f9a20ec1f487350f8e1cbc43289cf12ef270c4bb862c87cb20fc1f243ed907e0fb21f3c83f07cd0fae41f83ea90a320e4428486590762192314c83d0c5118b641e862c8c4b20f43124627907a189a315c83d0c551b2635886c8a7a3013c9e853cf80924f3a9b9c04b26e521ae421886aa69f01249a753898d764e229afc29d26bd4ca64219328a67f210499f531990864c6296bc7a725ad4c464219310a583012c9604215809a0852964c04f25914c7e025931ea4e32104938525d908a4972084c84502114b0e42392c2a56f09fc95b52a180724a82952c0392549097e026825e84c301341304263809a) (q (ReplayFast.packedGroup 6 0x211ca5555bb8a264972932c80324c9545613083ba962b2c2ca8a8b14ab7322f405342bd86460af29cec3cf273956de1a783fcaa2b545458895b58eda2592ad9c799262156c64cf88feaa2b22545894919aa2a0d0448c55af851608eaad6c843104656ae1a387eea9532554481852729520af2ad4c20d04bd569e3f08380ab4b1b4c2e955a38b3a187aad0c1692b3f03dc103559d8a32500aa3dc77728f5566e4ca89230735566607b95978d560802a7fc027004204cca7f54e186be087a958c4dd09b24ac4a705595821e04343f75593811a039c05980b52a42033cac8c50f0f52556aac7c0e903fd56360af85ef0275562e07e811eab13152c29b8754ab0f0d541548402aaaf139424e811d2aae12caac2c6e30495560e371824b099e253c47e558191ea092417480ceaaff13f42af87550d9614ec26146eb8dd615a426d557d8dde17b426e557b81c200bc02180fd115a231caba5579834202baabbc5010b261ec63db87b10ea955d60d0811caae703fc0c6811caae3201436f556f893a12caab6c047008644f2aa0d54111d555ae03e861eaad30204ab3c07f07bd559607c8592aac701dc30f54c980fa5322ab0c1670411557e27b84dea80b144ca02555d8fa21f7c2e8555b8efa524aaacc8bb0159555e4a188ceaaab05a430f555389d222c2aa8c0810675553e411886caa9b209c3d1825d0df5150e3bd880110bd0f0629885430ea90ee61e087e10771552e0a880fd0bbe04baaa4c5b10b7e1fbaaa3c56301a5551624791b8aa870d4c1a683dcaa8323d4125553f82221fbaa9ec0fd02390df626c85770c3d041e1458027020e0df4a9dc6d1046d54e63698728aa6f046c00480a6aa6b1bbc392553387560e7c3f7553181fe065408e552f811e02d2a96c4a109b216742e885392a4e130aa95c4a10d9e130c2bf8728aa53026c0c1552789b61c6c2c655258722082c1265523810e031aa90c08d01ce0342a8fc7eb0fba0efaa8ec09101e602d2a8dc5190c7554661438236aa2f0a2411a551586820f1c1b155138c8a19245a055118416088c12686c10dc21c9298dc03d2635178e40786050cda178aa87c8070672174aa86c16306e60f82a85c163070d54267bc8f1d0dc63e12a83c0eb06024e0494c5505874604faa81c8af0e3324f438c4ddb9bda1c146ed550182ba0f7aa7fd3dd0bf553f63f685faa9f70a6c179532189e24c82a7cc20b043d53de1678234a9eb3a241b08f0ca9e70c04075833297571084207841d175553c61d082fd28b153be22b829b250a24a41f454eb854253aca5f5273908e0d3c93954ed85421002a75c7d9080553a60628f94a98f0d3ca6354e781de02eaa72c15b027d538e07480d4a9c31e843aa54df811e060aa6ec0950305536e230879310c90d9648a8364a9b32004217834910b2535e3a08402a9ab031482e54c1889a5302a69c885112e3842a68c34f08ca52c4a5954cf910a346aa66c8bf1195532e1a1840907cd532603b833aa98f118ca62c2a50809530e4ba88daa98304b440e94b8a97f1dec2188858a97b21e45cc54bb821604eaa5cc3c706820e5aa5bc44f052e51b2a5ac185229952ce411846510e152c63a48404a95f2004a56c77b10b152ae1a787eea953086425786dea94f201c3f754a58f42209426b86f8a947140c39454a1843a1fec364549f8e6a0fb2a4ec4171729526e4008858939b208c3d389cca9330a741715497853a0c52a4ac8050fdd524e14e8754a92314343ca855aa91f1e7c37f548d87ea1fbaa45c58f0c51522628b8754a90f22a439b5461882e05dca305485904a1fbaa3bc7f90ece51daa41c81b1022380a9f2c7f927c952063c8845ea8ff20744088daea59f1d94967547d82b204e2a3dc2310db151e612382f0a68f4d1c1ca5477884e2142a3ac87711123842a39d473111221cc6f454739c2221dc6f254718a1a142c692546f85321054973546d818a1e54179546b868a270245bc0c50f2a4f0a2f2c8b70bc951a609692d8a8cf1d4c1715465825a207496c45578a1a03143ca8556a8c70d141f354618e560f9aa2fc15f027d51760f3945b91d225fa48cc9190f9d51661418264a8af01e403e8200a6a305fc0be83fb26a151562e885cf28a7200c26154518e6a18b2a27c59d0ba151360b383dea89701dc2c9544982de0f9aa23c349070551168df91c722aa510e1f98184a27f1fbc1aa9304a11744fc0e1908a85b30b643aa544182b604e2a1fc2310eee1b7aa1ec42f10bd50ee205943985320fa2a1bc3f308dd50d615083fca8670d243f7543188060a94239542f812e035aa16c2a1258550ae15482ab0671503e04880b2a7d3089c16f53718a264fa230bc617274e4dc2a03c6470c514fde46f81b8a7eb220439f89a2a74f207c3cf8868a48f18fc0b89250a483167c2e64211842208ca844c0ed0629336611e84c50dfd333e25084d8916f25a445b4cbb8cce504a65ac79f103e1bfc37c82850e5132be2ce85cc81930a9c0648314981f130c2e649938272008406b4963850a097a32cc10b2581185e4c98963274e196403f8caf181e1a2c3478cb519b2169430b931110421d1c9234c0f999e32bc4b193a70cb232ec65a84c719aa503c657807b181e0354062908909ea4fda65dd3f519a9258e65d8963132719642b993a692c74e9c66786b3195e1e343428cd5101a501c65a84c70b2e) (ReplayFast.packedGroup 6 0xcc7815537ac822dfa5a2c8c72a6d2d0e5a287051685586e0758301067553eea7d8e31034239f2a7dc1a329f5586600d8067016957fe1bb81faabeb01140208e52abdf023406954fb834e386aa11d4231e6e09b4790542384f609c47874e859dce06347624dd78f7a508a6eac08d1c9931e603c807707c1314603f808107c130be7c381931d9d2e160a3814d1d4609147424b138d52215a559c15b03fd2ac646f892e93b3586444a89d893bf1c2c3888b84936f1c0c649424582b2040c09440c3818607e63bd896481871ae435d80c303f209144db82031db63bd44ef87250a0620cc77549df83f209144db82031dea0a3cafa49db879631424dbc24503f2276c06184330ef61c044ef8edb2c3626dc9dd89dc93bf1ae435d89df0e0a0f3c63c49df879e31ea122c1f913b610cc35c86bb0ef657bc0fd8ed50e1a3bd41228dd50d8a3b9c387c4f90e0d09160fc877b086657bc061870d1dea276c122470d8d721aec148872500fe0f82122c7430d72375c417962925aa3baa0fcc0c308661d343bd8b132c7607e40fd94fb05c107ee35c86bf2bfd07e606189db2c5a59040fd81f92c7607b421986bb2c7e277cafb85bd059a091463d83cf1c5a068473c42458d721aec35f82ad0e0a1c343878dd718f22acc55888ad065e0ca41e788ed04c230bc77d8221048a3c42b20c6b90d762dec3828b78ac7f07b4b05963f035238e441a8e2cac7f3d0c41a8f80ac5b58ec58980c308661decb1f962d29f70a341f0807f02d61c1ca7d563f8e9a1ae435f82e12bfe5842b1dcb1313b6030c3bd82d12c7658f624c8f36ac771d0c35c86bb0f7e37766eb8dd50e2237726ebc7050e16375a589c6b90d762c4cb175639804202d2b1bceb91d660d7c73756358ac6136ab19c6c51dcd58c649f88d4ac5b125c7a35623808e010c75054fb8fd21f544ee950d0ba54ab605a8b8f804204a2589c6b90d7658b438f49fd8fba1fa42fd49dd93ba277e41788311e8127767a388331f09276e44b80c293b31ae435d8b8d0e0a2e1a4c4c7350c5524d635c86bf051608da383d3ed25591b0e28184fd0ba5154649e88ae8937206c2258927048e26221e6c9dd13be020a120c9d913b6020a061c551086210cc20387dd0e861ae435d877b055a1b0c4fe8b2116722e245008b8f2c4622145ce8871088258c43df831905a20ca4589829b0f1e26ec4969277121a24d417894fb0482080c0fb80bf01863bd4711849b014e1c1c1e69376ac631aec35c962d2c5f1404392562d80f201f41978291041257dab15c5392c4b13e4261562391322e52a69c89929a51b0eb118551086207f43619625040605bc757865f030958a6197962785221efab12c8851a3d588e3ea96218ef6215ab0fc3911d1d3c1601c8f04ac3b3c34744835f1e8d586e03780710411586635c86bb2c2f2e245ca8703171d585627c80f30a7a164ab09d6131c7606847435613834a06a470d56119e8e124c79b560f9df61b1479f560d9dda3d0c2498f32ac17582c7768e3b0342063c74395d91d95582eb058e230326069470f95d91c35582e0d4819d035e3abcaec8e70ac132dec3818b7cabdf57bc0b3806f04114eb67c581932759581e0d08e88ac0b05ac041828d05120b82b01c0f30b1558063478d5cabff0a2411b55fd893239daafdc14d04e255eaafccedb1daa0d7c73855f7abe657d676d84951db157ce24b84991e4557c67be8f830bbe3a9aaf7c9b72ac157a619487bea75b3b4c7c581a503523a247218f05820a023c97d49b780f203d40779292931b1f5442b46c38fba1d0c43446af92fe4b841f345518d76377c3ee95ef1bca4c646f6878b102610c4683924b107e1ae46ec843318fa2ae455b84070e861d2c357877b1082263438087bf06320cbc16680f906524c2c619829b137624b4970890d13aa0bcc1788865017a1b8c1238cc3136e15ac7828d750d8615444cd49b78fba1fa43f586bb0faa13cc9ef8083026a17ec0b583be931b1aec6ef87dd2bde379498c8ded0f16204c2188d07249610cc63e84070e861d3435c86bd0ef626dc9d684c52bd213dc372872509b6263419792631376158c1898c32a75b1f7498c8ded0d76377c3bd95f11aea57cc6cf8689275957ce3ee87e90d721aec2fb85030e4a4fb403c858aabe31d0c3a5874d0d721aec2bc856b0f7a14042b7872505160b8404680b4936f1aec6ef878b10261d0c3a587bf1f1a0c641948c33137624b4486899129f626dc05e84c50aa615ac6ba55ef8fba1d0c43495ed910637b2925c443198611042228449186637b43d3924aa8f72014a3d521389ee484a459c8b30c1157ae4a4896eabd30a14af255e78eee1b5aaf2c4f70e49578e0af85ef0279484e1429212abc317cc2fa87eeabbf0a0c13153ed8ffe4fb22f1c5970bc557761a788270779258e0b081288df31bfc4b186f8abb71b7c14586d6abb3059495251dfa01a477c1599208abaf03a465455d58f761ed43aa53438ea60aa49a18632a6071fb498155d38ea60aa4155924eaba3165c3164b159626222c44b8b14ab9f1aec41294a68a8f174c2a385d0ab9b1db4a4dc42f2935529e2ce94a6a59f4fac32292ce9233087448c52618d664982ae5c15b02755726aaa807b2775571e410886cab8b057409f55c380ee04e2981c63b0a3e4c0aae0c5a50bed56fe26b88250bed56f6334885ca957)))) (q (q (ReplayFast.packedGroup 6 0x41c8b186f104c60ecc0e891feab4b1274aa59631096d54ee0b4966ca92b086ca4a834d2565525600e8017004e008419c90c5043647d413e920b04ea476c13791e504d23c9c7948233046e54ec36686d30ba61754b4a949505c6569413183530fde20a437695630ded5696b4a821b23ea09d48ed827d24161b4c90086c1003a005c0138021067209bc8f280631e4e3ca437086f30de2480c3f7849d022212dc8b1893b1286251446784cd2ae61764aaa91a4a92b009c957829d0de2097c1a987ee8def0b24ac480b48ddb1bb4130879d0e4d086ea4a920b04ee476c01382690dee08cc11b8777043609c48f2825f053a0b8c9dc802107ba01dc05a46f784d2086c0139495241609c48f2826304ee476c00e801700420ce402f80fb1e4e3ca41ac834d024a0d9cae790c50dee047c90188c5119e25ccad2920502d65a54b17c4ff0c3d5696a80911d00c6017cb5c5495803a005c01380210672086c13480291e4e3ca4a4a90c52c5e480c27b8da723ca09ac8ed96d1100e0d9c377957d2b4a1c92b68d3b7046e54ecad25495824a5252b17d62f06b2086c1ec562f822e086ca80911d00c6017c13480fb023e231446789732c5e4804aa192052d73177cb5c86090cf24822aa1c4fd1e5205acb6785bf276e550c1c395cf2d971b4c392562f81f6017c08f88cb127e086ca80911d00c609a4794849d2c5e12dc90286c102d65b3c28193b70e4a550cae7562f893a018c02f962f2b161b04465893f096d58be2ef805f2b1623144a2962ea92b058c1ee52a9899a599c25b4da78de6098a4a4c16b07bd086e00b80292d96476c135827723ca482c10d86f309ee136ca1089490af24aa24a4d6cb23b609ac8f283a90042009c00b801d005209dc905821b0de65b449ee95010bf5086e90196cb23b609ac8f283a904ee482c1a9838b2a024474031805f04d203ec010801d002e009c7938f29043605ac28196cf0bb24f7409787ef11aa16fc4a49201093a13343708725292a5a3a10dd2032d96476c13591e5075209dc90583530716540488e806300be03ec010801d002e009c7938f29240a177c09788d311aa235c463894912e60ce430487ef0bfa200c3ff962f2402172c2e290c5240e047c08e821b0c9e369ab17c06304d2127426686e12c5d5b4e0ca96b2ad970e2ca80911d00be03ec01496cb104e0ea441491e504e2482cb6792052da2480c2ef812f11a6231c49c96d306b20ddc08f90c4ada7018c1348027046e1b043699201093a12dab68c4f709b95b3e0b585032d9b5a5430f56cb86a609a40138f271e52168c1b387ef100608dab62c82f0c155afe097964b8bba4822a80c2691e4e3ca4a80964b23ea0e9c1d591e504e209ac90596bb23b5592ea80964b1e4e3ca4137827504fa47948ed920b076e5afaa80c2692d8a47d40ae950107ad5b2600e801709f24da2b63c0ef01695b1613480271e4e3ca4137827504fa47948ed920b04c61bc4aca92c7900e4b1ab61c5db24115afe9639594ac97040ca80810d25655406a80920b2c9609a47938f292d7e0e9c41391e52d7609ac8ed56bf82ba09a41ef56adad5a41b2a80c26904e209f48f291f5074e5402b25c269004e5afc905827104fa4794b2591f4ad7f09a47938f292d7e5654402962ead83034483656bf8206043413487d1070605741d583dead7b02d47f756bb821e009caca83672a755ae613488d1128a03ec01385df025e133c1c586e104865ade13191e4ad6b070c0de911d0216458aa4ac34729295ace04480a8ad6320844dd56af8522020ab56c30b23fd5aaeaca813aad5305ac95356a7875a0ed43f756a589ea1362b4ad69524115a8e7938f2903865a86ac9906cad3f023407380b4ad3b14f405a569b820604ea1cec3a5073a1fbab4ac6110d565a548d25699aa5e0414047940503055a5e145929aad2b07040e3911d2ce2458ab49c59f0c695a463d2886ead1f0a441f0568d91163722b45c4ff0d56187ab44c08f24d95a1e0239552ad0b005c00e808286f3005400d808286cf0de41b387ee968b22ec5a244a38946130a922c047093a4912b41c2910e495a063d086faa82b0dcca0a5573829a55cab3fc3732541024604880930ea959f636984c2acf7213c32a564980625922b3cc49d0dc6132ab3bc2d3066959d633296738ffe216ab38c15f297559be07380b2acdb00dc0778082acd7157c2b28754acd3139424e84c90966599e49c894693771e944384569881211144dd45438866150a2b3c5670ad21d52182c2fb060a1d52b32c4e300f624ecab7852301691cb607f835f02350b0615980aa85770aec39682c0aa7313f4a9c52c78da24b1ab31c04509d21b8c45788fb049959860859372acbf0984b2ec023019d596e135820b0445596607c927eacaf00d427592e2937b26f47ce81911f49595640087fd046d030e3bd87d501862162b29c2df05ca03c405a56518bbe3aaaabcc0e12af1593e7c286991f19593604a92faa9eb53d47b05609ac122de29c7c04b009a547a643d63b1df63cec1b08e78990b1ae435d8c83190e1c2c6424ef79dee4e3c786564b874e098ab24d2e311960472b23c0e72c8b023406756439e76069c716564181c258fe04480a6aa331ae435f9518936f26dc646563bac7639f41ad8e72ac770d741af8efeac5b150405a550b87b2542c1ef4ef784ee09c477b5629806a) (q (ReplayFast.packedGroup 6 0x340bd92050fa2007400b82b929fe5a1215cc0fb02a20474465837d020e00a406c965724021b3c3948583098505ee28185bf240205ec958911c82f7140c1be810701f6007400b815f010603640bd964909ca480c157c5ef2d9905ee281814d0dd64692006d0c51e4e3ca4006814502a2053c88e920523ea4ad4aca400d9fde028c86280fb003a005c014811d001a036407080db234a41b428086eb010648140ad81670262480c2b186f1022104c688e8501118a23440188021004e00a47938f292a960b9c9ec849d01a2033c37683072afe4802088c01d002e00a42b18013a9fe1362006cfef014603ec862811d119622fc46288d911a20df409891db0062041c010801d002e009c0148f251e4e3ca4b2484e3001a148c632860309d6139c900920309860ce42e886cb0c7a1bbcaca87ef223a04441a991631b4e02248f280a704160ae415780130a12149ca548953125a127c2cc859b025e4b9c0bd46ef9e4e3ca43f086ef09ba136caf08563223a48240ee906c98cb431409891db01463fbc006852306fa03ec083964909c600a49028c652402130cb4a85b90d96481c42e86eb234a1a845c0888b16fd319627180291e4e3ca427292032afa1bacaca91a506ce4472258c52309c61b0425884c3240100361be80fb020e5924271811d119623bc45f8021003a005c0148f271e5202a4005800d0112021c8b1906d0216044c088911d0fde3194902957d2406555c90080ed010605ac8fa835f04461b0439484c30ade0342632c0fb020e5924271811d006200a417392030ac61bc637784da86fb010c1be911c8da305acb4746078a0654ea164c0f30a82547493640a3a18a140410d911d014654d210fc5412a5d028e28086d1218a04c4280821b223a0b247f781af240e051402191db0062041c07d816902ce48148fa837f06be047c46588ef0146087c11294f900221b048f282e72426480a173c4e70de1028e08380a3014a4b8cb2b92010a721aa4632860718cd0b7616e874105cd0b260a291db020e03ec010801d004e59b407780b302d2059c93682ad240a47d414e835f023e231446588d111de53e48f2825f255e0e2c379954b2405086e00e810b22c606340ca91a51fde056cb364131a18a008410d911d0216458c09891a5059206540cc8fef240e03bcb1642c9a18a086c88e949506fa04c48d2815b0592041c07d801d002e592406c927ea92b3c9c7948151029e48148fa96bb256b17c4b67437d804e00a40238045256a480c8f2813709ee1bcc26e4131a18a086c88e810b22c606340a682c9020e03ec00e8017004e3c9c794837d0a02020c09892b52c92038406e96a11fdd4ad602380452406369c8f2437da18a086c88e82c901b2042c8b1818d029a041c07d80ed20da0104b2442c9843644740148f271e52138ca809203292a4804275920502be17bc1be968484373c9c794821b240613dca4a9201059213ac90292b1a4121bac0e391a48dd705a4368c0f72d090b2610d920305921b441b380f723491b4600b929b02d21b368d28367838e4822164cf291e4e086c901949524024314013920506ce1b4411986eb23ea4ad436686c109ee05140218031020e03ec01080291e4e3ca4a9384b9127624e44a188d112da22b4467958b2a860b2405a92b10bb204bc1e4860aaa873fbc17180db053a551c836552789ee010c08380210052148c05a8fef2a4e158c904906d0d2e177406d88b2a56b0514021810701f60364b2480f7234a06840798fee8dd7009c11986c1028a010c018810701f61bac0329649128612e429192b501ee54d68d281a12d463fba95ac145020e008400b929b016a059c7f7957b23491bae27b801700523c9c79480d92536059c8d280e101ba3fbc83682c90ac61bac1e095268da30d9c36886c1218a3ca4793821b240652549008145008600c40838021002e0d641a682312b160e0c465893f25c612e406c8523253602dc0b38fef01c246921b3c21b240613dc8628145008604ac018810701f6009c11b8359069a562c46288cb11a24b8c1b392b50de64f64b5f4367802e036494d8027046e13dc0148f271e52059c8d2872501ba1bbc83683670ac616a426c550f8042007400b80272a1d525627b8021003a005c01386d3067208dc1a688072a6a1fba10dd0c50042007400b80270052540410d92050182480427e86d32cfa0ce411b88070a721742060c5df028a010c01881070042009c24e86f12b160d6411b86c1096e24ec49c8945018222b2378c5df0086041c01088c51196251497180c1899203642a780c12d81086ea80821b218a009c28186f124025694aa19495046d56961c5812b003a005c01380d9010605ac0b491f527b246941c7825f01ba5ab2aa1c6c1093a05140218031020e01944a184b6aa03139c27292050de2480210dd0c5028a00c410d92052a0217849045501aa02140c021810701f6007400b812f11aa4b8c06c808302d24f5aa80c5030086041c07d816b2d0a5b3c06c85d9283152561a685031e52201c1c196cf2b9e1c92378c503004e3c9c79486d3046e0d34aa492b32a860ece41387248437051407d80272a96234c463821b24021b4c11b8359023d086eaa588d3118e0514ad2958b0d820d6411b4107843647d413e920b0a02086c8fa827d241609d48ed826f23ca540488e8269004e3c9c7949495020a) (ReplayFast.packedGroup 6 0x447415792050206431410d9203020e028c085916301f60e342cc818d0de246921c6c2af105e4812157c21b0572480a083c17b223a003403e8081020e482c27782af2409041e014817b223a01740518103218a042c8b1800d00f2041c07d8021050a0a2c14891e523b647d41af82b9240a047c46588bf11de53e4b2d82ad09625b4c2758fef24020b2629e80b6857305ec88e800d00fa0204157421b82f64474006807d01023c9c794821b09ce139490292010b7e5b342f89594843705ec88e8103218a042c8b1800d0042086c8f2827f057206640ca920705923fba15cc17b223a040c862800d0436479414191f504fe476c1af82852416028c0859163021a01f40838f271e521cb446288cb119a233c4a288ef124a25cc90482b9099e1324008849d0446480438283d10716182c09f92050be2552215cc00d00f200842a785532d81086e25c91f5014605ec88e8103218a003407d82b90516476c1af811f001a0ae414591db041612e48fa821b20da01e401080d1019e1ea4174854f020e00a47938f29118a251447a84c9049212741c6920123fe0c24abf42b98972086c836800d00f2008406880cf0f52153c11e920b05261b8c2678947118e1bdc0bd911d020643140859163032a0ae47f746f7814605ec88e8103218a03ec08e44b9843641b4010800d00f2033c17480d10a9e041c144829123b6482c1059582843712e40bd911d008e028c08190c50062041c07d821b002213244a38945118e228406e91a5023a1bc60bd911d020643140859163001a01f403c819904021aa4903421b808e028c0bd911d02064314018810b22c6003403c810700421bdc26784c90dc61274905920105160a448ed91f50de24b8c45788cb11e21cb410d81951fdd1bc600680790042036c37846f782f6447408591630116011c0518103218a00c40068079020e03ec0108947128a2274450849d01b64804378d69d1fdd028e0bd911d020643140859163001a01f403c8081020e00840308151029e48148fa828301460a2414891e52406476c905820b2d9a176490486ef03ae41b2377c0d1019e153c17495828ddb5b3490246eb89b25a0426e46cf822654fa303c38707b1127e043849e86cf1a44104417b86ce05ec8d2459b8e3e1dd4932424f85da093a24fc0db01510ae6006807900423c9c794819901661bdc903421b86be53e415680b282f70034099c07d00f207fa098c20b0491030601080d080270f0405a400d801a040c88e8013234a04140dd9162802700340b08103223a007400b813101ee5b2490280832402052c271850109e6482c90185df093a030449d801281830034081911d01f6009c4a288d1099a04bc1c5817a8027003401384b70d821b148ed8125046d003608380fb0042007400b90c50062003490582b9093e481427780c10216458c10d801302b603dcb648083240213cc9018047248a592429181952d79004e86280c10216458c8d2818d04360034905849f240a13bc15c810701f6004c27c9649003a005c01480470082480c836856301da136409980828027086c060810f001a482c24f920509de0ae4862810701f6007400b80292c92011c020920320da174c279856301da1f44009808286fb03cc1be421b8b36480c06c80c1001a482c24f920509de0ae486280fb003a005c3038083043605748fa88352d861662303c07f0b36480c06c80c10216458c006920b093e481427782b9218a008427c9201093a181c7f79665128a1b3c264854f01a241b406e81ff23491b3e24f92050b361b36b6192028c0f036406d953120da231406889450a9e5b0c264459b81b2030430381330b35181e0148607234a037483684f30ac61362303c0c101b2056c2cdc4f32d090306006920b093e481415c90c501f64474060964b09de20bc2ccc11d26f2182a284c94f00c90df6010969c82f71b8437196b68183447424f9205218a05ec90185df06fa4694060920101ee1422060c49f240a177c006920b09de0ae4862849d0182476c36284b7127225b4b624509801a482c24f920509de0ae48628107004200a4b6484f902ce47d441a969d1fde06bc90386a90a72164c261860b0f561b0438c897082f713cc0bd437d80420df20bdd11d0a12482424f9205057203ec00e80170bba071c0e981dd03be04bc8d2916320da47fc0748ca9061605ec041450980860034905849f240a13bc15c90c50062041c010801d002e235446b92e312e6036404192090bba0df48d2816723ea20d4305449f8262469427f849f223a057cb4280ed2d6a41b225cc5532411127e09886cc86fb06840d28fef240e0b9e079962c849f1b8c12742b9a18a05340a891a5240a04c627f86ea814713d4157400da18a007400680a3029a05448d286072409028e006801d002e028c9028503026203cc0414131803a181c0b593d6814700341be80a3218a041c07d8017023a231446588f5127e03cc09885230a7a480427596572ade12e425992030d82004427b929b24261c948f286e104960934174817b234a037483685632bdd05ee0ad816727b104c600680f32c7104463db8728801b4314051837d1fde00340bd920502a2140407d811d11961f44083802905720b9c08896492cae139c90092030d9e1364394856f09850446b42920502a2038406d91a520da056c0b381110262480a173c0a3218a))) (q (ReplayFast.packedGroup 6 0x59e2b96c16f02f22dd2b95c40d08162c1ab94c0250052060294fc76f253d5c9e0e591aeae4b31e494e42bf814a1da415f572380fa01dc19941e783de031434281e6ae43436c80581a123795c7e8d5914703a6441ab8ec769133544461468332a0c344440ee9060ae37416c88581dd237d5c660858106ae2f06b40d791bcae2b418c88981dd23a15c4e2449711ae1a44ccb87c1cb20715c360e381c320fd5c2eabd91b52212077482c557baaf644ac0e59036ae1345248da81d322115c1eb8181ad2e0b424c85e81dd204d5c0e7ef8f9503ba3ecab80c19722915bfe1508349085a100aa16c42d28595bf60e59034adf701e403b83de98ab315464c83c719b531561e58c54adf34a7403c944cadef119c200c2a508014c0eae9930308055bd67078df90e0a3812b79c7111c1115263ef863a8a6b14d42a48754a98b119ca6256f1a2de46cc0c79000addf068c0d38faeaddb142c31556eb812202d2b74c1a3034e3e8ab73d64b0305594eb29808f05c95b9607880baadc30a341ef460b8c16100ab68c41f08362ec29ded6d12dc206949de44c988c6132297fc02525fd50c6a1883feadc701ec03f81fea77b5b840cc9146a29f4ef48a781a503523e9ab70d09f032642c2b68d1a9219206348b356c9ada25b2460256dfa1a645bc0ca9000ad9b5b3464d83c719b9086e20c821aadbb03cc15756db8b4a18cc3a59272adb3057c09d56d78e425b5607a81feada70a3c19e56d186460c6c62156cf8e1637d2b66c3cf0796315ab65cdd11b1619f46db56c986422ea2b62c0a52c615b0e0768cc0abb70c449a78316a5774aec9b986008daf576c39386d6982711342278c12ad831d7415f4c55879e3152b5fc777059a1b6436f84fd26b15af61ef8384ad7703ac19e56b9aba64c0c20256b793221ba22d5c34f298e16940bf85ab0bae096401656b5925a24bc48188df057e5ab624c81b8ad47023c05c56a1921a247aad3c7d12b4d4fa614f93e8ad3b0a9496152f38f1e0c8497954878f2a0c6c14b9486ad370d140bc859724fa518a364c79d06521dc43df82df0e02086436456958a261dbc9a846c98ebe1fdc36453078fda0d34983863aa66b0d2499a817d0b4a4bec46c568f8a3e00b2b45c5ab0a3a18cab40c51325ed59f6a858380acf3089c10b566f8ede144c9b887e90ea94a1e2c09286a90f1434a43946caccb0a8416f562dac82561a979c24725e658b2b31d4b30e9255ba9a3c247268e1c1449342bd843a0a6415e5659853a1dc43aa53238ee2146499144b18f261a3c06284b110c9592e2d29370ac83008c0138182a7fb142c32293fcac630c7414b95b1057d4dbe2c2936eac5b1c0c493551184d65442a96c4f32a594d464239350a48b1394922552b84e2598a9a1c2ab268549463269250a7bf013c9ef52cd8d164b32968c04925a14ac627792b0849f09c412754ff80e253faa30c4f32a55489e324946092631a1c4985223a44e488a949c73b25254abe27792aea427053c909492580962492160c0e3058157be2769678970b05545c25575829a55d2accc1612b3156161389584a9c309d4a7055138c82544aaf5c88f28e522de33c88b6a8eb2234a3a551d82be54722e5c28b0b954d9e1459366a3b714048ed46cd885e1b32adec1692d1502c628a80b0aa1f0494a8755a982b25a6aa9cc28b2a71569614893b6ab4313f4b3e54f984d653e2ac1c18f2c8149863c69260a9d710c4a75552381b6548aa7bc28729ed54160ae9504a9031a3ca4049b5850226d24d3c83f134d269601c89a493170a344c549cf9046273aabfc08d2cdd50fe13f95a881cf039caf74805900a50faabec7792b79333e2788ccea7a313cc9e852c989e24b2295bc03b256d55ee0e181c720f155be23295b69e530d3479455638342433a9cec7f52739526619494988aaf1a142ab554790464c62aa1c1ef235954fe2cb92ca8b1f163c432553d904e1bfa0c3c28d030d54d61438232aa4f14043de828f0e5154762f8813caa0303cc05d54a990061b722e5c4fd2d9516de2db85cb0fdd5256af58608a867010c0a588b0a6f3082c11053698f360cea601c2a7061a300a9b3c6d3046d4b9e07f8151256b066408e52b184fa055c45852af82ae20d4307527f81e20aba936c0eb195149963a487530ad5484e1af8120843f03cc10f4cb5996a1c7a905c6ab2b4148161848754a40703e419e42c981e60b22900c28f2cb1479604e809b0ea9476e3de9358a2c703ccb4e4f29869600b230ac6150bf53c9e076858a9b4f1e6c2878c658ede1d524a9d24f02fa00b2492c15b26d10e6e1a2839b26ce0f9246cc8472865234607592988a4f141c29348cd8d7a1aec3f487dd10bf17dc396c4f309b51c6638c8d650d0a365a38cc68b0d0235c237bc8430f4e21a43ee87548de305840ff46ed80f6558a179c78905e51b3696188010c171d0442f459990f6379a264c34f281512c625881e6897303a466044b191ce274a1e8c41107cd0ae607782af811e02ca058c0b10546027a10dc21d23b505ee0a2953c820f05741d1813881474b8c4b7860c801b028c2ec800d010201f437680a30d9a00a400680810146176426c856320da05ec88e92090216075c8b140a3814605ec88e8103218a003407d821b2406041c157920b05160a4415c91db23ea48141af811f119e25cc419860a871b1dac36c42af82f6) (q (ReplayFast.packedGroup 6 0x101c6028299273624b44958903123a5dec15f839518860c6411e984d88de0c42c25c40d08162c22b9ec797104a5cf2a39d473062561262e785a10985611e07e9648aa8309acaa057a7912e5e9a99ec84726795ece42097b2aef7107cbbd577189da5dc2b8bc1a12e2d5cae207972aa53f211494f54ff80d253faa50c7632941611628194208ddf09c4377584380f21ca2c20c77b10b930f66148c3d098e30925d8c41108262ec29dad3b523a242f40d78fdeafdf20449d497dd125a20c4bf757dd868a5f749d4462b8cb660fc42b862b0fa24f9ac1fc7390e7e60f643487df0c6560ee1e58396b07322545cc583784d2092ac1ac7470c6560ce44a8db0b06313fc2c5582f912a354ac16c895192d60ae3d68f24b053225470954138fa232ea9adc76726b520064009412b04b21a4951886caf0f01fcc1242138426099a3b9c7732f0d0dfe039803b007201c41ef837ea4a31c6c36d4ab182de51245589250b04f01dc2c5582580ee1632c11c0a5202151261a2845528910fb622a83ec98eb31d45f05821881a103c5cf57f9904a5fe263ad7c718e9607e3bd87ff10b160062069800b03b10342048b22b0371284261549fa4c64c24a4f55e79006579aaf4c7710f3a57a2c0cc79d0f7d49f62cf951a8f231e4493e54898f365222c08c8070b9a174425f981087a305dc1e858178ba2175430d84c2a93f527c31658158e8e15324cdc83f05321d744cd54939082524ac09c4fb0ba9228e4518220b023049c041580fafee1a0ca45580d8ffe4cfaa4bc7a9292d602e3468d94b01317ec41292c8b00f1e7418958058b3a18442fc85fb0fa22094c01d2c90ba55506105954104455ff62ce97fcb00305dca3157ff8cbe5a4abfec6112b7d5fee0bb96ed8c8e5bb2bfcc4d70c015fde3c8868310c95fd639f87470f7d4fde9fb892eafe75a7c18946fb904a1e8c37d57f191560afabf7c991124d04f60ac813cafdb03143479086afd7109414b831d057d5fa61508332ad830a6c20980a5063a0f9445596c0af431f7c43454938f52524aa42c6bb290918aebd0885687db0d1441e81792e6618ac1f645498a32152498757e7821a0502a37c7710f7d4d6e20a946f26b621429fdc79727f55f9648a8362afc7140436b57e1851a4ae22ccc8870b3237babefc03d006e15321b2c365138952162d29484afbb091c495891d07295f6e0138180af9f56540a056b7ad6e259aa39d69f05c14fee3b597ce931314042c54887910e51ca1f6c98907d94b66096868102e24b649fd8626af5b20fc14c927cae3b144cbd6527d8a0e5c7292dc28504c91cc639a873124fa496abecc74710dd5cce22a834502f25ccabebc08f2d8d5f562d29272afa747940c04bcb8eba1d6c5e557d19002216a4e8d46d13a2536a83dc1cb20f55f3e38d87beaf9b1d2417157cb8ee20b82ba0c7ed2e82147431d568fad165a3c31957c98ee20b8a19bc281066d5d061a897408d930a7436457c790021dec2198858af8b05bcba457c3ab8e4c441f9874724b95f0641087eeaf7f571c9519310af7b1db442b496b872e248c4b55479852e0c6ca3c575b921a5d6abddd37f0e8e4c42bdcc4652b8d4c1e983925caf6f063486c57b5807600e41c357b3900256aabd8c82110e1447e26b88250f421be2837d1a7223e070c83757afaf5e108420f8b80a96f0c6ca5b49a18d661e3c12389a0af5f2fbc2118afeaf1f1e643b688590fa221a263fc68d1b1d2faebc78beb063630c262ecc7f18ba107468457a38a265e8a6edcddb1bc54e264139388ac031a34b0057ad8cc24dfabd5c8951bd15ea6bd4868f0d0e359abd4cdc30d0a35e263fc40f081231fa99ec79d26795e9e43f888b1bdd59663ce96588b4f17ec2fc85a709b55e961408332af4719849d097a18fae18cabcfc17f02fa4beabcec7fd0dbd5e6e4458de6aaa301ecaa8579990461194436579790024e82bcac409081a2c72a77c16f29dd5ddebbb8404af27111c1f457918a1a05e4223868525955e3e191832117455e360b7914aad3b10bcb4e5739907e204422183452e725d1ab9ed1e52e795e2e0d68fc097f72fcc3828bfaaf130a84ab7540b88ce502aa49c77b0186524abc3c03d00761b7ab4ec4672d395e1641085f693b70f3c4ed57838a3e02e2bb2c7952ec90966aed825926095e0609b85a9022935363828d4caeff1e74239577d809e4f74af08114aef70a5c18d82be837305bc0f781b8a60f4c1cbbcc74b0fdd028e27780a2aeef0a8421f530786964c1abbacf290fdd5dce0bc816f16ed5dc636284b4aedf07bc935576da6ee127abb4d76923895dae0ca8fdcaed30fcc8de57678216060abb2c50713355d8e0e7908caec3013402786feaebf0204130575d90424b6abadc44f28d926ae5f189ab1b8d5d662ed86e89357091c4d541b783de05c40db575782da5bfabaac20d04c15d4e41095c0aea31194a16574f8eee1b6ab1cc0772c715d3628c8636a4934924a65574b907e0d149cd881d24f95d26222829b07d1203640686e4ae8f110ca3157458d661e344cd57438b4a1fbaba0c35300594e76204939cae7f55fc18983a106295cf63678188ae7706348b75739ae6618ae495862b0e6226c2b9bc7212dc1228e47888a2acf30d2cb3c57358f3e207c37d5733907e25e44bf89b125c21ccc1f6573182f24b2ab97d1d520ce077488b5679853e) (ReplayFast.packedGroup 6 0x12c46f58b7f18fa07bc10198532ade35d4c07888f1bca1e644e7931119860f646cf8341078e46bc40e812d08ce0e5c6198921311f239c966580f889e1134c47556f8a921e941f9886eaa87220c6f25327a64e607cc295327854255bc66184b118fa0f641e38b7f083637e65bf82032a8512c625897c730ca37aa364c08f005912c642383492dfe10b4a1684410ee212c49938ab9156e37e46df86c91bda5d44661980f1a82142c0b68b7f0406191c0f7862912fe23a40f2812d1b3e208477894a6b01f1b246f6842d09622ae43b88ab7264e37e46df931130d91b262588ab90ee210b455b93271bf236fc3438349108e12c455c8771085a2adc9938df91b7e35045bf86472dfe0a84b2982311bb205b4c4a850b285a1104314897b114e4e0c4e988650f2630cca4d86c91bd512c65bf87991bda1e5c6ef88130f3635d43ce8c33285a1104b7f816d09614c9e3b8842d285a5bfc1a482a1108e2ae455b969516fe36fcc078ded2816080c0f7932701863b7c2118deaa64f30cc8f28da701ae35d43429326b01f0d244239895313637ac06185430c7a603ac4dc86131332124c29580fa85a5bfc55c8ab72d2a36fc220816d0542211c6d392f71aea1414c0758978c922dfa258c1ef0961621e2169886b12b204c40a8ddf2b9e367ac49c63d0c52142c3348d40ae872114ba143e587ca62442218cc2b12327342228c32b11f30ccc46c9cd1985622ec108b3d08463482c44c807007600e41c256bd900e01cc01d803900e25af2c43c80706925ed46fc489f9192227c02a811ab10b113ca4358838f9a189ac40c59702f218b2c3ed87d0c594d760bc850d250a238c98492630c5a1f349ae587f87f6574a6fccdf92dfd61f64bf88e903d561ee3cb86f8a9331dc4a4c4df99bf250b2c3cc7bf01f2162abd2c0eb05fe5e926b8c6791ae161de0ad85fab0eb07bc92958738fae1f442fb5871830a54bc15082e2b0df0a946d3586d8ce21a046cf586b8ce24552a88c8fb11e25442c34c4c724595adeb5b85e8b0cf05c45ca4cd999b217a2c32c88f1bc9179641f8345025a20742f2586381f216329f5c68127d561869878d82b0bf223c6f5585d90f237fa982c79d253d37e61fd93512ca6089c98247b98f721d5238bc87b1bf1163e33f858f1365079e22781e68e171c2c3818dfc8aa3154438b5855812a5022c27c4f509b95abe04a8180a46f03d419e4d1583de344e0b891549a231404b574d039a26340c68a89651a2a1db491b8d10b05f13742b54d13912e344a9b4c519110134569b48d14a97b167c32b8632a6d3222c689523f904248ee434873912c948de44a8d12860b25742ad42fb83ee121424c920f092e487c7b58f69060a01dc0ae9137246e1c84b9187bb038606ec843917d19820becb355237890a125c90f8499241e1244914828d060a057489b81bb22fa0b4cc27923b11063dac7b49237297a0dd4c1752378862268c0c24305890a12649078497243e0a3418283e086eb03ac468936901a90c162428497243e12449148499241e0a34c278f6b1ed20dc41ba830505a65f1c07c985d297a0cec3de87b5247e234491b9855210d61763d58883111e0cec9ff8b9eb0b7223c44a8b9ab0af21e443f8b9aa97b4ffc19494bd172d0c1624284912452125c90f8499241e613c182833527fe615cc2ccb9910fe2e52c2bc4850932483c24b921f092248a4c278883112a2e72182c0f906e20dd4146984f06660c1484398550f7a48fc3dd9237a3c21c0436c9236b0ab012c0e19136a46f61549b7808316f213e491b5855807a27b491bc6c5246d0c167b58f690f764f4c1825853af4e37ac43c8decb0a313ec01e804901d6061ac27c28d309e5434871584f831a06848be901330830b4493f523b890a125c90f815d226e1264907923b037645f4936982f8386421a91dc485092e487c0b5923b0d46057489b80770932483c7b58f69092248a49ff81ef038606ec843917d05f633045c185752cd60b4c390582d88626102bf9c16125495cf6bf9973cb00b0d5c20257f3912e60b4ada8c80afdf02e405d96a32dca539c010807702524ef2bf2cfd5035e42cabd5c12d224d5cf64458c9cae7310bcbe8516d81725a8c15584029bc7008403b8128938b1ffca5f4427a8ee109c10e97e51389310e2cb867d27491fd632b969286c7310cbd38c4306c61fd443f984b1bc61db444b93ed13462fc46a28dc305324e6c0bb92189bc7310c43f88972f551fd643f8395912e2e0a1b1cc4310fe0d8c3fa88972f8e32021b1c77b01861ffc4208c430796110c43f834507c620441c58897112a4fb442b97c713462e0cbca8de90c7a0f646408dc307a205dc4959739122a24742cb8363072a368c10c823d28e611b461b916d2fde5cf46f154738f3a0a741949472ad6b1e7414e83292fe60b8a90cc769014a191cb5a4c4390fe310c1e5844307c60e2cc02843b07c6222cc108b9f08de48640f796fb253a46e2c02c87f188660841e5844307c60e2cc0283d9087211bc90c5805911621fc6218af515e62e7cc1083cb08860d14408982f1ba6167c32b927b289224ac48e8397072a04ac096823d1b7259e4c0281252d1d60be43f888b18862e7c1e5844307c60e2c3108177173e11bc0c281ef22da5be48a64c43912a0f2c221887f068a0f8c408838b2b6a4fb44b29675307260bc39c87410ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x15a4619988d125e003468383e518fa1024ba3816f16fd114ebe38bec87cb114c497800d1a0e5f1c5f6829908160f92229c00d1a0e114c2068b7e88a700346838453068a330c3e198911bd91f0e2288453801a341c1a28cc308a637b41e88de5125e2734619829b07d2617c1e88de5001a341c1a28cc3139a30cc3c4829b10460d0c63e87cb107e5f1c5f6875d116a14ac6a088010cc22dfc0bb8dbe8a57141c2124453aa860f460068d0716fe12c46f584530ee224bcbe38c7d0686268c6df924b07a112c65bf800d1a0e24bc20784b12f8a30ca258c00d1a0e103c4249853139a51246614415882a1d9c14c892f139219240bb88510f860faa229c92f17da0034683939b1986114c61989cd1bda49bc5bf4453925e0034683939b1986102c4878905053215a4222831b2e9231f4403845330a62dfc0bb977b1b7e4e846a04453904651b4212d30f1ae90fd622993a9048e4e4c178431d851608d2154c35505521012006c3f5198614ac1e38c7d1d5a0fd418e8ab7084a5bdc55c852b078a330c1e38c7d100e0e04a1f944709622fb4619831b001a234614380f906650036006947d27b114ae212831d1572100c155874d0e921d041ff84b117da2adcb7b8c330636080c1fa884711a231f46fc96fb2222033c756800d0a564692756c31d09623ab45f64df9908e12c45f6831d07ea080c2128ab72dee30cc18d8ab908061d043a4874d11a231f46fc8ead884253646f54df9884a37e2468c35908320f648b591f5235a23440de9072957312c45f6831d156e1094b7b8c330636080c1fa8cc306ae0d2463e83d908320f1c8b591f5235a5c8c0dd8139224910961fa8cc3157231f41e383d9156e080c18e93e509622fb44238b7f087e07bc76d91af2292119c1f88171186636fc18d91a3066a1e643b688d108492ae655b820307ea330c18e93e509622fb44238349085e53145bf8deb186607bc41c876706362ae48a68ead228e3abc1f883350f323fc46d3929f1aea521c6df4ff196fe0c742588bed1a825b940528fc0957312c45f6831b052e0c749f281711b7e223c2a48de51aea1e64a369311121e623c6cf4ab7956e2ae4ab78c7c9573614c6f684b117da0fd466188831bca0d641ec83c7156e080c18e93e50eda2dfc0f79149235e3b6c0b8847307e236fc3ce933d253e147c6a080b9014a3f5255bcded07ea0c744418de52862614c3ec933e93a304b489143f589622fb418e94c718660c6c9f28b7f040607bc1fa8de5066a469c23295ec87eb2dfc0f78203063a4f941fa8dbf02e245342328ded0d0e4552483c50b301d0fd618e83f50fd21d2c31d43f596fe07bc2588bed083e080c18e94c718660c6c14b834f27ca0fd420284651bda1e4c4e8929f1a820afc47f8ab7120e4c342124ab78eda614a212d29f16fe12c442387552f0610924e8c7970f36377c6ba88130d1e2742212c4b117da211c3aa929f0a3235046ba80a529d10fd618e8ab9156e574a18ec31d07e62dfc2588bed07ea3504b5180a516fe080c0f7841f1fad0fd61fa83f7a80a36fa18ec31d1bda0fd46df8b7f156e2ae40be817f25f64f942588bed108e080c0f7841f237221e41fb8deb085e10943b68ff10a26369c99e96c31aea53546194ff196fe07bc10193e509622fb46a096a3014a3f62435c8df13910c769f2831d0f325ec46cf886b19864c7c0968b7f04064c92435c9cf063b21ac2588bed1bca30cc18e8b7f27ca080c19a81ef234d21ae6f284252d3a617a212c3f51b7e2dfc2588bed18fa10946f293e5040607bc19191b9234e10fc93f87211fb24a94052914f0cc23502366c807070e0e0c144944c8a5714ac08381392e464f5a295c4970a565bec888911d038641b2295d073038644921fac52b1bda12c45f6884716fe107c1fa83fb07e6119c1018c3303de3b7c18d91a5066a49fc9368fd720b602940628d411b4e35d21fac52b1bda4ca42958ded07ea208c66198231bd612c45f68b7f083e4f946f283230d9a47fc2178c7d07b20f1c8fb46cd8a5637b41fa88231986608c6f58b7f27ca12c419a927f0e425cdcb4e92a5258a31f41e38ffb21a206848d743f5b04637ac5bf852b1bda4f942588bed10d63794191920d0c7a191c3668d412afa0fd496d833530de431c0d281af234e0ae47f8586f98fa4a8412291f7077a0f1c661520d89622fb42958ded10d6379419193e5313a627cc37920cb13f608c3348deab13b12c45f6852b1bda21ac6f2832316fe4f946a096a3014a3fc4c37d2db0669608e5bf852b1bda1884424864930463504c37888f10d63792c37c64909622fb43b3841f108e1f74410881f1046367c6ef8cc3313a25ec4538991139221443fb888f1bb237949dc870124c2249c6ba986f186562764108d9f0c92310cb488d74b047148c9f284b117da2dfcb51866b304514ae343852a93430a5c18d89a08a5714ac5bf44bd897a1752295c86102da614c295979d8a166252295c86130a6220c6f295cd18fa1db42588bed312a107c3b48647014a603c314849912f62554481852b057612bc10c821d2f3a3762c4ad3ed1a81603e32386292986494aab7c42f30a54bbe3c692ee9363165c4d853e588a2603c6f653278ca21d949f244b1a64e10c46f58b7f096255bc6df820303de05c4c298c7d301e223c6f289cf19860f641e391af07e64522ab7d3270862) (ReplayFast.packedGroup 6 0x5c4c0743f783c62e5432183f6884b078c5ca864302ee1034ba4892f0e56229c70783f78c52142c4914397872e113c61f4397939a113466a431f8cde19b417acd8327de36ba178c1e30577224470741e3972a00341fb8dc90576345c0bc81e31926201c0f98879081a383c3e386650a86300465d82992432353a15dc1e3192600341788e0f0cca5ce20f1c1f30e36003433287ff172a078c1fb8dc903e61a1cb3a8cbb12ca332c2038d4f0ef637dc28586471802087431480a512f625fc48188e12d5a0aea178c87903e508fe96485f88463142ca0341f39c220bc468b81f303eb4b5c61f41f38f8a38441788d1703ea07cc66a41f588ca08c20f9c44f001a0fdc6e48daf0d02165c5708add071651fc096895719260f641a083c7072e247c48d8921121a4c24473896928d217a427384c5084a14140f481f303ea183c4b792e3047e0c7c177c2f50e5e0bba282c00d07ee37246d78681037a44aca7291b4884b00341fb8dc90d02165c31681eb0a0a143405e84251b05255e6d7812d089e00341fb8dc90d02165c40381e3172a00341fb8dc903de079447193092dda189c6a786491976383a0f1c00d07ee078a3e2ce11104261843e282f11a2e3844006975d187e03141fb8dc90d0a14342278821122204acc33987c8f8b00341788d171c225d7461f844f10420fdc6e485950f8a1f343088911025626546c1868512ad2656bc284c50f4a56fca598e0319aa091c3c7959b0dd1255e2ca800d1c220fdc6e486112f0a1314410891102560bc468b975d187e113c062949112c223a4c3381ea85e3384400683f71b92111c1788cd5104608c42348c3f261e360c342935d03de2e52493c4470d0a4d74286829b02f25e44316848d2eb625ea178c4471c22249c707840f001a0fdc6e4817928c624bc453838b07c620f49d397bf1c06520c6d786b32d364fac3fb8d4f1bee1dd41784927868a0e2c223800d07ee37240bc83e3274e6094bdf94830fa236bc65d85970d0204b46a7949f0a16238c48d862d03ca0e5c4bf848925c2518a1fac78f07e9248e9f68d4e8f974e9c701475b866a483a215c767085621421fbc65707ed1cde0b78b948e3721e470743f7a7ea383c1fb94bd0a32360c3a388692f764e9c3ef88231b5e380c926863519aa131c98f868b025a44f2118c861104608c22adc45528d514aeb3384cc8a4f143462193f10ab5114e0d09006889306f484344258f4a15aa1fbc8791c210f464118cd5104236bc4048bad1c0621bc9ff87810f4a30fc6c1844b048e27244ca88a912464e5c649942d270e3002178c80309825f8c9dc423190da38420f1d8671b9100369f282311bd600346f2876d0892268c6df400dabda078c61983f71bca0c843c4800d1a0e0a6c1188deb089236fc41f83d118fa15a449692e1121a0bc4bd193a71a82377c3ad86b3048e109439b43d187ee37941e881e318661e241188deb16fe11246df800d1a0e20fcbcb97c71a822f2c5f696c1014a1f2c1a29631084b330c411852a87a308c46f58b7f001a341c209841108a5078e0068d0716fe05bc3d384491b7e0f4447389cd2622330c6cf812d084a07940f1868b017a4e9c6ba85190a9249e4b94845f89e61372212c1ef16fd0fde2248dbf046237ac1f2c76d134508c61188cc33132208c44793191bc908c61fb8bed001a341c5bf816f082e0f444ab9449125a4b844c889cb13aa30cc22f863d1bda35043b2932710a231f43fb8dd90eee51ec11895710e0212bc4938ddf0e3637941f28527103e10926f6c00d1a0e2dfc0b789d51866117c224865d1b7d27565bf800d1a0e105ca2492e1139624ac48e834507ee2fb49f284491b7e0a74c4d8ded0f4e4c446cf89c1047a2754289877d0ded27565bf800d1a0e105c6a087650ca24c9c4288c7d0fee37643bb823128e661921fbc00d1a0e2dfc20b83d111be0fdc6a080a50ca206e21fbc44907ed272640c92ee9263201c422874b0a3e5dd2432c8452ef218ea258c807108a1694410930688bf0034683829b27ca11246df89a7125a4b8448689d508be37b44828d75018a1e5417b82471bf1117e2248dbf0f265204258845e9027204c4324905a4ce1f7c98748b590365f72224c00d1a0e2dfc0bb840d120a37b42248ff11b3e431c6ef8825116a31f4a65892b25c224744ea89c92fee35d426b87a10dfe08f49cb8cc3266630cc3c9893093931f140068d0716fe0f4445397fb1392350245ac9051bda550c40388b51bd61db442b800d1a0e2dfc0bb89051bda22d46f583d1114e1a1cc4950c7920a37b40068d0716fe204c3c5840d12613fc65bf8597116a37ac1e888a7001a341cbfd9894920b3fc439c89052622367a482cff1116a37ac3bc8d41001a341c1e888a70b2e2412836c6850c513fee14d946d2726495a7f8c8b51bd65e7445a8deb07a2229c0068d071ff63fc46ba4ffba7de367c2cb83d1114e0034683817930da18b27f8c1790d0a624c756c7ff10ad37e69d38dde95731ffcbde4ab78b2e5d2a4e4c8b527da37aa45ad897313222d46a083d1114e223c6f295b31b3e310c2b78d74916b191428583d1114e0034683817911692416bfd8b7e916b4fac3148d9f0d0a4fbc6ba47c38d761ae439244b18d1a35d49348d9e87cb21d46f643d187a212c46f543d187a237941f295ec88a7114c63e43e5925e003468383e518fa)) (q (ReplayFast.packedGroup 6 0x377e44c8cc29b930a149854dbf8d721aec03d80790e45367635d8d9c9b5f3d1c24a8f369b3f584477a4d9d9b0e1c443818e0a9b0f1ae435d96cf1bfd360e44c81e29aeb1ae435f82cd1ae70a1c11a4d05ac0e390a672c3b10629330e6728c971986346c39d949b1a0933961ac8ce503f61ae46fd86bb1c0e1c7c17887051a0a3c340618d4f843a3012661ccc319cb324466ac6b91bf61aec703873b0faa0bc438289dd1e8e341442b849716fe3bd43538de89987330c35c8dfb0d76381c66a898b19c9350678486c51ee5345e27d85d09a0f0024aba498b93160a3435c8dfb0d76381c38f82f12a1a1c147448d051c86030c19e80f51dea06845cc4ce587c61ae46fd86bb1c0e339438f82f10e0a1ae46fd8d0703f6325c786821d180a030c21c4d079e6e1d0c3a683711e1a34140618c052d920accb9f8e429a0b0bc44458e1299cb330c35c8dfb0d76381c66ac2f10e0a1c7c7b04cc38816103c60280c31c2532562a780d49927042cb264c918d721aec38f4c899e7a3cac2498ee298fb39540e58ed898d31ae435d80790af21c8a61fcb9d099210bc4458b9e9867223c5cc4c018f42135ca9e4bed90fe00325e5caef15e6222455f4b958a021f0a5bfc89711320bc2571c32d30312b86570888b1c192b86382888b1c012b7e2ce86110ffe506a56ecc9b19121c146484a87973a2e2c3828b92950b1d043a487be83c7078cc148e1483c7223c44581e293ab140439348878f3a4f322ccc9d5110e2a142cc49d593aa0032542c8931c252756a3a8e14934f614c44297a7112238524cac4ff26c525be480890892af37bc44c8e1292475ddc1ff48b78056096c26d47cb91162bba3e3c59d0ffe49ca3c2caef11162bca397c87f0ceb21e4575466f86360c8c51544b18b3a4c721b2c36510a10f460c281810b3e008cb474397904216943e2435580d201b430f88210b3a1f1211fc03b2d2d003e08f800f044505f61cb83d10cde05f411f93f51b6219d43448de724f6361211fc17d0e5e36ca0bec23f1c2612c45738ae90b4a05f41a787ff0f0905f63ff84b115ce2ba42d288450f8e37a433c8d8724be05f40bf92fb06aa1fba3e3c5a5108a196c084937f0e9644fa258c7d109620bc444b8de8847f08fc3e38519110219ec6f347c78cf61a3c6b9423f8b4a211432b927b297a18443a5855d100e0d24ae797d5047d1576a5e874b0ea61cfc30886570fea16942ae47c58096013c3004785afaa5e7c432435586aa49d43c0466f872e0f4443c866e8f031f8495d466f908a167c3978db30cde201c1a495cf2bd6195c93d86112db608fe2e885cd0bd208fa337c72f1b662b9c57495eb0b3e1fd432b94bd0c2205f49a1873f0e9615762ae85d10b9e200c337472f8cee1a2c6f4927b1b0d1576308964b108a091495285f900ee1572337c6110212592c2d284a300fe13c495298730ba10f461e883971a3621e468c43d1872e346c1e88cf10d124da467243d187a21ffc258c65b281a4dfa1e8cd05299e0e5e1cb83d11a0a19dc33c8cf127de33921e8c66f072f0e5c28c83d10cee22043d2931105e222246d843d18a32220493d862d1bcd0e5e1e884b10c5a19e4345878110420e5c39747819b6218ac6ce439788ce4f8c0bf817d07f20fcc232861710420e5c3c088070ffe2e5c6208c95018a0f1c20d83d920e51e0602785a5108a1fbca4286bd25f601d426d47378f0221a2397d3e724b912c65ac8441096218b46c244b1950a2a1c3158d73040619dc6af88212e3a3494326872f100e10bc99a84b08e5f19dc6af85a503de31a420d865f2ed218d21e8c72f2b8e0f4433c868b0e6e36723c0c74729791cdebec94bc87a30f44b4886771abd0f461e896911ae50f46b48862b1b0a21b444583d08e5f1cbcae38cf08e5f1a2cb488ce48e37225c178466f8c563464316c88b05e1158605a80bb0ee202422aec4f30ac216342ae87548bd3040ca3e43f78ea61d04bef42f58ce219ec6e842f183ea353c9f682f083eb07d417a862d18020fdc68b81e30d2217a40fb8467187e0cd418d8203235507d63168c010a460fdc68b81f51b92078c3488ae315be5ae417a96a3172a02940f882031fbd18b61fb8d17138a0bc217ac1e30cf619dc33c82f51c21109620980a527ee0c7a0f2c1e5084917a6a6981e2884b1c6c70843f783c60794a6943db93825a8417b439790421694ba996610c010aee0fb91ce83cb1cdc0f182bb187e1e9c9888daf0cee273466a812d08aa07dc0f288e324c6518c2068b9485770a6c22b8397125a24341ed931127de4e9c3c08d831c06031415d82f7048e33521edc397125e239c495891d03c636bc33b83db261e360c0fb873725090f6e411881f19aa380c123855a872f1f2c1cb8cd507b60aee0f18823261e1a4415d858887b707d46e4839719aa208c9878d83053603140f1878f0d6620fc6d784c707ee25642128d4f0a0e0f6c3ab87651346383a212c457053607d46e492e927da05b4707949d07d10fde33c85588577078c0fa8dc92f76198415d43978f1e115c14d81f51b92078c12389a702da15246c180c505ee242c487891d0f0a156c45b8daf2b76353a18fc413287107d60f194d303c60c7c5ca8397084a30fc4e68cd503ea345c0bb83453002489c4978e0f114e0fda0fac1f5084b078c15d84251a2e27146008923172a078c0fe85058a16) (q (ReplayFast.packedGroup 6 0x80c4438bff8e861cec3df8adb8e1a57da443c203110e3bfc6614a87851e1f0a443c22b01861ae435d90d10d862a1c4438bf904062b6c0fe870f1c1d2fe611595b51985221e39d822b0faa330c868885701862fe435d86b9150e1f743f486bd1bea37fc5ff8cbb0aea161435296e5110e136c6bf85f7014a38dc2638da897ff225c56d4bf98d721aec5ff8bf895b71ae435d8dda910f1ae435d8d4d1a951b0e35c86bf1ae510de76c82b11dbd08ae443926f15ea1b0c1158adb19861d0c35c873b0d7e1efc14694f717560f540b18c9d086e53d2939c6571ba549be361822b15b6330c937874d0fd61ae435d927305221c94926950d00da140c782926308063af44d3888b1a3e1fa43ea85cd173a195c0bb8dd0a4e71d0c39d9273051a1efa939d50d1ec2108c50692638e9a1fac78284033115493635c86bb0522498a21bc0f105a261049268436a4df221c93786c30456330c80380f105a2610488894c7087549be3618adb19861d0c3f586b90e761afc3ea8f61083a108c592838729ee1efa926d4c72221221e115870d85222e52361c22b0d76221c38683d30d860ddc93785cb249949be35f86b90456221c38683d30d8608d4661837129322b6c7b0847924dd49363f486b90d761f549268724a4df11c47b646c38456221c38683d315b61b0c937950d172a49ca93ac88b1aad2f262078421179149ce7218f0d1ec20adc605840f179149be36188870e1a1fac3ea8387110e10ea931c4fd0e492eae3c2936f134d1b0e11588870e1a0f4c3f4874d0d721cec35d87d505ca0dcc3618baa9bf31fa43ea85d29bdb222c68f4bab99861d3439d82e10652221c386822b1bf20ab41ac8adb07163c347908ef729f2082c47588f504922eac1d1844f1ed92eae3ee87eb08e20f0a386c22b15b61d3439d81fb0e1a4e4421b8ded17563d8288ecc491c07222c62348879c06221a510d3991441380e0f7911c910f08ac6618e03298e1324b3f8887253a08ac56d87e90d721aec3ea8ef505221b0e3618724a49b140c2e94887865a03b44434e0384562b6c35c86bb1c06493403d968301ee3bd2926c2ad2222493421f8371253a49767118ed905663b52926d29d1c463b7c15a8ed89c07380c88ecb9f1d6f222c5ce4e0384561d3439d8e03080e108c20d8c0b193a0b941718377218e39c40d68e229c0708ac3a686b90e761afc75b90c71c0607ec144823506e20b8a863c1672da9380e3a6873b05c2380a75bc22b15b63bd476f8e03085a1c32701cc0b187f222c604422ba18e08acafb4b4d9d6e3ae42498eae87773acc75b82b31c3d08ae863822b1c220eec3ea87eb070209146438b25193a108c88e8ede87773844863822b15b6330c3ee87eb169a0b446fc83bb187e10b41f982451c064ecc592524ba75e39c2701c7bd2c3930fe6618b4d0456380a5a6c43b1c22431c115938f15b6330c3ee87eb0faa30fc21f8385169a0fcc1dd828126152d3608191e90e9a1fac35c86bd080a492c92693db29e64d04040828f0ade3bd47218f8b09864eb47bb852516994936abf87bd1dea3b4c0de8e6aa49756a4081924b0a825b92925d1e927b64d0492f856f0aea19aa90ccf45092e3bc261fccc3218e2b6c21f8c3f1dff07bc3de8ef49bdb1ae46058c9d1a42102c6f68efea18f431c708920d82b65b528fbc31308e144fe03d80790f85431e66187dd0fd603dc8638ab3077d431e3a186b90e761aec3df8501050a1c92784cf331e120acc71d4ff19e463bec1598e2c9df309d413c8ef89e033c0479e835f1cfd08ae66187430e7608aca8c89350f7d08ae56d8cc30fd61ae435f87d504560e0c7f88287046a0cc437890c6a0db143483650c7a18e2e5477a50c7a18e447624b8f3aa18f12245ca8f469fe3330c803828b172908ae66187430d721cec35f8d7504560c743df422b9aea330c3a1873b0f7e08ac5ca4deb9df21b147964add8a7a130a26ec6bb0d7a17bc26e45518dc6154256dc6b9218e1ae435d8adb15c2382a56dcadb21a2384435d8ad9271e330c3f587d5134e2b74a8c8d75050e0e0c0ac936e95bb447435d8ff115b61fac35c87d51bd60e0477f841d15b937ae56d90d1198644fc56d8ff121a21c147088cc31bd61aec35c8add150e10fc12281ef066247da6f5c6bb1c221fac35c87d5070a37ac5438159095e07bcb6a8e0ea23b3fc456d90d10e0a384466182190d8a44746f582190d761ae456e821d18120cc4543824503de47de55995f89bd738443f586b90d761f541c28a8702b256a40f796d51dce171cb6d8deb1dd9447610c8ff115b643443828e111986347c207911d227f10ec701c7dd0fd60ca419782d12616380c1dd511d84321aec3f586b90faa0e0479d8add048a58ea868c7011986401e3a1873b0f7d2b6656c870515dd35366a68d5695b71c0466187430e762b6c3df4bff98121c145ff4adb851a3fc466186bb21a22b6c4d387cb26de0f5480350d18d72431e35d8ae11bfd2b6e56d870515e1401e3f486b90d7a1f549958c5102d6058c2e985d10cc6130a7f8c6b90d76380470687051c2938463ee87eb0d761afc1de89b52a3d383eb198ed49c071d3439d82e1065211c26fcc74d0e760b84194832f261537be5cf81f11bdd37de584821d171537b6700821d181537ae3248dd09987330c6efc6910e7625940f14cc39986377c6f2c8950019) (ReplayFast.packedGroup 6 0x1d343f586b90d761afc3ea81ef16120e149458235062601e403e957f03fe4ec2584c37b0bd22c24abf925d169b03a43784b098e861d3435d86bf0626098c03c807d03fe2d3474781cf1c9926062368b9f06ca32743a687430e1e4f2c193859904561fac39d87d51a4210ec4c0838505c23c14237816f1d8126063a687430d764a2cc2643fd8e861cec3df81e286cb1aec11586bf0e9a1d0c38783650626098c03e807903fe0f1c2cc95f31db50d961b28701200e361a1b2c35908da0c9c21f85990d720d945c583c703de26041018eda86cb0d64236832707fa10fc1a084070b321fec5848203078e3b6c6f781f70ebe0d945c14b0986b216641e389818e9a1cec7a3893505c25a7c2b6952087fb0d643a687430e1e4f2c2cc822b0d761afc4c0824507fa0c4c131807d254a0f1c75c43fd95c63b0418583fc95c700e435f86bd012a0414016498186b21c3c23683270d721afc4c08b0900fa08dc571498186b2166411587430e9a1aec18a831325162602584c74d0e861c3c9e5846d064e16641158bc916122ea25e4c6bb02722f2401d928b25f602541fe4bc99e0258dc1f996ae975354841ac87430e9a1ae435d86bf002e0084068807904c608dc94983112c6e0fcc21e4b0986b21c3c236832704561d0c3a686bb01962b8c94583110b3210e40ff83f316992b8e1ac846d064e16647808981ac6e240e1f984388f5f1d0c3a6831115d23db2387c95708da44721b2c193031a0d92236c70f08da0c9c584842f01861ae435d8d87079637fc68f8c091c160bc43b1939b0f060c8c49689810f5d1c3e23683271612255c21780c30b320f2c6238d1f18124e6c49689030e1e1ef45e4470f818630242178d1f05322e7457886b91bfe16643f59889080e1d0c39d87d50f7e2b8c18c8d7506561c3c15f83851aae125c2be8d4f02c2020a236c327161210bc2cc87430d721cec79e8ba908da3d1c3df8d750e1e583c64b446d885e08ac574846d0b321d0c3a68c3318771ef41894c3386022f225d4cc910b323d1c6ce8cd496132c245d44bc98e761f54afb8b1304052ea6061873b0faa215c60488970cca2fc2584c6b90186166435f823916123bec4ab8b9317523cf41938bc9187630cc8034c979a1e0d8c6ff4c3b8d721afc06182390b3208ac3a1874d15d230ec7f8957f062530ee35c80c30b321afc11c8efb18670c0472b80c30b3208ac35c846f07e637dc75c81ef039e3b6c9068e9497931ae406185990d7e08e477d8c9706463c8c59285991b3a3d1a5d4cc3b043a2ea25c9d73d19352c966df96d296130f1c5844b178342389a574c6bb0d7e0a141314327864e166479d83c7045616645748f3b16130f2c64d4ae98fd63cec35d87d507020e0c9458b92864f0c9c57480c32da22c9420c8b0895d32ba464e841b173d2ba6211841d164928d67488eab0dc63a821feceb51d160e4475c432784561aec3ea85990fd60e0494589570e861d3435c86bf064e01ac0248a35046a0c4c06183291b062ba2193c5990fd61f541c189570e9a0c9c20183fd1092103c5e49263183a52644478d1a87fb1fac3a68957064e100c11586bb0faa16641c0928b0e860ff460e8d2101861b0cc264327962e0c9c1fed84b01866082193c7eb04561d3419383fd18390c9e2cc87eb31121f541c1810525f6025411586bb07024a2c3a1874d06261b0c19380c3173e17a437881ef1bea587c76b4b178b321fac3ea83831e0a108c2108b17161252646194b938bd235324abc6bb04561afc1748267172611b478b85991e7a0f2c4ab4dfb878e087477d4b938d761afc11582e904ce2e4c2398f16972737ec174859904561aec123847317263cf40f783911dc6483474d4dfb85d216641158dfb1d3211cc6448f2b2bae0bac72d4e9984560ba43a687eb08e610126fdc6bb0d7e08ac17482671e1e1aec35f822b05d2099c2cc84951e2137d679d8edb0346590c7828e789a9b3a641c88f1492af382c66e8247188d16666a6822b0d721af42cc8dfb1bea078c2bf895700fe130a703c73b12c937ee4d38df58b321c1c11595689baf375c7744deb8a9e4b226c3cd9d1b0d377e27484e71f09376e35c86bd2c55375e76b86e31de936a627684ef1ee1262e35d86bf2bbd255e3a1873b2dc21efa2cccd4d0e7616643a187bf051a08ac4a48d4d0e7616643a187bf051a08ac3f487d507be058c2e945998d721afc2cc82891b5208d2303c28d240516666a685990c0e255c6c3898b1ec1361e35c8dfb0d76381c38282f092af181c1468ddf111e255c06192028c0f08ac3f4873b0faa181c1ec81e310b20dcc2e946079b5235346c384990d72181c6fd8d4f03c61cec3ea88570d4e080a303c73b0faa2264303832310ae1a945f84d878d723cdc6f58d871bf536a606181e29a9f383c77a46078932223c3d689570d563bd22ccc22b0fd61f5420386070faa1cec20388591a9e01ac14682830b321d343a18313062200e420387430e961d343f5873b3116100c082935129b916663ea873b080e2164115874d0fd6622c1fec47307f9078e0f186910b31353e3ea840704561faca854c979bf6353c64b4d7f89323b9a6b9c6b90d7614046eb4d4d8d761ae4148822b2ace1c925fcc379016508ae1158bf9072b0e545ce4cc38a062a1a443c897173908ae1158cc32b6a221a6a5d24b0342063c73748879986)))) (q (q (ReplayFast.packedGroup 6 0x117a1c9cbd7014a34aa103c0110b7a3a020fdc0111d0200e40e381cb1d3e397c0258c9282371afc35e80370d91029e14082ff2615004600880a71dcd00460088f3f0d761afc08d8f2d0022125479f411b878a3c644da8ae0817f03dc55940a78022125c79f401180223cb46bf80f72539004607c801117920e4c0d081a51c6a087c7b940118726004446381170fd61ae435f87d5014e38d401b808f29ee61047818f4d070e0d8461f8ee7029a046c07d80fd25f6012c74f40a781f22f245748011117602fc72f8087014e0ab407c828d06661d0c3a68b93040e0c5a05fcae903f635cc7bb83930022231c02480bf012a3c0c13b90c71dce05345a2811b055a03ec07e92fb1d3e01c48f48b9502725e94174838b17523c62574c1fb01f20e4c00888c70fba1fa402c80e101b6046c7738e5f01f603f40b380951d3e4b14068813b0d56158c2fb41fb81f207ec0708bc883f703e41c9801111761f743a181fb014e021c72f8f7510d208ac4318f630c0f0c0465441fb86b207ec7818d731eee09dc5748031055a087430387ab1776050c0b58f711b5220bca814bbb86b24caa1c9cc5717763b9c00888bb1d8a30cc71a819507263cb40b380ff118e046c0a88f710d564b1262bc01111763b146198e35032a0e4c62b8f2c8727038c1c9963e98af2eec7738359187f059c9954bbb9d8a30cc71a819501fe004446388bb029a560c61f811b055a0e4c7a683591e5a0a3407c8bba98673b1462b8c3295d30114574898b1e31315e0798011118e558435586a91ee24b9c7b94c3f81fe0044463819702360d641b081fb1e0530ce0798ec501fe00444638ee71d0a053408d835903f63c0c1b08f4d1afe3cb414682d117770ccc1ec94c708692606077929c91a703a494e43938d721afc15682b32a2e3c0a103cbbb037a3a7cb8c8ec4817f0124146801111761ae435f803b03f608d4a7b837106b20ab471a8f4d035a2d14b1f81451d8a324c74f40118022262c1d383a11d3e26047b1401180223c641038e9f028a315c0188045187e22b406c839305d203644a384ff09e614047b88f6f1eee177c37180bf099e325472f40119e32081c74f814518ae00c40228c3f115a03641038c3f1d3e3c6447b8947072613fc27985011ee23dbc7bb85df2b0a1b8c00884cc87273c641038e9f028a315c018804511a630fc45687dd0fd61f8c35d87d518663dc44fe93df1ede552c1c98f6317763cb40728bc898673c641038e9f028a315c018804511a630fc4568c3302d603f40a2812f07263d8c5dd8f2d01ca565c7734c3f9d3e1aec35e84e30e1a3ddc2748f6f09b6158c7ba81dd1cbd26060ef8f74840f081c796815d13025b82103c7430e9a0c6461f831301da26040ae874d0e860c6461f8313027e04e40108c891e3209b402280310d721aec1038ee7029a3242103c15d13021d343a18319187e0c4c09c802101a204fc3ee820699131f7406c80e501a23b9c103c563040e1aac9c54c3f987e036407180df1c6a591472f4c3f9e3209b461f8f19008a00c435c86bb1912324645684e3172a5a0c7bb4c8982ba05340ff8ee6987f01bc03c807b124a35fa4c0c7dd0e8630fc1d189811ec5315e13682711e5a35cc7bb4c3f8716234c74f814501fa04bc619cf75182b176435d86bd0bba17847b8984f1edd2eee5dd8e5f01d60c046548ec503762f2694e8ee69777070c8638ee697270a3435d86bf04c653c498583a705fe3d8c74f81db1cbd2c26022827111592ba602280431e320e9c74f43c581ea0f141c88b92878b2ba407a823d161207fc78183c50fd61f540b0815b1d020e14a8f835f18a52eae2808a86975301147819629041650725cac4e31b5213a426e8f6e87071fac3ea8d75070654625c9cab31d3d2e2e1688334961335d42458f4c95d31ae4a9388311eed2b867b187dd0e8626067ba887112af218c11547af8e861d345748ce51b911c5e06e80e51ca91c3e43f88851bb1166643c87171bf911b61428b9487fb1c1438182f0864f1eb417843159d26040c73b422b8456113418a4311937e10ea115c22b064e0c5422087430e9a08ac188836507fa305418b86b9199a16643f587d501862eec361870f1df608742428c571db60e14598957f02c211b4716470f88fe0c52236c0a5258a32ec6564311862a11042cc822b0e861d3439d83fd182a0c4457487bf1b0e36ba1fec44f062b0ff411583151c0e331c44b8cdc87fb08ac18a83fd19bd0c9e1938cde87fb08ac18a83279116337218ac46d134e11b418a81e304560d941938d7512ae16643f586b90d761af43ea870f0aea161426d87af1302311c5788e0b06520cac6048bab1bf62e4c1fe838502c2375a4c0c5990d721aec57083cb1e8d1ebe700888b1bfd1c3e18a846d0f7a078a1fec1ef17390d9635d86bf0502098a18ac22b0e1e0ff43d7846f064e08ac38783fd0f5e0fcc3a687430fd616641b283150d721afc3ea8b93085a26046cf8ae9063a0c4c1c2957f17160f2c5ce8c0903de2c225c5c5991fe230fa4c0c32706ca2e4c216822b0e1e0ff43d783f3062a1d2c3f481ed0c76222c2cc822b0fd61ae435f87d5173a30246e88b0902e20e1418e8ed287fb11b438083fc862b11b41b28c9d0e9a1d0c38783270b3208ac35d86bf13022e2c1f98311062a322413180e900fa07fa5c5c42d18162e7c2cc822b0e86) (q (ReplayFast.packedGroup 6 0x127c0eb81dd03c223047578e8f1dc624cc08583d109ba0fcc7758edf0d2659ea127c0110d721aec35e84f91bb603dc26184cf049e15b42bf80db16ae2d541fe8f7e899f1ae435e84f909861aec964856d099d031e0558011018e1fa43ea8ddb01ee24dc527c161131703dc0ff49378ba21aac12747bd964a1f743f485c10bed1bc60a29846899f376c07b824f95ba080206dc6b90d7615fc38f40c78d721aec35e84f91bb621d42618e230a4600bc04380db015222f445c88c3018e0ba41278dc91dae0bac76c87bd2789093e464893700823bd4274824f1dd61704738817b1d1e133c76d814f04fa22c2267c4cf0c730e9c4c544cf9dea13a42628dd71dae133c17685d92a0a3b8a127c4e911f201043f487d50c064ac42e88edb2bfe3b5413b94331d1e040c2f4810707160e9c771824f1dad15c63ee874310f230ca25fc7e90d721af43ea8d1709850d9e07786f081570044055836710ea3abc7118d4b033a171c776436781562eec0088ddb09f203dc1b3842b8d564eea1b3c0f715ba1aec2b892c90fd2010405e803d0faa1744215806b04d24f6c08184bf1d92387c7638e8b09ce00bc06d814b0bbe0d9c45944bf897e06740e78e1c897f073c752442b8fd21f542e886b90d7a130c07b8add0d7615c4964803d124a12fc04189fd0c72293c2158f86949f01340cf819d1c62387471b8e391c520dcc2ef8e2d271e0e4452746398fd21d2c31c80411d92387c7638ecb1d16139c01780db0366052c2ef8ebd15260dcc1bd86431d723acc13a88b295bb00f43f486b90d7a01fc03e806900ee05a456e84c28ae31d2c3a180bd0ad600f43ee86b90d761af402784f126424f6c261856d0ae208040b494fe977721d40084addb02212fe3f487d5097e17440b09685025121d635c86bd09f22b72055c0ab177621d2619c8690455305643c936097933e1c7bd85e11d492eee3f487d51776482c2e84bbb9bb600425d4d5f11752176c2ee8ea097533de42f08ea2964b056ca5d4875815600440fd8e708237012c085811a83f71ae435e84f91bb6130c776853d03f50b067388eed03f706bc71140ab802207ec2e385c100821ae435d86bd09f2130c291853d10ea4b247c18f871c7e3bc47be802f010e036c0d9816109ce3d74952967f06f63d14785815704ea22c403288bd12e60b040558f35055a2cfc348857f0c1e2c9491148758d721af427c84c30ada15c477887af82c208020fdc0110b8e1ae435e81fb1dda058407b84f9098610ac2b6820088571ae435e84f9098617047c086bb259223347bd85530bb62cfc3ee87430e761f54589857f10d2358c6af8875045507ee00881fb011e458a0fdc63d0022170435c86bd09f2130c0fd856d0afe1ab4466874b0fd218f431987dd0e861cec3ea8b1310d208ac9b08649085621d46b5442b8fba1d0c434822b0d1221d46c841fb8b821aec21592c903f6154c59f8ee8885713e435c86bd0986170402080bd007a1f743a1874b0fd21d3439d86bb0ad615c402793210bb217ec0ac8245010609a41008eeb1c461a4c01780db03663b7cb3f837b1db6055c45984ef1dea48043d78ed905c249741898ed705d62e8a0fdc74b0fd218f431988cd03f635743408d6683f71a4c59f8eea8023004421581fb0d563b9a215c42b002207ec3548ee683f72ea476281fb1ee92ea60e08f74972b1f743f4804b009e17f25c9c1652c5d2d2e6818cf3098e339a5a2c6b90d763772571c10325f52636a898ae313192d0e35c86bb16852cfe0b0959e95d305849624ae38c86191c6a1498daa262e0431f8b4a8c971504a8044d396ea192c59f445f8c9a193c69d42078e762632008c74b0fd23dd41038f730c66117c7628623002238d40ce869516d900467ba82071ee6117c76286230e961fa431980111d0200e43ee86bb0d7e1af42698049011a55fc01680c302063a7c60a8ae30c0213ccb1a4ae39b1e2d843278d9490a313742e646c989fe1372269c45f1d8a3dd40eb8e5e88bf1d2c3f482070c660044740845f1c6a4394782445f80223a045708e5f1eea117c07b84d288bf0044740845f09fe1d2c39d8207014215345708e5f1eea1d0c2c5856b09ba077474f445f840e10ae3f487d50b99081e1038f7500223a04215845f0d363b9a22fc1652b3d10ae1038f750d2e3dc2103cf75040e3dc442880111d021f743f487eb0faa10ac4328ae11cbe117c3644ae180922b8a428c5d90bb60f147b746c99eea1aec35e86c9119a357427085531edd1b2605e8f7500223a0401c87430e9615ac27983c513fa2494269c1cb1dcd10ae1038f711eea004474080390fba1fa435c86bf085617642fd87c5119a17dc0ac81030ac6134c97d8e5f00821b2406186692a0238d401780db10a2249411a83791dce3c0c07c8c6902aa3cb47bb8273172a22ca428c0c32a0238d406d802f008200447408159007201e413482091dce05544598b951eee0a4490095f68d93081c3f487dd1eea10ac2fb88cd0ac6397c3e280111d0200e42fd84d302b219ac2b8808308bf072ca2b8ee688573dc431e80111d020f147b785db16c6117c6d0866b0a8210ac5eb86c92bfe3cfc419800c8d931ae46cc875f0fee1aec6cd874d0e760b9420386c910a110ae35c8d990ebe1fdc35d8d9b08561b264e393830d8e1c14006445f96c6030c3349501072638d21e2c6bb0d7a) (ReplayFast.packedGroup 6 0x127c0058e6b1ca654ac73042738fd21ae435f827293df23bc1c580ab0ca6055435c86bd002213e426185230fd21f542e88bbb007a1afc02480ed161e03844f9827384d23bdcc088236849323bc1c580ab0ca6055435c86bd002213e426185230fd21f542e88bbb0d760394139824901da093c54989ef0e0e2c3c4f9cae1005e22c445088bd0152021400580892b023ad24f7c8ef0d760044124824f15261fa43ea84f90ba22b8413980ab01ca194c0aa86b90d7a130c2918bbb161e2c4402389ef13e628043828f7e962300bc35c92e511620ab415988bd256e5acc75942498fd21f5400884f90ba223bc13980ab01ca194c0aa86b90d7a130c2918bbb0492230c58788b904f52c3e7218e3b161b1a7c4ec857f2a6d27e635c86bb0ade15b4b0448c38d721af427c84c30d76011c02089ef13e639847358703259215bc4fc48b989de22e4735427b805e1ae445892e5117a0ab4159849f256e3942139c27b04e609e478695ff1e8d22e605584ef03963e32124c0ab01ca0c64477865302aa1ae435e801109f2130c2918bbb284657d4585802f04923c8472984ef2ed909260558bbb0d721af400884f90986194c4778b0b005e57d418c942301ca0e2c0aa8523117239ac2778b0925ca228445d831b11ea02a40058248917300bc35d849f05d622f445c88b111862a4c6f5952296171d343a1831906261ae435d8e431c763864714869f05d62c345878b0b0e0615fc58848ef802211b45aa801109f22a1c05588ef1caa072c79a4b5588da1fa43ea85d10fba1fac35d824f249a0efc2fb95a891df02ac00888ef249a124c78848ef8e9a1d0c00884f9150e0c4c47782eb162923be00880ab249a124c72b465391de194a580c291263523be00884f9150e3cc424c80aa8ca71fa43ea801109f2174435c86bd0986148c5dd8e390156038458088bb16aa00bc7c288ef1526542478e865316112c06054849f0112398c5708ec88ca738e43a6873b0d762e1432983732bfe0b947a98f07056e2c02477cbbb1c722d545498f851ef2011c05580e1005e1ae435e801109f2130c29187e90faa174401e804d1866398c0768ae1014e3b24798808904f602a447788bd048a2d5cc084c3381c200bc35d86bf093e22f45ab82630392070c7b283b11d452d5e13482830ca65a1a5aac01101561aec1278e6303963e0a5a2c7430e9a1aec35f828304c2098c95383a101f242225a1cb4316912b8e5718ecb031a3a1a571c193034a39ba4dbc6bb1d923acc745803304ee010c45985d90bbe4c84763431d863a064c0c88f56864f012c571431d9d9606ac75e40c98156037435d801113fa4c8454989b72c4621d419380c91c8638e471d8e1d1c6e389c34f85df04ee22ca064c01110ea0c9c05580dd0d721af427c84c30a4600f43a186bb0d7e127c45e88b104d23bdc18e804d04c600b404180f90192070c77c83a11d292c4e35d801109f227f49908a932c461ae435e84c30a461fa43ea85d110ea02ac01e86bf2bfe0c9c45f804901da2b8401692b9010a09a414688ef15bb03940708e2a91df26dc4774a939bbe3de42778f7e936f05540a38ea291df22b445d80a91c3a06ec70f48bf864e588c7358e631cca394470c8e471cc213bc0aa869f04ee03843dec5df11651c1e02380451e35194e0aa859982a63d02193c033005e389a18ec26926163bda0fdcf852ca23dfa06dceab09d23a82057c6bb190a16641fe8711191502b60348208815702ac00887e90d721af43ea80db1c9a012427c8ddb10ea03b42618eed1c46148c18e8ef5015a02bc15681fb1dd6174434e8ae12bfe3abc76d819d0112194c95741fb815e3bd401e87430e9a1cec2e096051db60e0c4188ed90f7e0c9a057cef50e861ae439d86bf046a1b0c1448ed90f7e3b6c3d68706815b0c7477a84f901da21d43f587d51daa1ef42e08e7103f602b492e98511db657e41c28831164102b62e08e710d721af426185231c4600f44db88cb117e23bc05780ad01c6002c76c94e130a23b6a4dbce7100921d3439d86bb02f6484c7478edb09ba057cb0292a71bae2c023dec31d1dea1ae435e84f9098621d47118ddb1dda1fa43ea8eeb0ba21a744178ae1001a3abc2bf819d13b1194eaac896c863b21d471186b90d7a13e426185231bb63bb43f487d5150e3b64071831d0f7a3bac2e8869d15c23abc0ce963f118224cc32989378c463bc249ac29125711ef643a84f9150e0c747118ed901c61ae435e84c30a4617043868e711db607ec0a780af117a23240908359126a57e218ec6b90d7e0ab418e925c8e0f20c417840dba416036a127c5632591036e008824f0d7a1ae43f487d51bb6174427e80da8b331aec4db8c84899f2d14006424f80221f743a187e90d721af427c84c30e0e133c2b6857f26e2093a267c0110fd21f546ed8b3f0ba1093e466886904561ae435d859910f24d847c18f8d105e0ff470440db8986036c59f40c7905e0bc2055c0110156031c267824e8bfb21fc50144cf8022133c3f48ddb0faa174407b86ab0fd21f549dd85d0899f004443a86bb0a9e4b2405e803d099e012c08187bd27b5133e00885c10d76153c96487e90fba17f43a1873b0faa2ea459f8b1310d208ac43c8b68849f1aec2a792c91dd2154c77840c781560044063824f0d721af477484f10986148c027803d1bb621d47768e231de2))) (q (ReplayFast.packedGroup 6 0x4400585c109f600f407c8a8700123a240548e83007e09f41388e792d5239d2054c0110016170400480ab0d76093c05481c31c8900fe05580090022002c2e0803f1cf2054c5dd8e1b01c200bc27d85b9097e2a1c74480f904e6148cb4388bd08fa127c0648e7f1c8a181c737403f81562eec008800b0b82002470d80e1005e13ec2dc84bf150e3a2407c82730a4600f4c2881871c8a012c01f804f093e39b474188bd028e554a004c27b0022002c27d85b90b8212fc5dd8a8701561fac35d87d50012038406e8e431c32093c05398511c6e38a41c183851c5a1b8c713835f18f615fc057400984e60044005800904f609242dc85c1097e148c46089330ae21952054c27b0022002c27d85b90b8212fc54386bb259213742b7856d099e3aaa004c27b0022002c2dc85c1097e2eec13986bb07fa0eec0048e3713f24b22004c3fd07760dc4055814d0022002c27d85b90b8212fc54382730a4600f41c4849f0152021400080092c9211b40e380db0096137497d810b1d8d036e35d80db049e391a236c0111cce1aec1278f7c87fb004400584fb0b72170425f8bbb150e09cc29180ab007a390c1c4849f1da639ac0248c931f1a071c75543bb808e02ac0a680310022002c2dc85c1097e2eec07c82730a4613ec01e84e906e21bc44569649118e002409080a906b23874a8c804b1c4e061c9098e2c86e300440058bbb01f213ec01e827d04ee09c41b88e2d2d5238a21b8c011001613ec2dc85c1097e2a1c13985230156127cabc82ad0d863bdc0538e508493004400584fb0b72170425f8bbb150e09cc29180ab1d0e38ec7c5846d029a03847bd804709d2092424f80a92af2399400482ad014e59243618ef68493004400585b909f617045dd8a871f1611b47bd84e9015638ec0708e87029a00c413988bd11762324b438b0902f609f475282491e8509ee5dd8011001616e42e084bf0a4602ac13d83bb1c7603842368f7b07fa0dc4765446d8022002c2dc84fb0d76093c26e8e651f0e077475243fd8156004400585b917760eec71d80e109f6170425f8a871f1609ec0a6803104e6148c27483fd1cca127c45e88bb11925a1c584817b04fa3c7c75286391e850ff6008800b0b7213ec5dd8a8707763e2c71d827b015600f402480a719263c7cafd8ea487771a84055438981c20dc6ab994cd019109ee008800b0b72170405586a11d0d09ce008800b0b721704055961304e6610413d8e87035639f213dc011001616e405581a503463d5a139c011001616e42e08ae30155002e0088ddb0015098ea7d8d75162e39ca124c6391dee35d478a84771e2e09a43a687eb0d761afc4da83892e320e8c77b837108063ad423581bd0602394a121c0eb0c0d07ee68380a88193063cb59400b801602ac0fe800b0fd21f542e880ab019200bc07081a9031e069c7c08ecb1eae0554570967f1cca3d0c02081fb1f1613bc41a827d26c907ee055800b03521fa43ea801109f217440c78ecb034e3d5cb3f81ed150e5832064c00b0fd21f5400884f90ba21ae435e84c3177602ac71c8e3b02aa064c0d58e1f1c622b84b3f8e191c5a010406e80c9150e124c71540c99c5a38e435c86bb1c8613bc41a827d001a4d942bf8ad307fa2b22005c01109f22eec064800b0f86004427c80ab150e38ac1488125892638b2005c0ab1776004427c80c9150e2b74236800b0ca61ae435d802f0e3e1c040558155002213e435c86bd09861cec35d87d50afe15bc42b92c90e0e1a8c5948b7916a62e045bd881b0f1a1d7c3fb86c7130e252c37392610dca090c27388b28193002c32986b90d7a004427c84c3177602ac35d86bf019201e407c80ed1162098c0928b0a8193002c055865302aa1ae435e801109f2130c29187e90faa17445dd86bb0d7e032456e81fb04c609a458788b9049227f49908a932c462c44570827a84931f5400581fb0d761afc131807d0fd21744081813883f70324329801109f21ae435e84c3177602ac5878125a84602ac5dd8add0016194c0aa86b90d7a004427c84c30a461fa43ea85d1007a1aec35f802f0bd227f49908a930e0e22b497288bb055a02a424f8085011207ec97d8125020a08e41dd41fb8d721afc0358049046a22fa064c00b0ca62eec35c86bb06ca0924025804f172a27d44f889e7146a07ec2ef8709019238da124c00b06ca194c00884f90d721af42618bbb015600f41398b0f0193002c1b280ab0ca6055435c86bd002213e426185230fd21f542e88bbb0d7600bc07085e913fa4c845498707115a4b9445d82ad0152127c3618089117e2b847658ed30d3e26da005c6530fd21f5400884f90ba21ae435e84c3177602ac01e87dd0fd61aec35f88ef049203244588b0f01c2002c45c89b505024ae40418159077922e679b8b0d1e6522c635c86bb01f2160c2c08f371e661a7cb04400b802200f427c86b90d7a130c47789f3019202ac329815517761aec587802f1162093c461800b11724dda458c0ab17761ae435e801109f2130c32988ef007a0324587802f13e60554549870713de22c445e800a819323bc3f487d50ba2012c00e8069271e2c4caff80c8801723bc1c580ab0ca6055435c86bd002213e42618523177600f435d8b0f001602a4990808513fa04dc97d49f38fd21f542e886b90d7e09a477b94232bfe08dc708804b01f26042005c02f0152) (q (ReplayFast.packedGroup 6 0xd041e484268c7300ec01e88030ed61b7a1fbc65d07ee4a7a10ec18b0bfe2bcc2cf8a21007200f431c86570baa201c524821d141200dc01d8651014a3f9a2ffc59f007200f43ff85fe8c73062c9c24607889a5dba15ac2b523b913760388039007a01d43e884dc8bff197c2ea4571a1723f6c0ca915089bb1f7c410861f0ba5062e038806f03fe062a25fc76527f911660eb81cf22290dfe83281d32065062e0c587a7139a0926b5e87e110d10796124837e8317273496b845903ca11dc039807107c2005c00a84dd1472222c523865f0cca062c25f8a3a89bb4b5c22c8477002e01c409c807307c2137400b8015030210e42b881ef13c6102489281bb22d515c601c803b216613c68ca83612359137600b80150cbe19940c583bb2e11079623b807300e20f8400b801514ca290c52a81e50cbe19940c58aa7097f0eec0bc914883cb18f457587f926b6286c9cc888f03c911de23b8a43078e295222cc7a708b221a224fc1c7224911de1e583cf146d11b6207981c88b300e401e83fd8fa21f7c2ea43bb83ee07bc4f543898d5e189a1b8d0bb2ed6454a1b2c17714110cde7d290b5031e428a18aca6301a6299a183ca5301a6295a162c347311109ee5778a592d7a0d8c1a48a6884e700dc01d80d3159e282410e80a51fc5093e358899f11fe4f22028c829100e0d1cba1400780a2001c04189cd049e09cc28c827b11022f2a13dc051139a001c041824f04e6146433d8881001a21cc55d427384e61a3c33d8a8284e72a3c33c8abe849f01440038083139a09cc13d8a8f0cae1a2c1278a9e84f71a343478a7d0cae093a139d27b00a1093e01c803d0c22173a069c7fd0ee501460038083139a034c0288aaa8493201c1a397b481a7001c0418687007227343408671153e2afc56f878480a321fc5534007939a012c024804f000e014454892790a322abc3408671154217fc5604051939a001c0284053809a01243a98747062d001e4e6805301a6001c344887f1535034e027804b105218042d286870d1e2a02029c04f009249e428c86870cf62a8c2ba8aa510f62aa2028c04f00961a143458aaf154220a49694007951221fc5484003808a0104ab6911b2086000c00380531f7e034c124876f0eea4adc02891192286093c89182b3142e1b1429d913a849f03ac19b4249808a446c069800304921dac95b911900a63efcab684f30f761edcc0d9123228644ec15986c5142d092602090432ada03b412740d3aada13cc00187710efa0104821956d01da0922029c0070082410cab6856301cd014614284f70de61c8a003c0412086011488d830b226e0bfc2419122800b13c4c0d40038082410c07680412086011488d956d1d5209cc2b180d2800301440038005000600040298361035a227cadc40d381a60094011809701321bd4baf84da84e701048218045223655b47548ea7060e300c2b380d0849f13cc124c5630b19089603c807d171e02ca105c451088e30720fdc5b30b861fba092c823261d046e162940e81c32cdc4498b3481bb1f5c3e88657306a21a206dc8791679032644b8b38815f4c6459b405980b20022055c87910fe3262054c93716dd016625787d50151004600484af1bf1002e0708011001638740e38e3e80170384008800b1756390c06e8e19014e38a40558e370dc602bc0248c9300b102be00486b90d7600ec56186c51c4d016607080111c3e070471f40118d7e002c06e86bb002201644da8e5b015e046c0df8e48815f396c0e28e4680b3037400880af1cc60164730800900162eac73586bf0d7253dc72886c50d76394c3718df1175620bc73540af81ba004402c8e610012002c5d58e6b0d7e1ae4a7b8e510d8a00dc06c86bb09fe032472380af1ca61b8c56281871c22395c1c88cc8819313fc064800901ba004402c8e61093a002c5d58e6b0d7e1ae4a7b8e510d8a00dc02e80d90fba1aec025815f030e020c72b82811ca61b8c6bd805b12825dc4291858d26322534733822b0d12133202dc20b00ba016c47d88f1127a0934b2d83c90e29032600880590e861d2c2b540af809a0d940c38e1080b3037400880af01ba002c0088009175639ac35f86b929ee394436283c509e603242a08e670bb2016402e805b095e1fa43ea84dd1cc61a642e9860902b2040c09489712a020d6447882ad0449032600484af0fd21f5442880af9cce071c72340ab8ac600fa008c0110faa087c00484af00923c14054c7e90ba90046046800b00224d3a01fc6bb0d7a1cb2008c08d00162eac06c87dd0e860044054803f10e2255c7b640a98d7e002c35c94f7011a153c2b1801101b2070405380090fba1d0c3a687eb0d763ad47598ec72bde082c01f86e3129a21c42028ec11a0623ec11584592b0900fe18080ce8023002c06c8ecf037e033c1808f688017039456e87170016071c79a400b809200dc04692fb001212bc3f487d5062a045c2ea85412d3d00260558011001617042dc88752c26002456e803f029a12fc29180a9118e02bc08e817b1c56036c07d8e1d0902041c71940a98156004400584fb007a02a40b58b45093203240558009002221d456e803f029a00c40f686bb1e1e2c242748f2f049e31f479a40db801202ac0928e2a819302ac00481ed2bee02ac004870d2c7902be45d88c703f502a600495f3015500fe05580090022002c2e095fc8013) (ReplayFast.packedGroup 6 0x17fe0038503051e4daa124c4230491164620b944884b3001c0bf87470a3209622b4d2bd03f515660de904089bb03f40a29556893707240e2904288ef26b49f8867287ef042cae18ca8870b201c1c24307868e0c1a1eec0c50f1215621e4c08d2d8d0eee9e980d501a216442c580970f3a319218cc0071a210c1e41494a6802b00545cd8dcf0c8e355200ac0150ca219145b94249883a108457b4241893a139425b421ba2c60b9c2e742058ac603420fed3d12ba907d6a8080b505aa02420f9c8470692573a0f2c07b00f21c9a0c4c0952505034e04796e72a5d01d615380cd013d01ce4ba9277250101be003804b26f900565a486491a71001e00a888f11160bc4039954700e601bc00340738c721f2c00a40719f62070c7c940378fc24c6200ac0150c722bcc01b8ae52a8e001c00a863915e600dc572806f8f32092201bc015006d00f61d097348077223444482f0803307240ed9106800f001c00a801915ca00de44a8aea8033001c00bc88f0c59001e0038a43002a001c4458a46800f005431c8785007600f400b820500e601c41f0803711164e9c56a8019000e098451687991596475c52a8039904621a200bc07300e20f8401b888b0e02005c0378aca802f001c5168071002e006401d803d00e61dac1e486df04c22b543e887d9093600e452a406f80e601d43608652806f01cc03883e1002a001c00b8019007600f45178037159a1dac1e486db0dbe098456b87010fa21f6424d830700730efcad9813a806f005457583f7000e28bc039807107c200dc533883f0ad20a6c4968897157615fc2ba8a7715161d84bb24037802a001c517801900e6273c12f8a5723ae4e9c56b4015802a001c0378073006e603419d4037802a07cc003803b006e00e4337818904360794069418b913237920c4c0390481034e51f8899148100e632e80d300e601d43298654806f005401b803b05ba07cc5098897143500560c581f300e201bc01c8209000e10cc8f4842f006e005c00a8a2314c228444f181fd063619d47e98189014a07d452d418b8cba4e9c0c580d300e601d439242c5888622d2139c1a1031a3f0a0c5c1f30072001c21991e9003201cc32e818b04c217fc00b842f002a062432a8015000e01bc067807104120eec139817902de27a2139c007228a411c8a38b7f05d628a20c5c007003201cc5d6973504be0e8416240398316215432e8273104600e421a8869000e01bc01b803b00e61d243cc83dc862b215c3bd843484e719740698007003201cc03a825f04e6207cb9a93190e5109ce01c8073080e19740f980d3109201d439282730eda1e643df831909ba11dc18a8a65147229346818705093511de23b8a51112e295226ec1f3000e28a444b8a2c88ef0fd456a889715690fd614d83f484e7062c42a800700de01cc19d80390cba07cc01b803b09ba10d4170874910d1062e0f9818a807301cc03883e10cba001c00c8039104652cc1a784650f3e545201cc1f300e201bc1048007086247a403983e101a6212401b803b007a01d4330872508ee1a6401c91a3232a3f548d882b30d8a09ca01cc07300e20f84003843123d207cc037820900ea034c330872508ee1a6424c8039006e00ec01e90c31fda47e48ec81a10d8a27b234cd1b7093247f21e1c34f078519d601c8037275519869d3865c83171ffc0c5465d8c7207cc55f889715dd190612389c883e756d40f9824181a62b2c0698895158d07ce069800700e201bc039807503e628b412095b50e5219049f68a248c83001cada8a2b0e2218e4519862b144e00dc32389650cca1dec81080a5141d07ceada86410c721ac434881f30eb21e2431c8aef0c562a9c41e89ff27da2594b3a8a730ef6101c28596c514351906003806f00e61904ada833a8c831904190831b2b6a07e450c46558eda1e643df46418cca1902329d3a70e49190606995b50c7201cc03a8729112a2b9c4fb86410e0a4e9c5684641807200dc7fb90cd035e4852127c763049d18e639785e390fe109e441888505e256d400643f78d621acc56683c915ad0d861b0835f1ff10f7619d82e087931dac01d803d24a109ce50e80d3142908163b586da83eb1de401b803d0a2619842a64007840a0f24139800707ba56d444181f487bb1cbc00343c9800e0f2453993ed0ce90f26139800707924fb42bf887b10e62b921e4c00710f621cc53895b514ed0d96021941884f7531c1a7933304ba209c2eb4273800e081410ec8850019081643f8006831701c401c803d00ea0812003c18b15de001c44a8ae6800f062c3ce8639159e001c40387ff14922bcc213827314f608743228aaa84e708ac1fb857f1556190455f40078316001c53d827304f6198c5e5427b80e200e401e80750b9e17542bf95a284e701c401c803d00ea56d433482058b9e568c2ea400783162884577807100e6194c579800714b209ec52483dd079209ca003c18b0c722b3c10e8aab0ca62bccada8abf0c7e142c510939915de01c401b807300ea001c4bc897f12be4b841b2859d153e187c30285e3098a0814504872515b2029480e4365908208ac0388039007a01d42e9861f0f8e20a45048a690fde5ecc5d8829902ee0cfc1f5400780e601c40378075000e062c314816d298e0d94534465383161f2a213c18b15de18e456787f3144251dc4e3938329421c0456c954d14b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43d2278c04d0502020a1aec4f106ba0d7c8cb4a73ae2655ea1f6c59707d928460248a1094e3273409294e294d34a8c902846a94cf1b0cc124a51843a2942532c1c3038e41c2510c21d1441298e143828d07090b2627c82c894c3415c88381dd2355296e44c800c94b30c8c1908ba0859303cc1644a5786422e9252ac88f174d294e24793d694a3409484e81c321212936412928a8e071c443818bfc89b32734a2f44a9999e136425485d48ec7010c3b14a498646266a523c1cb0386450a1bcc1cb0386426a164c3790591290e185846a948303cc2c94a3f89ea17bc51dc15f0c3d28e63f287db02b605a42fd4a378ce235c251ac80706de1fba05bc3c1016d1bd61ab86f4935732f417889ab185926f619b81a713791f3e285973088b3416c8a581cf22150dfe0cb819b1f3d0cde9d18336867f07bc24a9148843b02bc22c81bb0382410a057c0af08b20dfa057d04721e207748aa4037af8e02bc01b83472b6a2cac581939b25c20d1cada8b2b0cca00dc41f87ed067e1f64b3a8cbb27f20db4c0b8b8715be5a2c3588b6505e22dc440e85970fe61f3a057c0af0e362df2057c7e1068e00dc10e9319015d087601b834710c228d41b1821c946b221459440af96620d8c5ce4037869200dc0648b34806f0d240578b3d006e2cdc44a8b3881b74e9c68140af869202bc59d88832b6a2cda057c349015e036a25dc4bb005902be1a487e1111e02ba519c2e908d50c16123868b098e0c12517c17912ea49dca289256945b1edc97b4a2b886249c218cc16701ee0c624e0c5970d02189a3cac29d0e6b1ae43bb87548c271d4c3a4983c87b7167430985d2860b03143ca89c107b6247c39a8304916b012445a42d3829203f41ae811e85870b0c169856694530084067400f829e0d7c00748ef91de56a2116c53d01e613e40b091632a0258640418025045a5892477c8ef0bd1289eaca95ca944b111c9ab81792491288e403943c88b306f422c4a21a092451c0e190f2943b42948a681a11f91286e5d9812d17ad04ae095917f0376070c8294a1982ee0e2250bd17121560d7c8ad4a15832606348764a13832a063c85b4a1181d6020a4fbc9f7166a05c467b49f782de05e45b642b593ee0ad46d186811b85283e36995ae9413282480f8fad03323f3a504ca09231606bc8554a09832a06748764a01809a0a1404149ff835a069c85e49858aee15cc04142b78e7e1ce49ba42b58d0e31fa158d1df056a0ac415b8ff4856b0ad47f449538d0e1a3c5a8445388a63f648dc81ad216d114e22981a312a522ae455898493fb403486e81a1237d27e65df817115f127de33d86770ce2365a4f9d65d04bd27be2cb838893db142ca9f49eb8cf219dc6b249e98cf658024f3d103038641524f1c6c509da540a4e3c30927a61d52305c807069210bc30549b78c62060a229c45321ad26be09686f28ab70d142ad81791235267e06b80d5004601e412f499b97ea2254445889717e6266c5fb491ba93e246a4cdd5b517cd22c628e88b0932b1fbc2e684af0011261e2268341107a165c09689af123652e24b8c1050305255e0628d8a92a742dc0d38fa6929706b47ea47a38fb252fa13dc7a3054a118c12e94c704f6576c04a8316927b01fca25493791160032499d8130ba124c6308800c924b0a3414482dc8027024400948ef860e091246cc73f0e8e14dc04896c687d30a644cd892d07d10966191831b183d014e15294c708c6014c12c48a1868e0e02072c031029a039445041e383c622e643f88b88c4b142c323862491930a1c1c048c389e6158c79348138f9a0f9a3dec78b1025096e13f975484af095c38e93888223209c3d097611802135ca52825b050a230c3f287bd0a3615ac28080ed012e4a64abb87750221230ea528c01050a096c26b88270f425d842fb97f9026e057c28b88b50ad512b628884ac918304a40138232917f0ce425648bd81e6163245dc08f030122e644182f081a701dc069467d9032131c3c6867d0a1a165c9a28554864f263422f8dc0800f001c19348b5800e2652458c007126122b600396b887a3001c1e8489f800e61fa449c0072911223600393029103001cb47487b800e5d0243ac0072ef916ae00385aa90e3001c9434855800e5a52428c00726dd20ee00389249037001c7944815800e254a0c3c007030d1ff600392008fef001c9d647cb800e50aa3dec00727b912ae00384aa8a2f001c28b47b7800e4c0219cc00706711e4e00392fa8f23001c9274785800e4a9a3c0c007253500b6003802c8107001c0414773908e21140c2476382961ef22c7c7930b1d1d8603481fe8ebf0b8c15182a1030114863cc977e813b027429047598fee4dea397c8432f811c8e3f487df0fca1f5cbe74717acaa2162386c00709fe4d22293c67d0a4d1c2622b8ffa8deb1fb43c0458f902a163a379c81130751bc63b894728ddf1dc4b5a46af903a1aba15ec763057908060ad820088bf190c22f46e58d025192102c0ed040901d628d807484f7118c13d4001856e0002098c26b02611b7e1a997808db7201ca2346c7900e2362361c8072b590e064038380870f201c1c340038086000a360c4e90ddd1abe2cb92d88d3f20f4c42467590364d1a15ec409057919be2098ab08cc320ec3c8465d88c25fb20dcc40d0371079e0b881e68cab112c9794653908a59ba31cc0352489) (ReplayFast.packedGroup 6 0x1d43ba8a478cc6062a3bad5bd0f564e9c03a859b031615b49d3870327e64f4c9ff83090dee1dd43bc985b08be2a9c8e98aa1217d26f6447870b09451c0e53087ad0947291cb9740758f5601d4251945f139a208c557930f0951128e3d580750e0656f4b4887a5261e1f843ee88230db24e9c27f9565127a0ff430e932109451b6612183012a0e11acb3b94d689474c3c41196e10fbe559493393a723b61f443d2856b0e7e128c36c8287130a480c87296bf14e602ba393cb6f27fe4d02381c0750d971eac0c584a98c36618a03ad5bd0f5613fc49e89bd00ea59c4a2f954f104604941d8923b0b1a12a460040758f5626f449e95bd17ce01d4393455f8e06266a03ac8432d221e9498787dd0aee12f49d387ab07fa01d4365871e897b271c94c40758abe15dc03a809519524b5c5984075a61e0ff402488230fba1f7c3f09691274e210c5328115152211ac5348309061601d425e8a8993be1b565448af6897b1b5425e4a91a61e1f7c3e892d7019e30040128ccb302d1c9e27f8be70f4a4e9c941930f10461f7c3f087d12d221eac49e95bd07fa4c842b592650e7e128c42b8c1d0e4e0a145488a93022a2ff42354c1d8f4a15ac39f9265261e208c3e89691274e1b649458a9308d6215c6008bfd87e62ff2600ca6530b52f9e3d5893d09fe56f42c680ed18022f1c5f392d7030a4fd4c2d4c0390d221bc41183f308d52f9e5f38a609803298424c80ae97e72fcc4364bfd957e616a49ec4ff0d4a24f24dec6ed13792fde076858c97eb0c543ff8438862b0c5421c4bf390de1f84a584aa99086057cb554a65a77a1eb45544a6194ca29825f3c32116290de61bc97072e350de65f381a703460de47c74be7ae1a5c3c4fe4bcb8d4a1622532ca652dfa448a5e3d3b5178e5c540e38ad4978f2f1c0e581c7034a408a5e3d703035e5c125bccb7927ad2b9e573818f031a3e8a53eca7d2e3d2efe6da812d19b52a462818727196a2a440358285097b085c25e430588ba0c122cdc5030e4e0a2c2cd4bbb83620dac0cc914a97672c3c34cc4970d312be6b958af908422cea5d8c77d05961d52139c27327552e9e55795911515270e4e18371032606a47ce46ff8092564c04686fe974306bc0d88fc685c71df41714b958e7260525c2c2cf2e9d2df644788951aa92de6248848b23452dbe180934095af284456b91bc96af02ec19b4b558322063486f445f911e1c2a193c32708bd2d4e03680690c3d24f649e861e85b702d416d8090950f417c54381bd037640f2565c2d12dc926f627f859285e70c8417945598ab206f40dd90348ab3415c0e7910686e326f41b8412b959604ac2ac917e96a3462c0dd914086d706940d58193214508461b58210968b1b1c5584b31830a2c460c0811324cd26365888b3103562632598cfd3036646a2588d207234a06a47f74aef95de2c447d081a721892bbe8d28fd3035a42c2523ca4715de411258bd68b25fd2c4e8c281c721f92c460d081a31fdd145628a809e961f07bc4ef4ad9869245b2508cad91422402c0c7917495d7067c0d98fc095b306440d58ad895cb4f3c31d4aa7954e43bc0d0902095c3108c20f8bc695472a8c58781a9034a3e8255dcae515752a3e5708a8f215909ce5758273031e3e82547c1a11fa11e4e5478792954b2a948164b0f9fe6068486447b7ae1a43da2a6c73b0e96153225dc249160e1064591435d8f6e12ec1ae498d834e3fca269c3f30875117e4c684d316d90c9e22f83270ca219246994b0d90861b3c0c146ff8fd61fa437f4b0b832e454a584c81b25652bde88b91d503a6455a09ec10302792bce17e833a95df071c8474acb8256440253eca7d038e06ec8b449bd938642a40c78faa86ff057c5654337937a0cdc1bf978b21392bae139909e95cf3f140d090a095cb5bbc80781a121bd2b8e040956a95c306340c78fae942306a40c98fc686db0db40fd47778eee1b5a1b6c36d15610a3e1478a1095bb0e84b7d4ad9834e3f3256bcfdd0336454a56acfbd03424262569ceed1dbe067c757467d88da19f4211841d16352a8e8d48aa321612b461bd82e0959f006c0c04acd959a2b3c80781ab20412b3e0d381a924652b367f091c10366474a565c8430276517c4119594958f2b1c56581a3035643ba565d233034a437a564cc790d865bea563d1c1217e06c48e94ac38e7e519a560c7392f9912f619c84bc957f2b0c55f8ac11f3e06cc85d4ac59736103c59c4ac39586069c0d181ab1f552b0eb9081a503523e92560c1b12e2e3f7255fcfd72e2e42d255dd1c1217e06b47f049df8f56277a554caa9156b42fc7f0819522ad277e4ef961685b313d426f42c7858e0b62558c16517692abea6495510c3d2aae1e38cb09553270c8778aa7834a06a47d74aa5834206947cc4aa3835e3f4a550c1af1fc12a7e54f847b0926471a54fd20f08fa46aa52bc32314ad12f640184bd00592a4e3d38312917f05e41f4435d917e00b21adc35d215e42cc1ad90b48e171c2cb798df28cfb340c67a8ce90cfa33fa548c50325bd2a2e3908a8a951f291c84781cd038e44e2545c6ed26aa187a544ca89037607048a14a89a20a071c8c74793a0ce445c0ed91c88dff04543c944a980f20794394881f0f3e1bfc40184a8950f41440e190fa9507440c540c1cb206129f687981c1224529ee0dd81c5038e45f253bd12b0382)) (q (ReplayFast.packedGroup 6 0x70c8464a5383ae41724f3c49d09ca133243dc51f10f502be10e80af13ce071c5404a5194923bcc75881d71c9d292651b8ed10396392a51bc1bd038239a23f3c7e71de63ac40ec8ee4942b042ca6f49eb885e06124eac9d517061a1c5b649d58ce219ec5bb49c386da07ea4ded7112e350db63ec836c87a351641e844d9a80213624d0c28115e508760b6821c8deb0d3c37a498d8cf627aa4b8c26b2a4923660a2958a8e9f1d3c46c493d84d64de243ac02710e924c614889d48b57118c2d548c188962682438d18d0f5a459a3f3c7e70382073476147e79ed606fc76847939f123bbc0e08ecc803341bc00c9035038a415a3bfc1c7039641023bbc1c10396414a34cd7a90cf628da105c44f0415024604886988ebf226444a89308e071d143a7856a8dbb439c8c18195202d1b66423948c8daf3ecc0d790928dab3e540d790268d975d349e786368d332ec4059436d8fce1fac1b646898bfa2832243d1b5090e46fa341ca9f23f6487c24091b48cff5484b23969f2afe143ca49467dad9619f4341867f1ac119f66b686891b2514c629b84a90a62564a2cdc14d023912a6254859b032606a47e7459ba2aa06747ef436b8b3619f41b590bb032242a21b5c36b033e427233ec59b1776068c585459b8b3642d41b590da8b372eec8de818d22e915de2bb859b22aa066485e459b942a06948554577a31643b40c691d08a6f30bc77845319de63e240c98ed08953407c8c5818f23a1117e22f819103563b3222fcf5903263afa1e8d43f04ce0d2c1c0437186e2270c1e88fc1035e42721e8c19d03323e7a1bfd02d1f320654829429383322e82132c26516a207040e3910084cb454c88981d323a108be0768ca8831305bc0b88cfe80e306a40384075ab7a099403a85bd2b3a4c3c41187dd0fc21e94b4895a9274e1eac0c48ccb2ce61c7ca21822f0db219f2117c26500ea16f498787d10312215c15b816509fe187c4c285770f564e9c665871f2ce6208cb48822f06fe11ac18a830b06e60dec149437fa5ae10bc5c780ce845f56f403a95a904ca5a442de959d031259cca2187ab274e332c38f81650f4a4c3c3e888570e7e08bc2b580af309e00a409483730d3108be3d68a7c831356f413280750b824c3c41187dd0fc21e94b4895a9274e1eac0c486cb0db226f4af394a9050e480a0c4d5bd04ca01d42de959d0b824c3c3e887a52b524e9c3d5822f0a061c7cc2281890eee1dd43d5843b25ae295453e422fab7a099403a85bd2b3a170498787dd0f4a5a44ad48165274e210c27f8b930ada15dc548818906fe0f44a0b94a9056e2614117843f0a610f463d5877f097a1c0a0c4c18912e10dfe2e095e708be1b52132c07507a256a413295bd06fe1eac9d386cb27724fb4a9089bc86ff0f4403a95a904ca56f4a9085bd0b8617043d593a70d9612a41bf43d1ab7a01d42de85c10f564e9c13286cb02ca56a41e884a9172a21a443788230e4e4ee4a0296e10cfa4a94a2190e52b4e0a1c43843d1ab7a01d42de85c30b821eac9d382650d961c9c1bfca8b2bce58844de437d820a537a132c37f04ca01d43d593a70b360df4a9095a90e050dfe13287ab09fe22f21bec26506ce01d216ccacf07a1099603a85bd0b824e9c3d582650b362e545c9854d2b7a1604ad482d919821c0a16cd3b927da4e9c421867d01aa4f4c96b955b08760dfc544426580ea56a42de85b30b864e9c3d595bd06fa0994665967310ae4fd439c873b10de510c27f82d90b1a02bc5648bb286fb140c0f2858c84cb099439c80750b7a1cfca01886f0e7656f4ad485b30b8617040b293a70f5613fc16c858d15920df433e94430ee90df63d5858d00f24e9c3bb86dd11820dec2984265ab7a01d4ad485bd0b66170c2e08165274e1eac1be941709fe0b642c6807900ce19f408292a507a25e6496b826530b64e9cad4867d020a0f4496b86d70f26510c3af85368f27117c3c946d7a80622043a39679180614da33ec0af161e1b5229bcacd131a295c3888a488a63616c1bfcacd0f5a26321bec5030dae1c7a16cc4ff17ed07d603680670b1901d60fa8075261e1f443ee837e80eb1eac03a8a6503ea13643d5807506fa56f45c582d927da4e9c2cd93b914a50df60fa815f009601d49d386030f560b642cd84ff2b7a03cc29e85310c3e020c1fe940300b24fb42b6886d155204ec403802128be5414bcc83b105264a5433e93d685b307d403a87ab09fe22f498781252a3a0df41fe41f580ea1eac49e82d903ea152c29b8a730cc62aba365c50326b11376335842b8b3e18ea16cc07503ea0b64550930e85b31eac9d381f50b36148c03a893d08560b64393853d09ba4fb425180f1274e0abc5c2845e89bb04ac528821d015e2a1c0d28b1309ba2a0a0fac075127a03c442186cb261e1f743d281f494e74ffc17c86f689175c2c539848b2e3524f603a87ab127a01d4553930f15422a9c98787dd0f4a13fc03a80f3274e210c548d59315212a9e27f8075085603cc9d387ab2a4216342cd8702954314f41fe493d8a8224f2548d283016929962a08bca885701d4077842a94a7117c563985a948f10ec21c82d707091dd65298b7880eb210c03a877528be5b64411810d10d21d0c1bf87432a9216ec5ca477580ea291c3ba807510861eac02c8a650e4e15b45d34a6580ea1eac9d3859b27724fb4ade89bc8eeb) (q (ReplayFast.packedGroup 6 0x46b2214cfeb218206848ce426ba322466c1359192882310a42088dbe94af295c1784aeb8fa21f5c2fd4ad7a01636748ba4aabadbe2aac0ce81991f452aae7e281af2141284656b8a1115d62e523bcc77b0ef25a8a541cd9f15062aaa051c835014537d66fa8fa9031e429a6fac1a1031a3f2a6f7cdef237537b66f6910a9b0f361c8dd4baf86362f82088c6bb022109261248bae9bdf5edc8b9494b929642ca6f6d09703423ee257ccfd715f246926f5d0a1032242ca6d7c0c31b5d361e86c81a1201131f620d8d8696ab31f45aa4de98b3a600cbc24ddfa36a06848014ddd848a376e2de85fa9bb345ac867818d23593726815818d209936fe2148c6c94330d1450c4daf85421dec5608ac30ea936a62cf85d09b4748bc2ef9132989b31341e58c709b3f2a0c635411b81e2046cac44d9d832a436a299c5d10a66174a6cdc5390ba536660b08bb48a6b14d42e742738912120c1394d8f878e0f3c65b4d87881a108c63040ad80ce02b26a6c19521d5327655c8b7e9433165c50c49b997ea59ca41bc80f24c226e441b47018e023532444c88910ee21f464c4889993a222464d4d838bb617848974d7f831a40b26bdc0b91bc602ea6bccd791af606a40c98fc29af7459c0c78ff29af3451c8d4819d1fa535aeb788d6b0352064c7e24d6b9ad645226b9cd731af206940c990a09af35cec8694d73a29246cc0cc90b29ae335c486991b3034240026b8d7e5034a06a47d14d6b833a3f526b3c48523552a8e55184831abd35967fc9563235930ae52c8c2a9abf0dc41f9914e99ab1da435982970f1e335267bc56f2a01313e67b8c4f079631da6aec88f2d1935369dc870a9a97220c6a84d43901636d269dc87f1c11112e225878f28f133de1e78cf6852b1e3414a4d1b883632723f8c7f119361fe470a49758a16230215fc299057e23fc4ba9277221d345e44a8d569a2356d445c4d0f9106365a683c89519c933de63b83c7197933964418dd099ab56c4bbd4ccf912a3022666c8951ba125f6bf5897d25f133262ba81e2997f0d1c1c24cb596623562385c70b2de927263ef85d2888b15d400b42f38536111417948ab853222ac15f496f911633ca293c88b19f90a5626386b30b2e4e94293896f12f602f414a899113920c5a1b1c3631ba132b643f8dce994f222c6e84c9790fe311264ac87f1b11324e43c8dec992321e44458d8a9917225468e4c89b06636d22aac95d0aa93166916922b0bba44b2214c429082e31621fac44b0f1e0fd2253c4a70139062e006818b2f35310e5f68b8292df14349758c4287eb5dec4b79478858b0b1424a83f4932b1f744ca49c9847a27225bdd3a716f53216199849504e527fe57389fe98ff0a94bf44c7d98fa06440cb90be98fb42b40d191569543003444a8aa096ab45e45aa91c0968b211c5a24a1d886253b2254c4a90b7a2a7a509c5bd13f9122650e8a131fb206347d34227887210ec1a582270709121e244848698f709cc8b0849513ff42cc7ea8195229127f64fe89ff1fbe068c7d64c6fa80a54bc05a809308551f2e3f687ca878b1d0c1e2856a8a97152c90f8495241d31a68b48ff5032a432a2a5c48308fe47ea16dd23510624872048c09105b602ea048c54b01212e868a581d322152e2e5c58ba1238d1226244921d09264822632cbb3229a077c8784c5b98b605e46374c57a0b6075c8a54c51900e2d44be747cb8f961012625d849263930fe14483b8932b1f543f587e9132908ce144823286c33e941b08fe498670ddc1f04bb198662ff40e890428d471a8c5d84c3383aa2ff260ec7850dd5300e4d38ad591322b52600c2a70a292e2e5d08b8a97fb421c8be81cf226d2fde2e784f928a92f9e27e8a0097970d1c959448d85f211c2244c48d091247ea5ddd20920fe0bac8f74449977606fc2244bbba2fa072482a4ba1974229ec88181cd21f12ece0e981d922192ec634b9154974f04341d68140974306fc0dd9136973f06f40dd90388387421c89b81c3238d0b6608282d893d327a46d1868b1af12e567eb819d229512962529624971f03cca80940f07812e2e8aa81d1222917363ef85cc882310446744b85846e0b725bcc0f32a5d01ee03d984296a3201cad54b3190fe3552554caa917351be63a08312842b1be410a4b0b888e329a57cc2b3232d1a76b3989a68d2b1a5434e4ae195f25cac5704487890e46aa2bec5830afa020a4f1c07f304d1a7658586970d36473213bc27713c50a7e14f802c8d2b1a5434e4b13908a4bf2587d4c9283d2c2e92186a323a11a7634e86a1239d2bde871921f06be4782579d06503b6445248ac91529950abe9da82af0aed2b56bde871a86c732fc1b18d00959f3bbc0c78e3c959b2b54889463f969218fc5b94aa5954a418a563cd0b06c6331a557d0e122f606548084aa990fe2e7a553cd45014a2fc2550c87f1bd12a7e54f90bd1fbe06548aa4a9f953e42ac0c78fac953f06840c68fce95232a44444887d173d2a465cd887717390f0e1a783c307790eee07683ba951705ac99543c382d60f6463c8c510f0a0f0a544d1412ec6462a05bc0f3016d2a1e87a904b0386452248ac92b122a4e72541c3cb079e312a17dc2fb238d2a060fb8451238d0cb684681bd23150cae195832d01050cc61978331010529969e091fb092e46aa52ac0232fb50be617c83030ea91dfeb8a877f2282) (ReplayFast.packedGroup 6 0xe0c02c80a71dda00fc5c9822b05c20b0413b42e189fe00443a1873b0faa5594c3c93ef180509de008838300b2029c7c582772bfe5832160c01116f25a7c76581bd1cc909de0088009095e3504170422b807e00441c1805902ca029c7c58187099e003427f8eed0fc61ae435d9537045638ec55281a7014a3d5c6828331058108ae01f8011070601640b280a71f1654dc26784ff1dda03cc5bc950101060c741988e0706e658320c3c00d0d721aec69e87051a7d029e00886b90d76330c28196832c1900fe00887dd0e861aec01f820710d208ac1e280a70afe1662053c03f078a061c3a187dd10d208ac027874b009215ac3f487c5002218cc1038009014e149420982771c7d104e01f87c30e761d0c033804f0e9601242b5806d0b1a1efc00887e90fba1f14434822b0c66081c02686b90d7e53dc5658e391be50f163a1804f0e9601242b587e90fba1f143e1804b1d5639ac7bf8a7f1f19061e3f487dd0f8a1f0c027804d0096004435d8f8b1e3e3dec5e486e2814f1ae435d8a7514de1c14536403f8022081c209803f0e86029c3ee886904561d2c3f480110c661cec1e285750f7e061c3088706878b0f142b687430fba21a411586bb0c2215442ccc8790e0115463a187dd10d208ac3a587e9002218cc60a8f8c878b1d0c3ee886904561d2c27f80090c2220542928551117a5a7c1e245518d721aec3858e4288271aec35c871f0826029a13bd36110e619f201fc743014e1f74434822b0022002401a873b0d761afc7768f8704ee002c43187ab0aea3d9c01f8f7b008e13942098f8b0f7e061c4da8f431e3e38f40a988310aa1104e6618bfe87071f8c008899484ef1aec35c871f00221c2c7c540a78d5a00460538277015a004213bc011014e098e3e1804f009a012c3ee87e90d721aec3e28b5317522a6c54a8a9715321c14b278dd6814f1994008804f00961f743a187e90f8a1a945d488691536392454e40118022029c3ee87430e761f544348e2c8023098c00880a715d2098c0088e451aea0e0c13b80a713ba00343a187dd10d208ac00484af0d721b14209870e87072eac131c2630b320042131c0a70fba1d0c39d886904c509de2de8011814e080c00842638f7e2a82008c73b0faa098c42c864b04c6029c4448d650fba1d0c3f588690022061c1c192b3190e09da209c69b1a9d098e4448d750fd62b6c1c288cd014e1d0c3ee88691aea2cfc21a82630d8a391c20989d49c8f1f743f487eb0faa21944ea46c58e861f74434822b00121ae47c68f0b0d8a1c3a56dc889030e0042466c0c31199192e32580c315b52cfe661801095b703cc59f48898e761d0c56d87bf014e222259fc0a70a8231bc33548cd814e1d0c3ee8869134d22263ee886915411d3657f840b1669061e07c84ff030d16660538b3f15b510de3a6873b05be002425786b9086d09de4448b1c83232ffc38f40a79c9e2eac35280f91ca21aa43a187dd10d2029c72685852fc2277439d8575119a1f5442c86570cfa391c7788f5d0322069c767837d1c7d029e3328e4f17561a947288e4513ba1aa42cc8d750e861f744348009006a078c3d58575007e233405386570cfa3bc47c68f0b001609da728c6a50021393e3548bff0e861f744348e4e8e1721e43854e4f917208aa726c73b0faa21640f14e4990e608aa723c7430fba21a4c2b822a9c8b0a34a8642e18e9a1ae439d82e11e12266a71ece3d04fa09c47884e3d9e8e09bc7904e3990f212449b08f5c9a971ae435f82d706f608e240ac8791a951c1e43c93612431029e71c80a70e0d10de76a8d4f086e266a2ccc8150b323baa71cc047008239826f9c009095e1ae435d8eed1dbe375c6a7884f1be52b4e18e8ad29c4f00242578d410d8a06a47134e3785160e0240ac15702aa3b6a209c74b0d7e1af40bf8814857f104c15f4e3580da019c2c94e33821622ea716c859134d117e07985410ac1067e22f8eef1d62067c7704e2b8b6a0e72714c85b134d1b8e3718a9890fb2bd443e8aec9a0b266c3828be88f8701b403587c285831d3439d82e106f60b02131cd7504561ae44d3870f0186081c00484af1756353c32582630d8a3412413c347257e209c1dc47b999ba110c68f47b38f661ee2413c8272eaa0e1270fc76b0ede58926a6d01b1a9a461a70ec79903150db63f0836c87831e641e04a87950e387482c81cf221138760de81bb206d3596a7d8e231dbe06b47384aa5ac162652160d613058109861dc95dd04c11b565528d650da9224e011801b00420a8c4494e1b8ee21e6407996ea818f1eb40634c0fa7da303a6e4cdc920b538662a085889bc7035c6f180d49c23167ca2a429385263e940ce90a2981f1ffc6658c0e9c0f01e403e92ac9bff20a41df49c98fa227225a2c339098114d602c85348b87170c5a24a8f905e2a3a6fdc3350ee937e621a836a9bb3400c8b8819521a936766ce8dd89beb0fcc21a4aa196fe2a820c5cb7f03151836419860c92270a84a0743db8b3a13cc27c85f70fa20f6a260c4c11006174a2b8cdf50ae123e647c8912956b06648234a8f951e2ad2455c413115537de03b8c6e9bd74fb46bd4ddf81e2377a6eec59d1bb9377e08d96ea8bab16742ea4dbfa1da06b480f4d9f95d6513a6b2c1a9034a3e3a009c0f30025276e4ed800c92973594b74894a9b3b37ac0d19700972b377c86a494b9296)))) (q (q (ReplayFast.packedGroup 6 0x23be00396aa897b001c25e48e1800e2b22466c00716190b1e00382c69113001c558487b800e299a43ac007145921ce0038a6890cb001c4e34863800e289a161c0070585205600388ee8e9f001c3a74307800e0c1a0fec00703f90eee00383ba9017001ca99472f800e1cba0fdc00703f5014600380508ac3001c2b047c7800e1f1a1bac00706e91fde00393148fe3001c99e47ef800e5f523f5c00710e91fa600391e48fc7001cac847dd800e4a7a3eac0072cb11f1600393228f87001cb4045b7800e16da3dec0071b4d1b1e00386c68f73001cb3546cf800e1b3a2b3c0070acd0e76003839c8f23001caea4763800e57823aac007294d1d0e00395948d87001ca5546bd800e564a35cc0072ab518e600386c28c53001cac4458f800e4a6229bc0072521129e00392aa88c3001c3aa445f800e1fba0f9c537097e18f4664846103c6001c42386210c7a1a1c35c879d08be07cc0b8858e83e7001c2ce884703e620946ee85f713fa2a7c2539659087d163e3438b311a76142c31488a713a6163a230c1e30b0e001c3109361108e05c423082a50c72531c23192ff19820274aea934a8c7321fc0f78db50e86336a29bc007097e356442386210c7a05c46648d8d0d0a41b431c864b12f64bfc04e895d0aae3124b2c81e2897f198c25f88790a6d188e0b8868708a245f229bc621030a05c431180070c42149c0f784391d624554183888b0a6d188e3108171030a11bc0f7914d11161ee225fc879199212fc311454d84ae214225fc007108e05c42a6830708461fc444592751b161a1425f454d8c7a1532311ccc9084605c40f7888b0c42362c66e8685089a51122a6c4230c421c640b8854d03de25fc8aa91bf11c2222c31194430d7a50b43f8474b94923ac23a1c55122a9079e0b881e68c031804178473b91162d9a396c43b16ad1c3e70484c71b691476012802b0a3a1e42060d6fb0182509a385c1df1bd9188e21192751116188c6e84449889219ea131c26310c91c1e1f989bc8e0337343408db28dc71f3400846bb8d76373a293c1ef0846452c0b8816f0a4d1b2619b969f1b911a86b5186a08d8b2aa4c2b8eb68d7f1dc4c43852128591af660498751aad1ae60b886bb10161ae483688a713a6536c64b46bb82e2362462281e7a0da516c0f346b99ade34a461281710a16522ca6d46a1ad3e02e405d80af004201dc09d45718ae220cc4ff467d8ee20a741948ad1293119ee6dc86811ba5192e68a8dd28c771a346ad458f88a21ef2230c63b114e274c64b84610b1e350ca6d463b8c5226cc2858d308c73374c605850583de1412311c171097d180643f8dcc8b57203c1e5812d19b20e622ccc44d0de5154e44a8dce8aa30e2c096931f222915360b889c120da18a42858d228a6f1a046db45258a4a2dac3408b768a4b1a1c3468b60899f4b6c58a44b3866a5bfc58744af889a49aa24ec42313791126343980a886f10dc83081cb038e40fa21bd08b239d104e547857087b70d1cb4f80af0746291c5e54373ad3e0dcc4de8def16aa0e8c41a8d9c878b064454f4383974207040e390f6811b2e2c0468c6514f643e21bdd1031f7e063c88a4373ad3e38cc4de431d8d1e3582170c1cd18c90b0616082e103b207340f0904685c30b04224915503aa4192160c2c105c2294c8a642e18382072c82742c18892471a0c8d69f032202ba13bc0072d4e11ba131c87b0c7508ae347868d169d081e16a96e4832304fcb1c8140830f363c62640c382da2ec2054c67b1501002e3ef800a814f13fc1ed408d83822eca02cc117066d00fe40e898680232064b5b400f89ce1d8a005c5ad0b55002613a800e800f001c9058382800f001c01f8262800f004400484af01861534079838309fe148c01f86bb0d7a002c0c88ef509da061c0b28b931e0a020c2ec800715a627642b7872d1dd21274259893b128a13346eb827f09e210da003c011001212bc061854d030e002c7828eaf269a064477a80a70d72352c70780a9001212bc00581911dea061c00880c30a9a352c7078383007e2e4c3af8f05269a016405386b90d761af43218dc50ade1cb40038d6880b3002c0c88ef5001212bc00880c30a9a148c1c1803f0d761af4267953700b215bc5c98f050e5a17647749669000f3ba400887dd0fd214dc30085531baa001a005c0c3002200242578207007e15340c38f05014e0e0c5c984ff02ca03cc04182690d4217640058009095e00442a685230fba1fa435d86bd099e54dc2b7831d032608ac3968ec70c0259a431c80070206154c0a9808d282a395a115c011185d081e10386a1014d081e0088009095e030c2a6803f014e061c782819100224d343fb8ed316da188c7c6419187061ae435d8cc30321061e00880588187004401f80a7040e016400484af0e961fa43f186b9018608ac7118525030e2d0c3218aa503663b7c1bd86331c1e34d2115c011007e029c103805901861a8401f801100121d2c3f487e30d72061ca9b85250c8e2a940d58e3106f6389c3198dba840f029c01f801100b2081c77a80110fee00240618e430a4a1a845a040c380223c14a80934d01860c9a103c3830022016401f8b93014e44fc4c4820724d20c9a053c383007e004400484af1dda016405385230a9a2e4c7828ecb045606ec752422b8bb2004400486c9000e3e1c7bd808d2cd2154c73240a78022) (q (ReplayFast.packedGroup 6 0x187430887790d560db458b94bb07e64a94261914f07fa0f0c23f83d91ae10db61b885b306da101439d8d6b117212546bc833525ae118cb6647798ffe215c3bd93ed0ef235ec05d97ef29ce31e424a8d728e770e741ec45e58cca1ffc42b873f280619943ff88570ef64fb4a8083c50c2219943ff88570ef6216c20393ed27f256d4688873b0c061f4c40788bd05e233846968d4702e2354c14c85970d02111c35887f30bca4b2c30b812528e122f603a8d16901f203c69b47d3830a02943e9880f19f607bc0b786ab1f81203e03a8ccc8fa7191c0b88fcc8e77061439d87d30c8e203c0b88bd90d02462a407c075199d1f4e5e6807517a11cee5f0807517c908e611c802301710f1633287ff10ae1dec39c885b27f256d430883c50c5601d45b88b6505e22c0c5c3880f0fe61ac42cb883d080e1cec59b842f29662c7c48c8b2a8e77165cba5803916550f16ada85a683670f142bb41ab836606acb81472d82c2056c6cf42a38fa61f942e8429f85460a7a29dd39f0a7640bc0de90aa8a77072c0e090248a5b14ec29684608e4f02344c982c08e335dcc59e81711a011c06352809c8c5b01d431642e18e021a1c3468d90811b2e2c170808c88a71c6422986870e311bde403967c8d7717a4ae292b2894f1dc425346b9888e113464f464b8d621fec01f463b8faa4f4c9af462394b22ebc6154099813211822d3c8b930722e7204ec665013916064ee95008af722545e7442583de1092293c1ef081a5e3226dc6871a2510962238424894710c410fd62d0ef60a84a7596530e2e01e4143987083e72f8cbe38c76813b07cc10f809d09b6128c98c8823265211ac3ef87d10aea4e9c2c295b309be15fc42180c70a4e2054ae281410cae00a442185d327aa130c3ea876b087629cc3ba4527815e4f4c3ea843b15c2079226dc09d03e6210c96b979917e6128c2c395b30f324c642ba857f0fa21f7c9f980af102a541409f814100fa195c01493d50c96174c70f846107e21dd2251c21f06e50f6e44a8b6486e7616c3168b96813b0274173c6570309031e39d8b68813b087c0f9884325ae5e641178373018e56cc2bf9329263e0fec1f9809d05ce26f204ec63125fe0272173c79107b5031e0f9821f06e64b5cbcc93a7094608bc063857b05cd128e98f938d2852571ca6483f30ee9031e1179787271a031a24ec9bd07b7123c5304373a5ae08bcbcc93a70ae615d49f7931f05cf0b9cc2d82f0843f195c10f433f996236041238c2283cb31646c18da2818f10dc0f2858d0a02554406341e581f20794063c0c714c1087e10f81f3108618f424e833f0b0e1614ad98799263215fc99485610fa21f7c411837307b611ac3968189015e4f4c3ea843b15c2104e1c1917687b74ca43cc884325ae18ec9f980ae86e74ca442192ff030a5b0c98f809d07f64b5c3d884370d7620bc251433f908618f426d833f0b0214bc29f85410dee0dcc05783db102a1e9c19b86b908750f6e16080af0d7611ac40a83a30ae10dce9d3884325ae02bc35d8815082624c42b8433f89b6210c31e97870a4e0dcc4e694012f0e04fc0c480af01da1c9c2c68a7d2ad20cfa1b9d3f3058202bc35d846b102a0e8c1d68571117a0f6c523850118fa0dca293d3a710864b5cbcc93f30a4e02ba26dd3a70c7a4bfc0c296c325ae5e6435d862300fe136c173931f1042571ca2185a68c474e34b6184370d7620bc17385010945149e40a8623027e1f446f4449d843e07cc24e874b0a4d1bde9f980d1012e1bda293c843002e161cad993192652208c29347c1887219f421d452788d61cb40c280af27a61f5421d85268e5b061440a81410e5a4f543ea449d893a1d2e2bf80168b4f4e9c2d3938b285253243ba449d843e07cc96b93f32f32210c00b85870b0a56cc3cc9319265215843e887df093a02bc31dc8150282174c19b802927aa130c1f8876b08c112769f9931f28861272311c815027e04e40539424843f195c10f42e7886e18ec417874a843f07cc092856d0aea005c10f85531b95087eb48844127de0b9c2208171112a36c466b81ef0d02087c8aa42e799b636d40968681043e0b9a0f9c7c10c4607cc32b8cac843f04b410f931f0aa23efc89b81a7288644ca3e0c62303e649ca3a5d42109451c2eb94851c8a9b16942ba8585105257042fd84db026a1532311c6570c45192e63f8790863b1a3418e463b886e20ccb85462383e621e465344bf8e9628dc77944538d1e18ea1e2d5a9015d0c3e9f9830f10c90dee229870b13f9031e06384a285cf06441e295a906f507ce0f986c484af05e43e041f38cc607cc31084bf030a05c4325859d1492188c41489110bee04d42798cc903c6161c428825709b6009417380d11469188e23786229493622c690844703de3ac48a6914b08de19ee18384388c9712fc0f981710c4206143258cc926c207bc8aa464b8cf6192a51ac6870e96205454f4a2da312289e4199170800f001c7154893800e224a3d8c0070f611ece00387b28027001c00943c1800e0f024eec0071c35046e003811a93b3001c6ef45c3800e170a4e9c0071b31271e0038bb48123001c0484569800e15a24e1c0072d4d1236003848c9383001c51a49b5800e31424d9c007260926560038b8e9313001c5894987800e2d424bdc0071385257600397d285f3001c17c40b7800e02da36cc0070db1) (ReplayFast.packedGroup 6 0x230ca57891092531a2400e801b251e2456024804b015d24464eb80670092012c0358b1506660c6c51048c380d2019c024804b00d601b41e683e1079e2a1a344c68914064ca444a89fa918321fc506476180ce1d82426c88b140520461d195c5284e27742374005aaba513c2e785f7100600123e9c87924e91df634786851ba51da6b848a77038e06ec8b847038b3a5fe40af94a5104a1e84bb08503262e0a1404187690af222d4a518703100622f23b4d4a5262e0a1441287a12ec2044430c89848e7b529498b82850fa604d44c2472b9aaa36d44d68dce8de3225cada83428ca72b14211840d1a390f1e1e583c70155184e21a881116062dc459b8037170e20f41a2939b0d761ac43f9892b13622d92287cae30dda0cca221c88b17b50f9e287877d08c10c56571894883cb195c0f24219839640aa0f2c2190e560b149d389052d165eec270846d1912079418a88690e8e500a18ad7bb00ea1f4441183d919ae110c18a41e583ca1ab2162c6370c6a1d1cbd041e5964a10e40f242198e565eec9d389050c2611b442293190f324ca432987d10fbe202441184410c6a1cec9b6816d07ce24b4495891d062a31cc06b8dad1b6a358c65c9397122a1acc162878d047a086461497ad0de22f7218ac16d08da4db41f3892b123a31549d389052d165eec270831518da5304659431582da11b49b683e71256247418a84c7191e5304669431588da0c52395d3a7120a5a2cbdd84e108da21146308ce91a0633d42638c8b1a324c649948d1d0fa21f7c1e7873b062b0c5490d446d88da1cac63e8b3a8e57103c20e8c7d163518063c393c287db4b1c22f40ab8156326439e8ead0156326432f80ab19321cf41f688a5030a31dc62f8b2102de1a440f88671040645521f6c965001902ae0558c77114a2914989870b114a317c4248439081e4cb49d38c8d002e56cc2ba8c7109c231ac34598688157212405588a518be05e43008891111e103c00682f10ed21cac322857f18cd0e260bc8597068a11541f6884d07111da64528c5f2e925d1c60689cd18a51806342868118d64fbc63840ab8156326a2f6c5f915d61674c048cae8bab45ac0e99124843f5ffc10f93f90bda5ffc460821f27f2175210fc841043e18041b68adf102a17e2300c8c12ffe18042eac82126321752300d7ff0bd9087ebff88c10c02087cc0685d596fe36f210fc6012ffe24442ea821f0bda1ae635d83ef2b8d17b61b18dd1112e370a1b1c88517d9087ebff88410bda0c1cbdf836308de080c3b486b905f64534442821f13a917b610186690ffe21042f693bf147e230c05745ed9bba2054410882908de02322eac9110ffe21042ea8caf0bda25ea488d3ed0009180646097ff0ffe1994bde923f0c01222640a88890bf51da60fb81ef0ed1230644a88c1104248ec52d4363affe21041838363069210bca1848c1affe341a3e7c2990a1605e4223840b0f9e1f241f4487baf7a22e23d7c6bb113200da3a6c0e90f5d1a8604a89bc8b1310340f7816f289224a425743438e9a1a8459a8769163a0d0cbca8589088e2d8c9fa8bf516da27dc31e868113dd1d36c0f874c8ed35f1c3a6c6a1166a2bfc14c874d0b12111c5b193f527da2db44fb8b410d0227b2350d3f517da2e0cbcc8bed170616241018b631652113409686a108ce5a7499d83d9263e2442350cb2927da2d042518aff0ed22db42858bed170620f458a88c116f5162662193ed27de56cc2c4453ba26606ec8df41b38a6206ca1c9d155229a452415a859d0e75087e9fa89f702e25ce421783492dfe19a48b68bdf03de495469941a7815e205429d41a3a2aa45dc0d181a721563f3c40a839283230644be3821e87271af4057421fa7ea087c4fb8185040606440f793ed072620842ce887a872745543508fc107261a0469980a517bd264e209914b22ee20544ec421f840606449fa87ff108210bcb4e957d267e087c19a8beb15b22bbc40a8992843f10bc10f499384060cd45f58a7d045e29820c8c99304061ffc9f694bf2f324b5c4ed83d9145e064499496912b8e2fcc19a8beb263e4f8c00c4191840621041f983ef0d7606444ff881503de5c22517d78f1bf527764108742917b22f42f8945e93274fd44fb81850ffe003442082031372264c2de88150b6a023439d8a2d13ba5c24419915093bb071c53b883321fd27660e586c893274fd40c289f7137219a44c98203104620844ed83d903222b9c8a449938cd24c64987858882234ccc0884977821651021b7c36f0b6d17363e885cc92a758543cd96028cb3254c5bb868516bd0eb60b296610cb20eb40fd49318a02280248dc59d17ed224e3b888928f030a443c04615826a20a430a457386da199498786ad0fbe55740b08573025224660148c0e9223443424b912687db20741f648bd8e864dca42dd46d0a1a25dc4844813a7de01d4103c09d0d59046e4ec811b040d203e218927109451f4e02593c68ef31d0c0a046bb8b3a1ffc397457ba4ee05e42238813145d1026204883f05320c8c127441582f2246c2cc43c5864615ea06bc3c501ae34c469788952b6a34b21f5c4170e560a6420a83eb114e620a2f2c141021a1aea1e2cd2f112e34aa06bc88b1a5d0266a17809901ad0f0e2ce845e85b31fd406e865705b236a21b6c3c50ffe199442d85e5085e215c3bd874127da4fe4ada88410c36))) (q (ReplayFast.packedGroup 6 0x36e226812d0b321f342d5407b81b6155403d80e10b06273465283cb025a176423b94e50afa5be415d912a88ef176444b8d09040e517c23b81ef167511de652812d222a0aee345927b19d1038606d807b1086148c23b80e10b0215444e687a710864ffcbc784ab0576197ca2142bb84060aec05744ab8eda12aa15dc2030bb256a4a2f95c50ae22cd4302867705751546332847681c311dc33280db01c2152644b819088ef4fd44dc967308661ffcbde852300f617644e6857701b6332c23b80db139a15442a488950c25152632385488aa3327c3238b2688ef154409684768aa306148808895166e05c467d4549912a33ea23bc8951941036e2aa807b139a347406d8ce71946176459c81ef08ee18ac2a4800d040619dc2a844779672328c09685d919fa0614340817122aa539488140db81b6153c2c68477001a155468e8b3912a24ce45e2877b1345036e2c6800d00f6256433980da8b1b01ec4e68ca30aaa34743158cfd0d0217fc471858c8bff18ac67e85972612189459c455580f617643d388490b06222c2ff8ce70a0e21a440f868b1a062d2c3c686070aaa259a303c07b0bb2222c42485830bfe1e9c1048869103e2d2c673868b139a328c096881d0bce180c16c45ff841217f6482835d8d520d7223bcce719fa01ec006847701b5160e03d85831a3a33f49f5897f11d233f434089cd1946163659c81710c0d160e0c288970b06222c67f458380f6273444585d9194a2cec684812d0c8e05c434086af2206180ca72820680f7500403d457d912e342203dccf300f6225c676407b8afa500467a862b0cca56d40fc93f919e633bc6788711177a33ac2918b33030a191c0b880a5231a01ec7e6457da80225ba2bbd5a928be050409f87230ba2173c014807f28a50c5657183150c724b522a6cc190a9a3064ada888b1835153644a8c168a63357c297c6d503c24ed2296c197237d14762988577022e069a28bc8950155145623894b48a231eac45c45018d9e22ea260c3a1114112f613f8c3e877f0d3c36183bf041a01b2256c829130d12ae07684bc89171a042c4407b80f602ea21bd1b9265e46b21fec79d0692201c26482a5108e1dc42538329293259949f4806900da548422f8a4d06250fee26b83eb0e7a17e21f5c4d70e050f963a4874101da163a1f0c15f065d0f5eb7f9751100e210c3b880490fd20e5c46640dd8cae03743568a4f1b51006e00d8812840f006c103429f80360a7a1e8c01b0e150f3600d854c872f006c35f409d803602721aec01b0e01098e00d826286ab006c28e431980360c621a0c01b16890cf600d87ca8657006c195433180360cc219dc01b06b90ce600d8b00865f006c3864317803654ea172c01b0bfd0ade00d88b084e7006c45642298036227a0fac01b1119048e00d88808017006c005411b80362142059c01b103502b600d966c8107006c3fe406d803612aa034c01b0a2d019e00d8338805b006c016404b8036020a024c76f0f32210c024857f10d24ca4ad983f108c214b429785cd17260ff2024c0492b66006c3cc857f0ade1dbc3df85010b060d24a0594b3100e210c9f9804b252e557c0338069126a1304b414069803614041a4876f25660e0414585cb0afa1c9440284ad024608a401689950fd20aac28a4067862a2e4c959404b8fbe4c62024c01b0692502c3cc94b300965bfc024404b80364ca4403876f0f32210c3f488550096207c466404b8036210c3cc876f07f6118428887e90692502ca59880707a2012cb3c8875065e12ac0828b09129214ca025c01b00935c8cb708381050e15f200fc17707d500767df81cf1f35006e00f940500d2019c00e801b0092012c0c181ff015d007e3b08049009602bc872806d24f6007c0fa406d803e38d2035c1db220501360e3905c803f013408d801e809b01a4024804b00d64c6441193290ec201341ef891507e6122a026c7610092007400d804b030202ba00fc0490096013400f80ad015e43940368355072e0adc21b406d803e013443e8abc803f01a403381ff009a15d4546801f009a1a3c3458af52b662a7200fc04d003e07bc033801b009241942bf80c5016a29e45188fdf05ca029450f404d803a013400d818100ce01a40ff8914809f1e64230404dab9a01341f290e4809b0134034801d003e04a403381ff00362874059804f04e50136034801d02521db40268049009601ac1f0831723da0d3c1df87d100da0fcc42c406d80ce007c03481ff00d601b44ff94eb190901b6034806700d601b45fc8913066710c4201431780d2019c0ff804900961484057876d108243941fd83f308c218c442e42f98c621e42172c29d06521e749e542df85f211ca15bcabd153a1814576404f80ce01ac63f804f0665095e32282568237212443c811a8413222c448800c82372bc44458af4809f0134024879d062d007e00f806700d208244268a0700da4fb4ada8965056e163200fc68908822134503884100d2019c027801f00d601b449485fd13c20cf43bd83d7102e52b4be3871710ba1dd44f887d114060f341e3811b06822c5419d867530f627d208dc29d05be0b94181811a87af0cf42fe884d140e01a403597c707ad0cf603585fd00d20f7c494884d140e019c3ba980d067917f63448a030bfa279423288c08bfb0f8c50189290d122134503801d003617f450684690302) (q (ReplayFast.packedGroup 6 0x270c0a38f3880af002476e80571cf60e2c70b86b70d661ac47a5805f024204dc1d3880b1e2616ec7aa81a500c2093447b88c71272166c12080fb2b1a3d3a09bcf4b0242002476e80571cf60e2c35b86b30d623ce409b81491e26093447b88c7127255cc1208ebb1e9e17bcb3841498762051e23e8f48826f385c137827d04ea3c4c7af8efd075e0edc1f64121821e17acb6c406184e21b447af405f80123b7402b8e7b0716015470b86b70d6a1acc3588359100e2f2c1d3880b1e2616bc7aa81a50242231446588f5127e093403184b68013385c02f8e17028e3d7c1728f250012250c0308f4b0b7e16c440589c31e7211ec7a44009828e3d7c02b8e7b1c2e1ac446788f3029a3aec59285eb02923d2c2df813710163bf40048f388293042cac68f4f164a176435a86b300c213942954147828e015c73d81491e96018449d8943119e05344a28ebb028a2c920a6c05501fe54c408e8e2f033203bc9dd86a71ea905261c58e170d6e1acc2df85b110163ce413e824d1e260ebc1db845e828f015c73d80551c2e1ac447b88fd118e23b449c894f00c23d2c2df85b90b623d544058f3900123bf409b8f5f028a2c9475d80ff2569051635a86b30bb217bc7a784e9099904de27d82e526ce283c145802b041e0c5c17195a080c31ad435884b70482138c7a786ab0bde555202bc24500ae3b7470b805f860e56f202bc24500ae201c79c8e1708fa3d242d989c280af385c02f40559c2e015476e814d02aa054c0a38e7b1ea23ce474b805700bf0e7c1d581fa80af015476e81471d2e053473d810302aa3d4403086b50d661ac409e95e30bb217047a792a91e950156030805f0d6a1ac409b805512ee3a5c0a281491cf63ce427a88f3128615a202ac13700aa3ce40a781491cf617a474b40559d76015c02a8e170d6e1ad40ab8e7b02a203fc7a883690ce6265c314889a86d3051474b81511ea204dc70b88071179055e09b80611c2e1ad4359865f128e055c74b813d048a17644038369099a1d8c7a7415780ae0154030805f0d6e1ad4358814b02023d4433a815711d623cc44d89430116022472c8e2f2d3e148c25a83768ceb197c4cc8673826e018402f86b30d6256947af93b70e260a34c15465f80c2017c35a86b111da24e40ab82451d2e15a60a584b71ea20dde2e08f4a82af1adc3588376826f017c35b86b30d620e2c09b8f5102a2052c0ab8e7b1d2e3ce41d38f13049a23dc476824506ef0d641bb824a826f0e2c02b805500be385c35b86b50d6604dc74b8145029239ec79c85691e26093447b88ed09ea3aec080889d0c53022c0448e590d7a38ba27ac6b70d625fcc4d284f48ad304dc74b81491e72051473d81431c2e0ea42b444f586b2092e1118efc826f0e2c02b805500be1adc35a86b3026e396412580fb0216040c75d8e7b0116053c44e8f3911ee0e9c1268f1284970e2c030805f0286385c35b86b50d66572cac692c10bb23d3c266894d11f60934125413780c2017c0a18e170d6a1acc07481372b96563496085d91e9e13344a688fb0c52092e78983a7075e3ce40fd814f1cf504de030805f02861adc35a86b30052008409b8a29020603441748e7b0a9e053c79c83a707563c4c12588fd129e132c7a784f50f023072314c6b70d66092c12682e90716033c01093728c4b438c85581d12135182e17f926c8bf7487c0ee907488272ff41fcc3f903ae074c81d43f9a09e077487c41f588a2113c223844d186e342ca638cc681e3571c078859d0c160ba44108843068607d420986c708ca080c1ec89db0c4a0fe42fd894b2c8e023cbb3970a8bf720540fd85fa8c4b367440a8768882707d407883430322182c174884313ee061431283070406317420981a28c4b28cc3054413a296104c0e58815209a591c19b41f581e2510c1a1859d0322182c17488211086080c0fa86c708ca0fc41ec89db0ed220544ff8d730cd6387431441f58cf611aa078d3ef10862084bdd86250b3a00341a181910c160ba4101886d01e207d419b93e30cbe11ac0288c5d137a5c64309894b0b7620cc6c3465f8d8e11941ec89db129507d6078834303222084436820310865eec312859d0c160ba432f86c708ca0fcc1ec89db13fd03c61a18191104221b430582e901e207d432fc46b00a210e20fad7c301e3167463788e100ee5014b4f882110da080c07886c708ca07d44ed938d2e1503c663780f1280a5a7c1a18191104221b410188432f76189430582e908d6014462e89bd1c660ec44c98dc903ae2eea312c59d102a376a309c9c308d5182ea0095b31bca30c21a1c9370685181e1b188868bff1a3c3458b6a860b0c14096868b098e1b8a1edc3db30b514463568477af0e262a1edc3db2cea11da1edc7ff07b6199423b43db909217fc127c40707b6141c3c388950a222e74315885719962dcc39c877b171220f458286b10646181c59c842f114a52cc1278b2d052e245c267881f13bd181e14c97ad125a4d4a2ffc89906850f6e44a8b5a86870d0c5c040c7818e2d9c1ed95b5112e2d8a2d5c7a50fed1666194829d2f9516362118d1a8b0758b411b45818d0262022bed3ed2dc6182c3ff836d108215f44e9816102521f7c48c457dadc60db46658c4a8ae315b42294555a8be17a4aae4551878e2cb41e383cf163111de44c834285775c8cb6a42319b7e48c2070c1710461) (ReplayFast.packedGroup 6 0xcc0158f4b09f2010c35b86b50d66153c7ad85e109a2251c4a6889d11f602240e38ebb03be3b741178f4902d20ba4185804b306e3c4a037c0091d2e07747ad406580123a5c7ad80651eb601bc0048e9703a65b0c75d406f80123a5c2b1806583ba396202fc0650d56017a032c0f300563d2c29e84f91c2e29044a9856080c700ac7a585c11ea2017c0158f4b0b8e3d540328e2f00c63aec02b84f900123a5c02a86b70d661ac407b81612fe6012c1ac8f5b04d21a4c0378efd044623ac47988f512e618242778f5f06322f9c79c89711e2501be13480570066002474b804300aa0a2c14482871ebe3ce479280e30145018e00480631d2d01960158f4b006613e40048e9700861adc35a86b10a7a2de475d810103763b740b0822d015a458ca738efd04d2021415688a2806b139ca4a8034806700ac7a58031006600bc73d8efd1c5e08b402f406383a63d6a02bc00900ae3a5a01ac6b50d66177c266402b8d6a1ac40158035026e3d4201ac02b0d6a1ac425b84ff00b63b740b480f7009609a40318e7b09da139401a8f5f1e9e23dc18c823f11da3ce40a78efc80c700ac35a86b100c63d7c27684b680c700ac35a86b1096e140c0b286b70d62018c2728f4f01063c9402d8edd006a03dc47b804b047e23b477e822304420d6415682b3044a38ba015c02b00bf3b7402dc0091d2e071c7ad402b928223ec015803580123a5c35984eb09da13947a88f5f1e9e05a407b8931063208fc7898f3912e23bf2015c943119e24ec4a2803500123a5c02186b70d6a1acc0158e7b01fa05ec44d808500b63aec02f8e2f010e396425c854f099601861028f4e80bf00ac4a188cf00123a5c73d817b0d6a00d449d80430d6e03f444d88d900b63aec02a8e170d7a0ae472c928d02ce3ce41af8efd059e3c9413c80df00c9016e73d80091c2e05b40ca808b1c5e1bfc72c402b805656647a8402b80123a5c01580578bba3d6a015c93912da015430486971eb5002670b86b70d6a1ac4004802b1e96015c02d8e7b020604f402f8f4f2bc617d42f98f5109d612dc4a088f109e6258c41d8359138209a4125405f8012016c73d813d0bb200ac7a586b30d62279c4a389390481016e004805702b600ac7a580550d6653942ec805b128e25b44f38f4f0bde3d4427586090d22567a02dc00900ae25dc75d80ff00563d2c01a86b70d6a1ac449c81471ea217bc7a7804709ca227425a808b0112148c72c83c91c5d015e76e800900ae3d44b308ebb03823d6a02bc05b001217a473d802b1e96015427580611272250c4b688cf0c1255cc2ec931f1d7500ae02b8f5100563b7435584f928ae20ea015c02b09323c9202dc69b1eb5015e27c802b1e4a017c76e805700de057402d406f9dba0024025938d01da3aec0de8e5880b7124c79c405784d201f403c805f1dba13e40158f2500121adc35a938d027204fc2f48ebb004203ec08685d91cf6015c0188f3906721e147af8f1309de011402d80e51cb2022c44d405f89f200ac792800900aa1adc35a815b107625dc07b82691d765394a2085e90bb2008407d810d1cf600c402b8f3906721e147af8f1309de011402d8e5901be022c978405b8d6e08143608f4e80af39ec01086b30d62015c7af828b12623bf4789835f2a820ba417580cf1cb1015e73d80210bb23aec70b86b50d6613bc09089971332251446384cd25ce3d3c7aa85c50fd500ae00484f900b63ce402b8edd02b620ec0418269050e3d7c77e802b1ea204844cc88ed029e17a473d402b801200aca2f405780b6015c79c402b81f2057c1f0808309e209a41438f5f1e2600ac77e405b851a01ba02bc1ed092e3b72015c0330d661ac40a2805700b62532004c05f1e2600ac0ae800904e209b47af80831e49002608c8f4b00560024144811d1e4a01be27c80f900dd04760158009051204647a583a31e9213e441d84811db900261c586b70d66017c789824d11ee23b408c8f4b005605740048f510d623bf449e82ad023a13bc7af808305223c9416482b31c5d04761c586b70d66017c789824d0d6200ac08e88fd130623ec73d803102323d2c0ae804500123d4402a88af01b20ce47af882f0e29047608c8f4b00560eac1cf8e170b6d046601583a31e92057402f8f1300123d441c586b70d6a1acc35884eb029209c41368f5f1e4a12dc4a0893b11f6251412882ed1cb20a3c27b8f4f099a176c7ad402b80be3c4c0048f5107161adc3598f3904de093447b89390056051c7a5402b87163ce402f8f1304de1adc359824d11ee231c0048f5111fa260c0908f5f029a39ec5e588ed029e3bf408f9367005656840138023141e011402a8119023a03fc0a98eba82334d9c01595a10da6009c0118a0f00621adc35a86b1023222740a98ebb2b0e4ba40ba817319f1054e0c081830f86172c3cb9538823f1b4c9b3802b2b42083c013802300aa1acc358811f190603fc75d953903061e5c3ee414f8d6e1ac41af8222829b00247a88f3907161adc359805f1e2609bc12688fd130604847af8e17020605640a48f4b025213f4450836f05161b4c1d9414987161adc359805f1e26093447b893900123d440a3c6b50d6204de27584b682431acc358883504fa13bc38a40618d6a1ac425b405f874e0ec479c847f1e91015e2f78f4f008e01540a284e90a11002670b80091dba015c2df85b11016))))) (q (q (q (ReplayFast.packedGroup 6 0x4f65488342814319a40508b9b0cc601c2050c663014104a643f80aa817322141a14073817201ca05dc5970ab502e6055888b0de22c8a050c891068501ce28b8b1e80e3225c1a1406390ee0d0a030d45d2ba100f601e877b1d5900a63ff80371082271c01484f90b9900f60f7803c80ab07b4095819300e100f601e864d00aa1ffc42b876d02860db41034055806e080c02a97f300c50156665852300a900f601e80610406018e01b96730afa2fd2030c03d0a4600dcbf98ccb00ab080cb71836d189500f601b805500c259cc2039769007a4a8423f91b2807b0154030803d014259cc20397690ffe215c3b68037154611fc390932b2365018601b803d0142015c1b882450255015602a93f50309015601e80a522a65ffc030403d8a4600dc01e83e300aa3f74b518deb1bf10156a7380371996262c0b3816120023eac02a8062807b148c55c803d017202ea014c037025200a42d18c0e80ab01ccacf86ab00a902eea808fdc8173332ca7396d702665b8c7f987ad0e524082039c16702d2400402ad01b10660d7c055403d8a4600dc420803d00aa01cc7ee86bd2d4602ec05c97ef00ee00848a99063025607540b88139238a118c3114073806e539cb6b8ff32e4a1254800406380c6539c099823b1fcd018e7ee823923310156291817d00aa3f74b5180b9012618da02ad4e7203d00f629187ff10ae1cfc01e940319f500f63108171030a015201bc8072fa2150c400842f10ae1db401b8145007a2f0c67080a503de05240318cfb030a191c02acfcd29ce454a01ec80710ae1db445c813d006e201c42b876d0a8620040a28147179a191c60281770c425f44203842f199606140f7844700e6454c8bd88db02665b8cb6b81b9036e0bc4394916700aa463424a861717f600f48b74147827a18840a28037100e215c3b697d1080e10bc4008543030a051c0a68153139a049412c8c1f0e1234920a9c6172f7e122c06b414d82ee029432382bf1f9a02ec077849922a5051e0bb8d530c8e109209ec145027a201c42b876d0a860d640a3814d180a18ac63a414d828a00dc09e880710ae1db439c97d1080e10bc40085431996210414c81491a6e018c0c280a503de5e4c49788df036a0db408b899518965b8c1b84145910605120a4c13d2d1620044038ccb06da589492041458a86332c0a48145006e201c42b876d2fa210bc1ac814d030a22540f9808703de191c8a981332dc65b5c3948870829b60fc6674149828a00dc40388572fa210bc4008323112a02942038149029e60fc68f816f0299053e0438cfd029b111c14c97f1063d052631081710c8e06147e68acb22cd051e403887a828b0514400880710ae1db445c8d16828b20042a183c5006e04f440388570eda5f440a28335112a18ac203842f030a30840438d3919c6115c38491651a4e04942354145827a18ac40080372fa210bc4e6940101ae22546558d390916338a01bc145100e215c3b697d1085e04f46658b870a862c0c0a38b2b080e1d5c4008b47166e00dc9cd892d02922d64c2c86b1166e18ac9f78b7105e2031c3f98ab682930a64358883f0a0e1984ba28b99171a18ac0a49296828f5f44217880710ae1db40a28b370a862c0c14c813d080e051c5ac88b9173218ac31c814996e21654bc84147900e215c3b68145024a61620a2c13d100e215c3b697d11002150c66588b9112a2e745828b490c560c8c1278b7327de4e9c00d80c70e3e277c09992370d02485a09ec80710ae1db409b880710ae1db409e814383222a8209ec80715a9048e08285b3024504de5bf8342825f03543cd858e824319b450c411f8eca142c12b411d8c56079208cc8791959001e2e48006821b357c55f41038ee6257200fc649003d04060b4872c81ff211c6d740fd8b66170a07dc75107c903e62ce861481cb529498b828509ae0fac2fc83b10f4215ac185825f104a4e2c03b965c81bf0a8c29a40a38fb24e52045c7d70fca1fb43ef859d10c60ef2044c29315ad021e0b8816f19f9021676680839082021202bc05701061af433f8085908e210c422871910f20622041c0571d9a1af202ec6110bd9015e02b8b4d00b901be17f934080bb015c02e8ecd00dd017602b805d159e01be40a826480cb159443283e50f71018e0b8816f19f501860b789f880bf140c500405d969a015e504837100ae016c0e99099032a3ef202bc37101d207fc1b8820302860dc40ad910121523f3402a80fd00ae04bc46b897302d235340b38aab035a2b5c02e805f00c1015e1b881691a9a056c02b910080bf01f413c826f04ea09f48b3915d22b24634963805e80bb1a4402e860c80c3050c1b8815b220242a47e6805501fa04bc46a8691008605a46a68167155601f401780e906ca028cb2b84e7231a405436e94610ac654b202fc2cd04225aecb9197bd0621016e0748ab280ab015408b80a1032a0dc4074838b026607fc94e815b155644041c8838f22ba2abc18589f280ab045c050819506fe016c02a910080b7045c05080bf06e1015e2ee918a80ab07748c5403581de5a62019c5f10ea900ae3d8838c800b167400240098012016c1018edc80131a440158f5100ae002474b80551eb607740e98e591d7600d404a8060805700cc0378e5900563d2c27c8e1700b60eec3558edc806701bc72c80ed00ca3d3c02f8e2f00123a5c0318e7b01fa) (ReplayFast.packedGroup 6 0x295c3ad40b790821eac3d2930f0fa252fc52b833523ce496c945945904ce084c90b92f523f6008c05b855f078e10bc1584039911e00e2061c681103a20e41c4884b018500e644a87ab03c600e4a0089cd1b6a03d46c4868b25ae336c68e858930b503d63d581e30072273466d818b280236d400d92d703da347407a85fd0aa503d61a2844d0b2e1a040bc949f11c612ba01cc7ab0316078c62293e1007236249f793a7024a5a4400d8db51c12096c66d94e5048e17f412c86812246446c07a89a080731eac0c581e300721a2c3428db50aa6001402897b9023900e662280c5089e1eac9f081e3007236d4988879f1c1207a44b088a905e60bbc68e82472f72336a0f4c7ab031603143008b7d2c96155c12c4039988a03142a7844f0f564f840f188430bb200e412d8cdb04de09c4485890f123a263c47394c10c8207ac0f480ab1c1205b40f68497100e2eb440f877908d64fcc54384b30ab109c606283dd05de1314387823d103e523a137c0c5089e256c4b0891d11d222a4a6081eb296e0bcc055816d180e5bfc68e4039988a1e243d585d903c604944118d89018a00e43cf870f1c1220641ee895b12c2263c45486e905e608f468e94d108ca0d3c2eb40398f5600e40f1425b912a2efa12cc7ab1aba154a125d64b0495095e07484b915c9095666e887919b50946308820680bb25dcb308206800b592c422861124f6195c002805c81870d1422a85970e6216042cb973280d7030c209806b20a9093e0e59148837b06f482c81c120f106f60de81d7236908d60e981d7208108a683c81cf2255034e98f881502164e34069810c800b2054002857680530db433286ad02c200a2102c5eb095907f61d08a428143028433541bb8fd226dc230416b8d3645420aec1f130d50566be380aa825f0d54215851f005903463cc927b01ba52f43fa886f0c3a186c28f83f300be11aa019c12f2b9a0344019813d013a269a09ec6ad0d3904be07b929d149e1b6a079c84727a603b43f8812e81a30d24a058049100e4cfc0688033108e4c644118159072e17940799329027a081c114822f137a5ebc247869505f229820acc0f32632208c1a4940b0092201c99f80d10066179409e822f040e19ac193877e827b034498c88230bca03cc1a4940b080603ec05740f3a632208c1a48a4f0d9903461a4880701a205ac09e8033069205742018159271a211cae780f282d7211c183413d908e05743c8834908064b0c0ac80330a4211cc9c68461040a06ec12c813d0ded05761a487490e8205640ae811b04a2589c1a482510e921d041c0828b0f7d0576ae689a682b30564ae68077006605740b181671226269c04e8abf0d8905760ac82a506920a8436d838102c223443ba415980ee01fc1a48807108e4b0c201815d02b205ac239824f10521fbc26086db077e096c1be87912f924fec95b416b869201fc03b815904d2057423992c282b30d2420192c32e32056436d415d8692100c03e8033108e1e7426486f7027a05ac0ae815903f905760b5879d256605740fec205062607f42fc4205812a08142fc416b8f3a4c5c37d96c3187504f6264834908064b0c403884705fa083494593fb104a08d436783fc81fb0aac01640f3a7a217e2019c4ff069203f4959816b070e0a2402580f301ee22d408d8807108e187c01995b3267e0de409e40fd82ca03f408d8b932b66095207ec34902ca095c07e8a85052238da07ec0fd0692059412b88472586100cacc83ad045e1272134c24f1bfd03f61a484c9281650c412a80fc84b30a0c13f838084ab16f440386111c5103f63ce85bd02ca13fc30f80fd0aea2c5c41596a50e3a095437e4257865e094614688c8849f0f4c1ea804a849b603455040e18ce20384a61924681a31674397405f8ea6046c19580792fea034402f8a928497195c308968b00ba00141e685e884830904419882f200909067ff8831203908e635482028463056c11c815b02ce01f41208fb71f223efc0ec8fbb047e08c2120c1d303a2090211fd381047e53ca120c16700fa400c7cd9013049653cc120424b9c8201f411f8241892a3fd211fd61b06021dc41ba4239839e075c7df4231892a3ed2116c22d10f2222c4ab8c46845b08b443f8c45018a3622116cc49018a363208cc119194e374a112c3f903be07840ec9030844720a4a7e83bc844307840ef904084235014708420fa0a6077488041fb849203fc63e41f398d212546ec41e5846243740d7900c83771ce437c41b7a47a077484241b5a0563e5c0d7907c811f061425c8095162100d610186a9054200d420187d901fe211cb7f87e10a6e03bc0ff8169266d00d607f81b701de0a8410181ff02d22604b4480dd01de07fc0b480350db65f5c0479641068206d20dcca830d0a313a0dbc0ff2fae080c515857f03c506d60998582835712942e741a3a43a44940ee907281ff0a840d197c901fe078a0d1c2a12f920b8c5618ac103461f84410881f080606ac99895d704065b8c905835d162e60bc28841ab85425f24bc480ff0eea24944a482070315068e560886883131dfc0d589bc809f210c027417d8d322a7a0bdc4bf0346069c0c6852c82eb080c35585ce82e71f4c65a416f8bf6449a0abc33128dd05562418d6682a705bc455414d9a1e0b8415a814d2b6a36520a6c8791b2d0526185965e828f4fb4583888b1609)) (q (ReplayFast.packedGroup 6 0x5414218821d93ee28b2105c02902fa080c9f686ed04165a7ca9780b5015e0084b6c420b82fa4fd401481f103220ad410184a9030a10c4509982c83e35f1c0be93f503e2271410588970355082e9fa818504b600a410193ed02fa473c8aa86ed09525a7c05a80212db208720f8d3ed27ea128c014820302fa4fd40c286a327ea021c00d860518b507b63d283e6835719dc3388d92817300a405c417daf8e05f40d581bba7ea0614014807300360d0c12d820316e62ce433892ec83571e8c0d5417d83561f649fa817d297e06120bec1ab0fb252b4be381ab0fb21f843f6827104b600a40dd87d90ef6215c218802902fa0b440f68e1902fa19fc014820327ea087ca4b827482fb00a4101817d043e122412c81f1041509c64208888843f11c423781f1a9260d441a9806882fb4fd4014817c83db10c401482030fda1f649fa884105a20b2c0f6869904e229941ce846e83db224c3de8579016906ae35d81aa837703c4ad98b7e835700a40f497c704b600a410181bb0b524fd442087ff02b2117c41281ed03e2313c4ed96cd0c861a1c26d845123a206148e386690862087c0d541f180520f6412d820327ea46d434c879b03e210c4a1a827d03561fdc10fc47325161bba0f8c3d908de07c48d741bbaf8e4fd401488410ffe05641ec820304b607b40dd96cd236a1a64449818304fa1c648a441bb90821ffc0ac97c703d600a40f6825b04060f649fa81bb236a1a6434388930306087a0ddc25b0052080c3bd93f51082313c4ed86870c86136c22891d12a52471c29081ba84e300a410193f50d320554138427d85420cca13ac20b0a2a1c6444289f684e34fd401482030d3200fc8e3426f931a27a212dc029007d09662268451161509365f892551a89084e31b86330b5a040a0f8c1f108a2111c63141f1803607c20fcc29f281d03f615480fd080907de6e7866d0bb216ac39581f712f225fc48e88e9298212bcbab80aa82af1e5c025871d02ad07d6c2e8dfc83e311442238d1e83db00a455041eb805207a6303834283571decc168431054219a4b29415990520f0a00dd3f50035054e8da8c7925420aba00dc029112e0d0c014889702b205c4101835900361ffc4208153030a0f3c01f81f50725054e0a984310052225c0ac817104060d649f6801b079e00fc1b181431a8a2a9c5f88907056a1a643e38cf707b23f520acc0290036225c1b18dc282a7006c014824c803700a444b801a829f07c48df414d87b2313c8da40298ffe00a20a2c00905e100a665d835d27f20db401481ab0ba103d620f841900e502de38c887f010d0186346868702990146206841f178900fe0f781f7068500f63be8d6f0d0e363201cc0510009002644a8008803706441a1400980721eac4418899001a03d40308899001a220c00d80390f5600242d38ce502e207bc342890727da355a004c03d016e00249fc8685064600fc35887330d661f245c48df102e2207c5d692db0882216c61c403f816e1a143ae854f0d3e00fc0a29413099d00fe055817103de241c9f68c211a922734a0087fb195600fc06b4009815610643ae82ad086a205c0048158807b02dc5b983230156053c9f68d39007a18f496b897d1859053e5b9841f055a053c21a92711a71018644c800d1106006c01c806102a62264006888300721eac07ac62b01e9018605b862103da07e40f48061199607ac33392d700f6338a0fccc09101e347a0f6c0ab07c6111c0bc94cb125e229c836863d137107a6055862100c207ac4e6940103d2203c5db8bdb0c96266a0f5cba5101e1532030c1f9089e0314342850d160a05c40f78061247e2f6a0acc50d08321e1c34f8159139a50040f48447117d07a66518d0d0c9633ca0accc19081230e20a2c3db169102de1ae8036803702dc00d8ce500361eac01c8883154203d6bd1865b1aae00f42d3401b816e00e452d87ab0c5635b409293ef261e006c9d3969129ca32f403a8d931012371c220812d0f06051440792d701ea188c19a9122828b18ac0a2815383f22f8a0a2c62b19fa35b49f68d39024a32f4191815316e503d63158dc7197a203c96b8623135630b419a890b048e44844c79758816f02dc338800d0d021a1c01c80f51b6e0db43328029096103d69d3814501ea111c0bc815927de4fb46d580d70d661e0c28581f917b6102c1f44145828a056691f8d60828b4b5cbcc8621101e4e9c41e93ef27da32dc6d58bdb184e035c3ae897481eb339c9f78cf2816f00e405b888301ea339c68f81250f4a4fb44378ce300f611aa07ac899001a00e407a81590cca07e40a2857317a90566205857b11fe4fe43328145015615cc15e8d7c81eb05e42238899001a220c6c580f5125e229c0fc8c090ada355c28587cf0b021e0c6db97fd1c1503d6a1d94cb02b2302205bc62100721eac05b8899001a203c0f493a72f324b5c6c08cd114ae0cd49f7801b01ea36aa05bc0b72f3207a205bc6e10c4200e43d580b7110632c46c5889925ae003419f8c23101e0c8419a8bd523ce0a5c92d928b0caa4bd46be40b7816e4b5c0f4c0390c421eac550880f27da220c6ab8c090a0a169a05bc62100721eac05b8c1111062264623800d27de203c00d8c2714ae0cd407ad4e513a102de41e8621007202dc44c800d27da203c6558bb70a16335459640b78dc200e43d5845d048e02dc5508473101e) (q (ReplayFast.packedGroup 6 0x119c44582b3057a04b41e5844d051e0c143c7824705220e643e2891f12420be44c889690dca20bc373404990420e540248937055d012607a88211086012423383870c760692024c0f51046207c4108843071e219c0d283870ee2129c2ba809907460c840248cb71b56358415d824720d61a146c9857f072e0f640c39068809320841c38823103e222c1918287063e0f2c12380c520d641a434283d9057e01241cb43a3a4b64a24bfa41a5888606921c7c82126520e1a15dcc27018a3582156c38f27c6101207ac823103e208496b838701ea012406b82ad0642031c1fa8287111636aa07ac823104203d4156ccb711160c8a07ac82110464b5c15681bb01ea061c1ec844d057647d418d83218642222c61342bb90460f640dd921d10420aecb918437027e127a1cac8211122225c18743938f3a1dc414e80130b310c16123878f060904ae02b812b06e107c665381f087230d3c1ff438780120bc44458386809b0774026438f854a50ba01ec119007a1a14648411187f60442166c2cd037504ae40a812a871b1a541a1438984160d1413842a78a8e064a0fbc3830a7645da04fc2a7013d006e00d81f683eb006c0fa43878036322212ac01b04a9028600d80a0807b006c01e4381803612ea0b9c01b02e507ee00d81fa86ff006c26e437d803611b21bcc01b18a90dde00d87c086eb006c3294373803616321b7c01b08910db600d8c9686d3006c362436580361042124c01b04910d8e00d8c7c8317006c0c542278036089a1afc01b148d0d5600d8ae0864f006c1934353803631721a0c01b09a50cfe00d89228673006c48140158036005219ac01b18790cce00d972c8663006c609432f80363802195c01b08750c8e00d8cb88643006c614431f8036358a18cc01b17350c5e00d8c068627006c6aa431180363622187c01b1b690bf600d8d1c85f7006c6f342f98036370217ac01b16e90bce00d8b0685df006c59742ed80362cea172c01b17210b8600d8b5c859f006c5cb42c98036281215fc01b1b290af600d8cc48567006c6f042b18036337a157c01b1b410a8e00d8e088533006c66d429780363112149c01b1c290a4600d8d76851f006c61a428d80363122143c01b1b590a1600d8db88507006c690427d8036383213ac01b1b6109c600d8cd684b7006c6c2424d80363102116c01b1b1908ae00d8d58843f006c709421d8036302a105c01b1a3107c600d8dd283d7006c6e541e3803638120ddc01b087d06ce00d843c8353006c6a841a580362f720cec01b17dd064e00d866a8323006c21c417d86d6140455f41778d4206020aec01b011a1f9c40a82c10d7a0cdc0ae86c482d708ac2ff8b5e82bb553c160969110de1e9c06a80770e4d055600d93290315054ea8295a9179502e6410859d0171053e00d8372829b0534758819d1c4905360c981a91c41051e83180850256414c40a8d7e810b1dcc0424143a08e06747ca41218242069455a4019a5a2006209bc01b0459046600d81188243409c0c9902481c3006c5dc888b176d02e64c5861930ed02a600d81e2810f006c64a40718f2a2e12028c3b1027100de00d89a680531d0cb6c401b8036051401480710036225c0a1401b806e00a4038854900520d8c0288147006e006c038817d27ea00a46408dc317e2107c04382b503de05c48df89eb22a9021e014817d006e006c64081470eda01c44208307158e288c217866915b207bc1264051912e00de014800d0bc6014403893f52b9a00dc68f8dd102ee080c0c2815c806f00dc02895cd0052003403893f50406061404386a302d6462201bc0710052014498c8823265256cc3cc95cd006e05f49fa88412b9216f45718949132a02a40c28c7a815300a457195c902fa4fd40d994f309b206140574051a7ea00a4006805105ea56cc0d54051884e00a4038820300a2096c20f800d029e05f405491551bea471c22793f52c8210d43b6932902aa11fc6e88c47236a054c07087f1151639144298d5700da14ca054c07102fa00a40288427083e0034101814f086a096c9fa81711ba2273c0a6405180a201c412d8029040605f49fa80ab001a2f8c20d867102e205748df8df501524ca46044051ab9a00a4006817d27ea2f8c038817d0c86221460495b3265201442209319104601c40be93f517b62f8c5e28121176d01c605c81bb017201cc00d807116ce07ac01487ff06861ae499f8b7e817307ac03880c700521ebc1a1407180e211040148343026e4ca43034071a7ea01c401483430cda02e417d81478052080a064c14715f50196032830e817302e49fa80c900e32dcc01480708193064406481ea836705f4014850e819306cc014834302f203220d9c16d00522104232820329b204dc3cc84ab0aa20f640de4137805204da0c8c1910c7a00a464e8342832306442cb8029068619b4313897f25c200a41a1817d112e2ce4a1d8b048323165c01483430cda189c4bf88e9032211940148343007e12bc44b8b2c832300a41ca415582aa0bea0bed7c7005205f41a193ed27ea01cc00d8b730c7e2d2428589c5144a2ce20bec17d27ea00a442081f1001a064410187ff056a082c10f8271153e06cc2da8815011a607c21984310e760872138d3f527da09c210fc20b02fa4fd401481f103220ad400693ed2d3e087c138c4a30309087e014817d04064fd4057817b0582) (ReplayFast.packedGroup 6 0x53941049220800304d40018001298e0334152823d06160aa420283572fce00b426a86f48003000c000823d00470ec401380cf0046008428d826701ca0502013c3b100f201dc12f802700a100060008847026a000c022804701fa01f48f891f32342120423e91e723d603ac161911081fb03a40678025004203f41a7944080fb04d4154807d069e084e07d8404841311f48e5407d8006097c133807d223e04fa000c135008a011cac385630aca47cc916820900020ffc1c887e104290006023804523e6000c1d896470bd250fc80c90e90002478a104c30b080108060a78472826b018c104800280c7000c02388450a3204d410e96b126fe084c35e80ed0ac60d7410090e92032472c0d082c900c6282a123d85500050876001821d026a000c11e83b7074e211410986bd048e2c943058682848f2114139951b01761f5c4318a9e847b011411ac047046904d60018045008e04d410e83b1046b158c8f941358006011492f82432e3204d41fb8977061646848f5849323cd04d60019719048604d4c2a958f07e6121a10ed31f0e46546a109c8451029021e64880870459083e43f801e8413042ca6e411382264dc20f3c12d103a25ac2f341b78e8a1d448fb400d801a08720d5cc93050621fc17e41a9851230ca078c0f1090a06a40788483234906a623c80f181e206a424891fe83531264078d545234d038631d80a881b749ec125405380a61fc2063c459173e1eda061c1b722690036006888b10f2302200dc32b0d8e06ea006c209002e1d2c0aa8441001a01cc00d888b003e2f3c5e28681023d006e00d874b001a4b5c4458bcf17aa2e9432281e71609006e00693ef261e049400c80e11116007c0618bc4802f184400d400d835222440d58017001a11ac0aa400d802e06ac039800d00321cda006c01901e2080c01f8a1b001a26ec93e83f3041d00365d180f117ae0d0c00c80e117a64b34182868b11ca2fa448e895f0f3e036c0064017af3206ac0638016835701cc0d58203007e084c4e680e0842703c496b8bd7025a0e2c1a18bc10656149c107d31f221506ae3d3931125ae273405d80e11116007c5e285890d1649ec5ea41a991162f8a0a7c019261d01ce2118369083a06a42118073084200640a7888b0f320f5c58241a9884602ea088c06f01d60bfc14081112cbd05161b3835e823b2a2411a820e81af035c8a9906303ae474206bc7770659031e0aa954708d502ee062814f0aea0da4062814f2b66031c0aa884301760c6406882e101ae1a2c17a811d2a8e201c9d383d105de0b9427083cb025a131c91088112279035e28681550882165c2c0892712f22c5448e846905de0d144d740bb91160da406b8145053a22441a180d110860554a0089cd0882031c596814f0b0e0ca43ea83932bd215d49e7828b02362d6c549861d05b21a2c11e80bb16e505161b4815508d6208c98c814e81af053c1b480c511160cac06895b3018e2c142bf888b16924c64ad9888b081e1f7c4118b2d273624ac497891d114e53049f5807316e6179432b9267007618d2062c0c50685034659c888b05d9032657e82f30c8a032201dc0d101ba1aacb6189bc803f2d9c18780d7001a00ec00482f1028a210c0aa8799274e4c642208dab101200644118cf3196e105c2c8892d121a06ac613801f1ac21a140d441ab85361e3c123839b03ba0bda0a2c03b01ae00346db806124f60c7201dc145007606ac0aa93190032208c23541ab81ae00340aa84410f32210c187801f25ae11a46798cb7068a489c0d4cd930cae0b64c1f82c50426186c30e87e900bd035e448830e803f007c96b803b835236da00fccf303560a1c0d48db71086003400f8bdb053a1f8c06b803b139a32da01dc30f082e115408f8d93131200ea00fc1a91b6e0c3c00f8d93139a0a3c65b41ab99e606a46db8843061e105c3d489cd196e164497089cb050e003432781ab0eb214646d2879517b60a3e337940501ad0a1e222830e835321e418740b3869a0d2c05984a1067505569ff954f175a571cb48932902aa0e1a07ad429300a509a024c0f504e9006e05c820680330064411882100360a1c103945f08ce01242ba93f303520a3c1ec83792e1506a602480190036119c2ba93f310460a1c10386a51042517c0d4429787e600cc9524291815e0fcc0c441a9815e1dfc42787068093006c4118019050e081c352882128be01d42338049103e1f7c0d4882100360a1c31682068353185c07a82cf0ada499c09681ef035207ac3239112851f0064411882100360a1c103945f00660fcc0574287803606963ef87d10d561aa452785d0833b1aac5278bf6803300645f9415580120bc444580f58c2e093412d830503c5006641088230fc25a4496b82ad103e03d400487df11c20064445932905e100661ec942d222255a426f931f28b20cc494e8019093241748cf91c305d60cd207ac82300924b5c410931f26520024178861711160f2c19897aa8037062c99480f5001a006c0248823103e202422084671116067415982bd051e0f2c096824708965a841cc40f58036062c0248823103e05542338891112e0a641518317052e0c142258311121215bc48083132ef6031200dc01b02a9031644888970631006e062818b0092208c40f84671122225c14c82a3052e0c1418887c5003503160c580491046207c404800d02aa)))) (q (q (ReplayFast.packedGroup 6 0x2aec41880aa808b00840c280bb032202dc55f86312e521dcc038810b053e0114004816d009e1232022c0212e520a7c0c280bb03222afc3188a550ee601140c780b5010201e405e4071804202ec0c883630ee626f40498191004202ec1b18185016e26f41218ac1157e18c452a8773018e01c411740c78ee6020403c8cc119521f8c05ec35d029d02de05d836303220084122810502ed02d656082dd0e6a08da049c16d00c9022636b8acc808714bc8a7402b809a07340f090328043002404980210086022405d80b5005606cc16580b7064e5a7c06b40b7816a032c09a95210d3212fc28e40b58a82064a049c19106ba00aa044c021017602240c8833681130084122837d011206441c14089832200841be80bd237d00ae010837d017628441b5819f048a1af4063402583ae077487b40218472080c010802b0ada5a7c1be8025017500ae1be80bb2a4200960c88a4f01110086905802b040603dc527809302b6002408f813d01e2057405a94e7004a00840ab813b2582217a049ca4f04065a4c05d9725023a55746cf8009023e04f40c0801508a602dc516402b8fbe1f943eb89d32d2602ecb92837d02f6513c0ba85a10b46033407b91630a7a07e404980152c4a539c00481ab030200ac0d4845305ae0b6a0bdc0bf023905761be80bb019b064404440bd83de02ea021c84501761fd4974927d2d2606440ae817b017a1af45b78043019a1b220bdc0bb02f607041a9867906c907060bd8c570382264a03ec0490b76270a039c6490109005e1bc821106f2005c44889da802f01cc627800902e64c4400b818080e700241bc83c710f2222c448807d13b601cc09e8caa842321e4b66403b801205ca00bc03b002d082ec03801684131eac23b40db81b6005a0fdc297002d07d6aa3801682af055c00b404f809e005a019c033002d03ce079801680bf017c00b402b8056005a0f6c599002d07ae253801683cf0ddc00b41e38c76005a0dfc67d002d06e670f80168357224c00b41a98f62005a0d0c7b3002d032e0658016831f5f2400b40a98f5602a20c5c7d5002d046e08d8016830f4ca400b4181a632005a0bfc7bb002d05e63da801682e71e6400b416d8ee2005a0b1c76f002d054e3b58016829f1eac2c9413d8afe005a09ac56f002d047e2ba801681e3161400b407b80324c6407840738c4201ec078814f2b6606e40c3807306f24b3c41687f9015501ee03980f12b6601ec0c3407380e60de203dc15508820de42358681023e01ea01dc01906fa49ec32b855500761fd2088c34f2fcd03f619f833d0d8d03d68919169039e41c2078c009002d03aeb45821081cb0d1c13440cd880e07ea065c8430781000e4218002809b077c02640c182a61792054c0390ab902960b181a8813b210c0f6406190c20182037c2490701018e2b882b4809316ec45e401785e2222c0318049002e02a2024c04904e209d445c821f10465e640aa820b08d24c3c126825b0d160b3c0f7840d29dd018e38d82fa80930e2c45c821f0316185c13a812d02aa1104024814f04160e24178927b03d6165c340841480930554220861704ea04b412d868b0092207c00c82f103c60e24263878d07961bcc0f3891f105e2644406404990d24e9c3d3804880a7018c029907f039248a2031d1b920b607848df4053839a41ea006c35b06c2068410c400b88fe12140aa844708a2113c22681ab00fa0274146806f02aa02a4423863b001a09ec13e84c9054a1e7414983690376201c03187ef02fe014c00589b32d460a143b586d902e60cbc05287f30e0a49ec04395db098e20dc1d482531ffa180caf2824080c7211c0aa80a90c7600342bf815502320da40b680a900c615d4116409d908e0554054888b188e09ec31d94c70992382c006816d06d206ec04e811901820c1c00f40c18c921d9c0aa80a90f3a222c41c8681120e0a540b9856d1b150276a63816d054a222c054805313661dac0b981f50ca2494c435875880fb095444582b080df0a0c14694c70561018e115864724a623744aa8528808f209c25e8cbe808b0a7c17140278d7a07dc01383368087010c5a685bd0139010e3a693d306fe14fc03280f0805b14fc0324027969a101c35e8027142202540828181030608bc9e992d70c6616cc09e4027969a009c04a85bd013a04140c0822f25ae00da013d3d3169a101c1ae837f0a7e01940ae4023848603fa001d45f104600a2000c0230002000c01383a70181009e011800100de000c013899f29c60ec4341402780460004037830b0a95008e00093f3004600b402291a1004e47c412381bf22bd00b602291a1054a011401391f10002000c23e848123d6479c07a839f282226fa013c04500460c048f3804509324682011c05b00050006022823500060004185802280233bcc768818f1c810006000813500c6000c01383a7076e26ec01695a9019632fc008825d00f9004600195a900222ab452580cd14d500460218045008e03946818a5d14be1e2c2cb801081cb116c8be8af702f228f2066c179142d032e07280cb04fe000c09a8001004e0e9c01680cd0d06056cb71804a81cb000c09a8001005a56a403ed64700fa03a451495ca819b56a407582ff1452591cae5807d953e02ea016c563004e0444023923900060e9c910847b2421009e00080470ac648e401396b104b1009e02380032b8a) (q (ReplayFast.packedGroup 6 0x6c00688070406015400888150026057c45e808f017623bc00183b5056a01c4160401b8022015400d807900a200b403588bd01fa00fc18480fa805b0154008881500361af4101802d06e20e32016c055002201e40288049005901461a7805101f900b60088055102a006c02c80790d8e004c0c98539005a028c19f407980b2004400d8055102a004c03c8193010a14e44e4408582be17c402492c10dda531c51440798fa2557449985f1147501ae3ec834f117901663f687df01fa015408787d70022006c35e8203102a004c2ce81410052119415a8a9f0686028434a401b84060b0400d805188ca00da00dc0130036028400d80110406069c160805500d604fc391807700a20fc4489805880d7006c2ce80510022006c02a80490406069c160881507e20aac10d805880a3004400980550092064c40a8d9b007f1f64403803b80a2100a00dc2030582015400888150026035c19380c50a3a0dac1b883f10076167400581bb0036023caae403b856a517c01d80de8023080c5288843108e004c01f95210d320044768834301a21c6443b8332807f158c035803f1de501ae42187e50fb6004c4ea82b50bee01ac3af813480d7064c193808480ab004c101808d015e015401b88430012058c03240558326015202ec06f03ed01561938264802710ac28c93d30025014600581ba8027144c3a9884513c6567c16080af102a004c02a85a5014e162c03c805d025e4b0409c805104c60adc1a88803001a085c005823a80bb144c3a989e32b3e0b04057801300aa211440a81090dbe012402e40558276043c02a4013908a205428989e32b3e1cfc3a9874700262a7c1b8862f00d604fc13794b30c720032035c747262200da02ec3430a26278cacf80af0e8e1d4c34a862f00aa4c440f44055827e2e9c05d83b50806002c00d404d8c72201c13b83b1036d00d615280fa805700ac026903b03964432011c22500d5008604981c280170a840058035016e005c1ec8021016a008c02a805d2e4e41d202ec1e1039a416202ac977300a5102011c16f03c2077c81b4021816e002c1ec80170042091402a8b4d00461da202ac0b70042091400583d9002e293cb854021804202dc00583d9002e00d4423805d0406032c19c802312960154b8540cb93fe1af40de824f209501761ae80b70882002c1ec8017006a211c07080cb03ba017405f80d31ae5038605b800b07b2005c42386bd00462aaa065d077205206640d8904b067241ca02ed129212a06640d890f50672449201ac035016e00840058847002e0f6402e898b02c2056c86a912b01c241e40ed80cb243e48740d881ad244a400c3a782d500f60b7a070c1330d7a08fc0708dd8806b02dc010800b108e005c1ec805d131605840ad80352256032c83c86bd1bb20ce4070d5d702aa0382065c1cf03b645c419c921e816b002405a405d816e002c1ec80170042211c8da805d0392071483c912b0d7a09145ca405d816e0084005801707b2032c8da80e3243e008c02e957a8197032c8da40e387b2005c01f91b481971da48b88245031a435202ad38d1bee2852010c07b06d1002e02a80cb2f3200f405b97990016118c065805500420fcc9f1836901ce038c20d812881c75e640058463019600841f993e301c5039e1b9803d01c704dc83f4021af320da402a80cb0016118cbcc80b7108e038c010898b01ce03e422940e7823205c409b90548043211c05b97990016118c065805501c6069c07381370041039e02a9799019600f2071c6bd29c6378c01e8a9e80ab5e6402a8368819b110408682450521015602a898b0156482c32b81612dc603aa02ac0ab0cae02ac004813d019a002c23180cb2f3204dc0558009088202dc02a95d916f2043202ac05501ce051c09081651c0e046a02ac847021a04ac1228de300a9033635680aa80ab01540a140c383e21924323822a817b168ca2a40abaf3200da011c3f3108e1af4011400b81560ba405e82a12b6e101c1a784052f3202dc01b80cb010e0ab432e800b05d204dc1a782ad006e0024061908701b600f2061c087026e0d3c15681ef20ba5c94b71813324162c9483a826121060ee4aee88b71066420470584c7003d02aebcc88470186038405540cbaf32031e01b8009023d030ebcc80c31c060a32061d799108e038205ed79906d1022e0459454816f10b40048032816b05b407940ab90f20db204dc99d067250dc0828807073a32fa049c49b15e5023e4038205117902061f9803280e31af454f4021a0ca063482a400d801a080c010800d00e2023c05d97f3030a06441b1898b02b60204beb8113117502060f280810126077484b81af1f71024e81581af1f2d020683e81dd226101c6173802080a7030c110908d03b64502006c00d0322008405d83630ee6014cb5798550d7a04141bd400d832200843b980bb06c6003471986bd13790036004800c808b026c18494091379003602281910176008405b89fd06c629540068ded137a071c038824306c646947eb80e3046607f457c9197085209ac0408c7907b211a4654408188e211bc174838b064a23e40984071804202ec1b18191001a26f41218774801b011401080bb032202dc1b1985528125c6404d894b001a01c400b83b5030101c6238846f0762082a006c0bb0322252c010809b030a2afc31889fd14aa1dcca9a81a1001a) (ReplayFast.packedGroup 6 0x3c00683d10002080c09386310ba6062c261834106aa054c022804e801f01dc03f8003280a56742c54007800606040c39405104200643f0859f02e6210c37683152c5e0594003959d3061001e006800125660e1431882c70681000e0c081870032208c0b988430fea195cc1f927b297a1fa407880dd0c3a017c23540018006004c000800703a6075c008898b02b6058408e902303320012001c013000e000c0078a71007d003e00080150006006c01c800e8037001c001835d007500560068001000e074c0eb80132e4a002c00a81bb00de016c01680170ba90056006800b037601bc05f9038801f0da40b88118800f004c05f800f000e05541b4400f8002001c00d80230d7a003c0098195169a1892007cfbf03a2404a003c0010036004c003800f0d7a03a40ff823103360012007c0070002004c00281970336003a003c0070009003e00e8367001d001e003801302665b8c000801b002a00740778367015a4a740078229033204743a780252266024400f849501e900963a780ef039e41fc048849520e2007e18182d12e450056003801300020654527800fa05e073c84d4007802604cc00d86bd169a234c11f81f3000b00d41b4400180260014000920b2311000600280130006180c003800101b24a741ae8a2d2316002409e87f50029001e301801f000a004c099800309de13ac273918f23024614a3080f7149e031ca964001804e180c0098005004a000409996e30036000c348802902c220545a681ff005e440c01188af26ca22cc00785d9025a4614513972507be029456e8359100e001c1d2915b22be4b74a8886ea8053009c0098005004a00040018691215600a49b2860f12da231c017815b02ce440c8b888d904f20b4c1ac8a1722d20b348bb402f800a004c09996d503fe45a4074827904da45c48af83df07420e9c0114029800a004c4c5860302ce28b2013c005003605440a590ab102a440a012c031005e42ac1b38fce800301040009054803f000c0aa807b000a4e9c00980b90266006c05f8009220607d40c081730d5611aca2687e1231228b41ba801f22ee177c1958145230a4f4416381ec800b004c0018025000a01ec0d29824800b00940018027000a012401440058012001408f803c807f0d7401f40498d1a083a01fc01301d207fc0b48b4d007e00ec03d955d304900fe001801301d21b2c0ff816900b602e42fc8563007900ee00980e90d9600fc0238056804b004c05f80248053007c4458284804f0024345811f010d0096001835d004a00a400981332dc6000c01380e914e21b2c01d803f0cb203941fd81488077004c07481ff0d9629c402b8101008d009e01280270075011e0308063018500ee1a38807003600ec001403f8a4a5d340b5403b8fea0564292803580f602ea013c11d004a0d1c403801b0026000c3fa815900c2009c0618823024a08240c04025805a00d40dd806f004a413201ac00b001900b6006834f298e004c07480cf012e00ea014c0130266008c46983b90052003419f95dd24b100a6009802311a603a40ff816904460ee45a6815500360d1c5e58cbf008e4afc10694c7061a1f7c1958029022a0b1c03484528053546c12b401b805a3b44014801b108a210c0098003006a28e41b7806103e20d7403940359086211c237800d0fca5b540ff80e9009a392c0ee8e8c805b020c00d4029802600a47b58ed103aa0744734805b1d5100a6009802903b2075c0e98e9d00b63972014c0131d86077c0f08e8d00b6392a00dc8470175004e00180130036009e004813c80370d74528969f108e1e4c0a680ba8027000c1038013058202bc00d800d034e045c03d8027001a002c0dd836b06d1009e00980af058216bc03e401b82be201c04788bd076a23ba009c003002618440144013804e004c40a80290b66002c00d86c70032004c40a800300521af41b487f50b7a12a408c82650c920dba014c2070005009e00182070026205401480bb004e0cac006808d0d7a000c01684710012079a016c07502e6047c0df816d013100a612880028027000c10380130c22000a00dc1bb00b9004e009800d0d7a4f4c01a801b00ca1ce40148403037600240f54029801a00d400d834f174e0fbc0fb8029060203fc037402981da080406a401b811a044420240138006004435680110d7a0dc405d8349100e004c45e8029298e0ed410940138006004435e861d0c3603b41b8801301765bfc13280c90692012c5318a7d06362c5496b836880274f4c31b401186ba000e009805500222054101801b001a201c001802d0e8600fc024819300a2016435e83370656019c3bc89b5139a16844d4829f0139019e29c93be80b3004c0248193005a000c00d800d100e080c02a8011102a0b0402c859d277e1d541538613180202ca02cc00d100e1d0c0838815136a030419582270162019a028c049007e006c00688070022015401687430006080c40a801300a20b040838059174e030415a835f153d01660c9800d100e16749df8755060e0a9c29980b3013e11d2028c0130092064c01f802d0006006c00688070406015400888150d7a2a7c15a86990b3a4efc3aa85f70a8a02cc04b8566809300fc00d800d100e004402a802d0e86000c101881502fa0dc435e82c1020e4cdc1af403f803602ea016c00300aa004440a80132aba272429c81928007))) (q (ReplayFast.packedGroup 4 0x3c0014007806e0d74000800b020a006400d800b002a17a4003401b802a11bc0058001001207ec0b282068017003c005810d0002007c04a801b0002042c00981828017003c00596dd000100760048187006d0056010801d002a02ac1954021803a00dc00e96630005007600e8000803f14c455f401d86ba003c00f846307e6002400a801d00665b7411780cc803b003c00f84632bae005415c83f300125e64527811f010204dc00e401f8012004c97f835d003e5b8c35580f7149e04f494e808a803f1dcc00a811f2dba5b0c0218815000d007603781b4802b002c001800b001f00540004003806e0024001800e80374ed40e681df0111006600994dc802b0614009c0130cae167ca02968b0339004e00980a901b5004e009927b2d860002009c0090026001c1ae86ad00260d74057813d16f2000c00a818906d100560578003108a0d041f98a5508e200540c582d700da026a00ac0af14aa02ec0918bc680270004b3882068023078c005846e801f080c0c28012801b01ec00181850001001e01580208007000c0c081871042006441187d10b3e05cc4218007001e04fc0068635280636a439f810502050036235800d07a20004101863103160d041aa89bd2d5e21cc0dc950e801f001c0c080191046061c2358003280a1f442cf884300fe) (q (ReplayFast.packedGroup 2 0x211c008400b80de004c000800f0006005400583f312ee005c0d140138002080c004811f0971003e00582030006482c004800f02fe211c00081790fd2293c1ae813d01e2004c58b80bd0305003e9058a4f002a00044bb8009003a00341ae813d023e004c25c8001162e014c48d80470a95002e00a96f88007) (ReplayFast.packedGroup 1 0xa0024000800d000d000600180010012003c1f980110066002a008c003001e0054004800d08e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37535 : (runProg 6 (evenMask 217) (s37535,get4 s37535 0) p37535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37535 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2979 121),Z6835,(R u1 Z8 1)⟩,⟨(R (R Z806 u78 78) u79 79),(R (R Z4039 u78 78) u124 124),Z7644,(R (R Z806 u78 78) u79 79)⟩,⟨Z1497,(R Z5187 u124 124),Z1497,Z1497⟩,⟨(R Z2241 u111 111),Z5862,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u68 Z173 68),(R u64 Z3272 64),Z7002,(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),Z4524,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 Z1614 32),Z5402,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u15 Z2414 15),Z6138,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u1 Z398 1),Z3528,Z7184,(R u1 Z398 1)⟩,⟨Z1163,(R Z4763 u78 78),Z1163,Z1163⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5565,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2666,Z6366,Z2666,Z2666⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3749,(R Z7374 u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨Z1336,(R Z4887 u78 78),Z1336,Z1336⟩,⟨(R u104 Z2071 104),(R Z5744 u124 124),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2806,Z6674,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3037 121),Z6879,(R u65 Z28 65)⟩,⟨Z887,Z4186,(R Z7715 u111 111),Z887⟩,⟨(R u32 Z1515 32),(R Z5255 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩⟩,⟨⟨Z228,Z3323,Z7057,Z228⟩,⟨(R u117 Z1058 117),Z4620,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1689 65),Z5427,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2470 64),Z6206,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z466 u42 42),Z3578,Z7233,(R Z466 u42 42)⟩,⟨(R u32 Z1191 32),(R (R Z4796 u78 78) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1919,Z5586,Z1919,Z1919⟩,⟨(R Z2714 u124 124),Z6442,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z663,Z3803,(R Z7420 u111 111),Z663⟩,⟨Z1372,Z5065,Z1372,Z1372⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5800,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2844 117),Z6736,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 (R u117 Z3136 117) 121),Z6913,(R u4 (R u1 Z89 1) 4)⟩,⟨Z924,Z4298,(R Z7830 u111 111),Z924⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨Z2351,(R Z6020 u111 111),Z2351,Z2351⟩⟩,⟨⟨(R u15 Z290 15),Z3380,Z7097,(R u15 Z290 15)⟩,⟨Z1102,Z4672,Z1102,Z1102⟩,⟨(R u106 Z1755 106),Z5490,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2560,Z6258,Z2560,Z2560⟩⟩,⟨⟨(R Z545 u79 79),Z3639,(R Z7287 u111 111),(R Z545 u79 79)⟩,⟨(R u57 Z1239 57),(R Z4842 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z1965 104),(R Z5690 u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2741 117),Z6514,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z709 15),Z3873,Z7451,(R u15 Z709 15)⟩,⟨Z1392,Z5108,Z1392,Z1392⟩,⟨(R u106 Z2177 106),Z5821,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2917 57),Z6764,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3211,Z6941,(R u4 Z156 4)⟩,⟨Z966,Z4394,Z966,Z966⟩,⟨(R u15 Z1573 15),Z5338,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2382,Z6074,Z2382,Z2382⟩⟩,⟨⟨(R u4 Z345 4),Z3458,Z7141,(R u4 Z345 4)⟩,⟨Z1125,(R Z4711 u124 124),Z1125,Z1125⟩,⟨Z1817,Z5528,Z1817,Z1817⟩,⟨Z2613,Z6312,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z583 68),Z3688,Z7332,(R u68 Z583 68)⟩,⟨Z1305,(R Z4868 u78 78),Z1305,Z1305⟩,⟨(R u104 Z2009 104),(R Z5722 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2759 53),Z6562,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z725 15),(R Z3992 u78 78),(R Z7536 u111 111),(R u15 Z725 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5168,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z6791,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2999,Z6843,(R u1 Z12 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4046 u78 78),(R Z7649 u111 111),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1501 32),(R Z5191 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2264 u42 42),(R Z5866 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u1 Z180 1),(R u64 Z3276 64),(R Z7019 u111 111),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R Z4544 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u32 Z1618 32),Z5407,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2418,Z6162,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z422 65),Z3538,Z7191,(R u65 Z422 65)⟩,⟨Z1169,(R Z4767 u78 78),Z1169,Z1169⟩,⟨(R u53 Z1877 53),Z5570,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2670,Z6386,Z2670,Z2670⟩⟩,⟨⟨(R Z650 u78 78),Z3780,(R Z7389 u111 111),(R Z650 u78 78)⟩,⟨Z1340,(R (R Z4891 u78 78) u124 124),Z1340,Z1340⟩,⟨(R u104 Z2077 104),(R Z5750 u124 124),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u53 Z2810 53),(R Z6692 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3041 121),Z6890,(R u65 Z32 65)⟩,⟨Z899,Z4226,(R Z7738 u111 111),Z899⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨Z2319,Z5978,Z2319,Z2319⟩⟩,⟨⟨Z250,Z3339,Z7064,Z250⟩,⟨(R u117 Z1067 117),(R Z4640 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u65 Z1700 65),Z5450,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2495 104),(R Z6224 u111 111),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z487 u78 78),Z3591,Z7244,(R Z487 u78 78)⟩,⟨Z1212,(R Z4806 u78 78),Z1212,Z1212⟩,⟨(R Z1948 u40 40),Z5661,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2718 u124 124),Z6456,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z667,Z3823,Z7430,Z667⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z5806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),Z6743,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3158,Z6920,(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,Z4310,Z938,Z938⟩,⟨(R u32 Z1557 32),Z5312,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2358,Z6038,Z2358,Z2358⟩⟩,⟨⟨Z310,Z3415,Z7114,Z310⟩,⟨Z1108,(R Z4681 u124 124),Z1108,Z1108⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨Z2582,Z6274,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z554 4),Z3645,Z7296,(R u4 Z554 4)⟩,⟨(R u121 Z1268 121),(R (R Z4846 u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1969,(R Z5695 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z6533,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z713 15),Z3878,Z7459,(R u15 Z713 15)⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨(R u106 Z2181 106),(R Z5832 u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2926 57),Z6770,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3258 u111 111) u128 128),Z6960,(R u68 Z161 68)⟩,⟨Z970,Z4418,Z970,Z970⟩,⟨Z1597,Z5369,Z1597,Z1597⟩,⟨(R u106 Z2391 106),(R Z6092 u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u68 Z365 68),Z3467,(R Z7155 u111 111),(R u68 Z365 68)⟩,⟨Z1129,Z4720,Z1129,Z1129⟩,⟨(R u4 Z1828 4),Z5540,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,Z6322,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z590 68),Z3722,(R Z7340 u111 111),(R u68 Z590 68)⟩,⟨Z1317,(R Z4874 u78 78),Z1317,Z1317⟩,⟨Z2022,Z5726,Z2022,Z2022⟩,⟨(R u53 Z2763 53),(R Z6590 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4018 u78 78),Z7580,(R u15 Z730 15)⟩,⟨Z1471,Z5173,Z1471,Z1471⟩,⟨Z2215,Z5849,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z6803 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3003 57),Z6852,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4134,(R Z7670 u111 111),(R u65 Z845 65)⟩,⟨Z1506,(R Z5219 u124 124),Z1506,Z1506⟩,⟨(R u106 Z2269 106),(R Z5870 u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u65 Z207 65),(R u64 (R u32 Z3280 32) 64),Z7037,(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),Z4552,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5411,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2454,Z6182,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z430 65),Z3543,Z7197,(R u65 Z430 65)⟩,⟨Z1177,(R Z4780 u78 78),Z1177,Z1177⟩,⟨(R u117 Z1903 117),Z5577,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,Z6406,Z2677,Z2677⟩⟩,⟨⟨Z655,Z3789,Z7398,Z655⟩,⟨Z1349,(R Z4896 u78 78),Z1349,Z1349⟩,⟨(R u104 Z2081 104),Z5792,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u53 Z2820 53),Z6714,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3070 64),Z6901,(R u4 (R u1 Z37 1) 4)⟩,⟨Z908,Z4248,(R Z7763 u111 111),Z908⟩,⟨Z1535,Z5294,Z1535,Z1535⟩,⟨Z2330,Z5990,Z2330,Z2330⟩⟩,⟨⟨Z264,Z3353,Z7070,Z264⟩,⟨Z1087,Z4649,Z1087,Z1087⟩,⟨Z1724,(R Z5461 u124 124),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6236,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z522,Z3596,Z7253,Z522⟩,⟨Z1224,(R Z4812 u78 78),Z1224,Z1224⟩,⟨(R u104 Z1954 104),Z5678,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2731 53),Z6474,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z671,Z3837,Z7436,Z671⟩,⟨Z1384,Z5087,Z1384,Z1384⟩,⟨(R u106 Z2164 106),Z5812,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2891 104),Z6748,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3183,Z6924,(R u4 Z143 4)⟩,⟨Z943,Z4342,Z943,Z943⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5320,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2368,Z6046,Z2368,Z2368⟩⟩,⟨⟨(R Z329 u79 79),Z3422,Z7119,(R Z329 u79 79)⟩,⟨Z1116,Z4694,Z1116,Z1116⟩,⟨Z1791,(R Z5500 u124 124),Z1791,Z1791⟩,⟨Z2601,(R Z6284 u111 111),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z561 4),Z3672,Z7302,(R u4 Z561 4)⟩,⟨(R u121 Z1276 121),(R Z4851 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1992,Z5703,Z1992,Z1992⟩,⟨(R u117 Z2750 117),Z6549,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z717 15),Z3884,(R Z7483 u111 111),(R u15 Z717 15)⟩,⟨Z1418,Z5137,Z1418,Z1418⟩,⟨(R u106 Z2185 106),(R Z5836 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2930 121),Z6777,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3263 u111 111),(R Z6979 u111 111),(R u68 Z165 68)⟩,⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5387 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u15 Z2405 15),Z6110,(R u15 Z2405 15),(R u15 Z2405 15)⟩⟩,⟨⟨(R u68 Z372 68),Z3495,Z7173,(R u68 Z372 68)⟩,⟨Z1151,(R Z4728 u124 124),Z1151,Z1151⟩,⟨(R u68 Z1848 68),Z5555,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,(R Z6338 u111 111),Z2648,Z2648⟩⟩,⟨⟨(R u15 Z603 15),Z3730,(R Z7350 u111 111),(R u15 Z603 15)⟩,⟨Z1325,(R Z4879 u78 78),Z1325,Z1325⟩,⟨(R u104 Z2060 104),Z5731,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2783 117),Z6610,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4028 u78 78),(R Z7602 u111 111),(R u15 Z762 15)⟩,⟨Z1475,Z5177,Z1475,Z1475⟩,⟨Z2225,(R Z5854 u124 124),Z2225,Z2225⟩,⟨(R u57 Z2947 57),Z6820,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3013 57),(R Z6866 u111 111),(R u65 Z22 65)⟩,⟨Z864,Z4174,Z7688,Z864⟩,⟨(R u32 Z1511 32),(R Z5232 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2275,Z5954,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z214 65),(R u64 (R u32 Z3284 32) 64),Z7049,(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),Z4604,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5415 u124 124),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2461,Z6194,Z2461,Z2461⟩⟩,⟨⟨Z446,Z3570,(R Z7212 u111 111),Z446⟩,⟨Z1182,(R Z4784 u78 78),Z1182,Z1182⟩,⟨(R u117 Z1911 117),Z5582,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2692,Z6418,Z2692,Z2692⟩⟩,⟨⟨Z659,Z3794,Z7407,Z659⟩,⟨Z1366,(R Z4900 u78 78),Z1366,Z1366⟩,⟨(R u57 Z2097 57),Z5796,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2834 117),Z6727,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 (R u53 Z3110 53) 57),Z6907,(R u68 (R u65 Z63 65) 68)⟩,⟨Z915,Z4258,(R Z7779 u111 111),Z915⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5300 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2346,Z6010,Z2346,Z2346⟩⟩,⟨⟨(R Z279 u78 78),Z3372,Z7077,(R Z279 u78 78)⟩,⟨Z1095,(R Z4664 u124 124),Z1095,Z1095⟩,⟨(R Z1738 u42 42),Z5479,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6250,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z540 u79 79),Z3625,Z7263,(R Z540 u79 79)⟩,⟨(R Z1232 u96 96),(R (R Z4823 u78 78) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u104 Z1961 104),(R Z5684 u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2737 117),Z6493,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z676,Z3858,Z7444,Z676⟩,⟨Z1388,Z5100,Z1388,Z1388⟩,⟨(R u106 Z2173 106),Z5816,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2898,Z6754,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3206 u128 128),Z6935,(R u4 Z152 4)⟩,⟨Z954,Z4366,Z954,Z954⟩,⟨Z1568,Z5329,Z1568,Z1568⟩,⟨Z2376,Z6061,Z2376,Z2376⟩⟩,⟨⟨Z334,Z3441,Z7132,Z334⟩,⟨Z1120,Z4706,Z1120,Z1120⟩,⟨Z1813,Z5505,Z1813,Z1813⟩,⟨Z2608,Z6302,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z574 68),Z3682,Z7316,(R u68 Z574 68)⟩,⟨Z1288,(R Z4855 u78 78),Z1288,Z1288⟩,⟨(R Z2002 u40 40),Z5707,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u53 Z2754 53),Z6556,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z721 15),(R Z3982 u78 78),Z7501,(R u15 Z721 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5161,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2189,(R Z5840 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z6784,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u64 (R u32 Z3268 32) 64),(R Z6989 u111 111),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),Z4508,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5397,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u15 Z2410 15),Z6126,(R u15 Z2410 15),(R u15 Z2410 15)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3501,Z7179,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1157,(R Z4754 u78 78),Z1157,Z1157⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5560,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2660,Z6354,Z2660,Z2660⟩⟩,⟨⟨(R u15 Z615 15),Z3737,Z7360,(R u15 Z615 15)⟩,⟨Z1329,(R Z4883 u78 78),Z1329,Z1329⟩,⟨(R u104 Z2066 104),Z5737,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2787 117),Z6634,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4035 u78 78),Z7635,(R u32 Z770 32)⟩,⟨Z1485,Z5182,Z1485,Z1485⟩,⟨(R Z2237 u111 111),Z5858,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2953 57),Z6829,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u106 Z2980 106) 121),(R Z6836 u111 111),(R u1 Z9 1)⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4040 u78 78) u124 124),Z7645,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1498,Z5188,Z1498,Z1498⟩,⟨Z2242,(R Z5863 u124 124),Z2242,Z2242⟩⟩,⟨⟨(R u68 Z174 68),(R u64 (R u32 Z3273 32) 64),Z7004,(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),Z4526,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5403,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2415,Z6142,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z415 65),Z3531,(R Z7185 u111 111),(R u65 Z415 65)⟩,⟨Z1164,(R Z4764 u78 78),Z1164,Z1164⟩,⟨(R u68 Z1864 68),Z5567,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6370,Z2667,Z2667⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3756,Z7379,(R (R Z647 u78 78) u79 79)⟩,⟨Z1337,(R Z4888 u78 78),Z1337,Z1337⟩,⟨(R u104 Z2072 104),(R Z5747 u124 124),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u53 Z2807 53),(R Z6678 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3038 121),Z6884,(R u65 Z29 65)⟩,⟨Z888,Z4198,(R Z7724 u111 111),Z888⟩,⟨(R u32 Z1516 32),(R Z5265 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2299,Z5970,Z2299,Z2299⟩⟩,⟨⟨Z242,Z3325,Z7058,Z242⟩,⟨(R u117 Z1059 117),Z4624,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1692 65),(R Z5428 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z6214,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z469,Z3579,(R Z7235 u111 111),Z469⟩,⟨(R u32 Z1197 32),(R Z4797 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨Z2715,Z6450,Z2715,Z2715⟩⟩,⟨⟨Z664,Z3806,Z7423,Z664⟩,⟨Z1373,Z5066,Z1373,Z1373⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5801,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2845 117),Z6737,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 (R u117 Z3142 117) 121),(R Z6914 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z926,(R Z4302 u124 124),(R Z7843 u111 111),Z926⟩,⟨(R u32 Z1554 32),Z5309,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2352,Z6022,Z2352,Z2352⟩⟩,⟨⟨(R u15 Z295 15),Z3382,Z7107,(R u15 Z295 15)⟩,⟨Z1104,Z4674,Z1104,Z1104⟩,⟨Z1761,(R Z5491 u124 124),Z1761,Z1761⟩,⟨Z2573,Z6260,Z2573,Z2573⟩⟩,⟨⟨Z546,Z3641,(R Z7290 u111 111),Z546⟩,⟨(R u57 Z1242 57),(R Z4843 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z1966 104),Z5691,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2742 117),Z6518,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z710 15),Z3875,Z7454,(R u15 Z710 15)⟩,⟨Z1393,Z5111,Z1393,Z1393⟩,⟨(R u106 Z2178 106),Z5822,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2918 57),Z6767,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u64 Z3221 64),Z6942,(R u4 Z157 4)⟩,⟨Z967,Z4398,Z967,Z967⟩,⟨Z1590,Z5339,Z1590,Z1590⟩,⟨(R u106 Z2385 106),Z6082,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨(R u4 Z346 4),Z3462,(R Z7142 u111 111),(R u4 Z346 4)⟩,⟨Z1126,(R Z4712 u124 124),Z1126,Z1126⟩,⟨Z1818,(R Z5529 u124 124),Z1818,Z1818⟩,⟨Z2623,Z6314,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z586 68),Z3718,Z7333,(R u68 Z586 68)⟩,⟨Z1310,(R Z4869 u78 78),Z1310,Z1310⟩,⟨(R u104 Z2010 104),Z5723,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2760 53),Z6570,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z726 15),(R Z3994 u78 78),(R Z7549 u111 111),(R u15 Z726 15)⟩,⟨Z1447,(R Z5169 u124 124),Z1447,Z1447⟩,⟨Z2210,Z5846,Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6795,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3000 57),Z6844,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4047 u78 78),Z7650,(R u1 Z814 1)⟩,⟨(R u32 Z1502 32),Z5192,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2266 u42 42),(R Z5867 u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩⟩,⟨⟨(R u1 Z186 1),(R u64 (R u32 Z3277 32) 64),(R Z7028 u111 111),(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),Z4546,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5408,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u15 Z2419 15),Z6170,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u65 Z424 65),Z3539,Z7192,(R u65 Z424 65)⟩,⟨Z1172,(R Z4777 u78 78),Z1172,Z1172⟩,⟨(R u53 Z1879 53),Z5571,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2671,(R Z6390 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R Z651 u79 79),Z3784,(R Z7392 u111 111),(R Z651 u79 79)⟩,⟨Z1341,(R Z4893 u78 78),Z1341,Z1341⟩,⟨(R u104 Z2078 104),(R Z5751 u124 124),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2817 53),Z6694,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3050 u124 124),Z6891,(R u65 Z33 65)⟩,⟨Z901,Z4238,Z7749,Z901⟩,⟨Z1520,Z5288,Z1520,Z1520⟩,⟨Z2320,Z5982,Z2320,Z2320⟩⟩,⟨⟨Z251,Z3341,(R Z7065 u111 111),Z251⟩,⟨(R u117 Z1069 117),Z4646,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u65 Z1703 65),(R Z5451 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2498 104),Z6226,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z493,Z3593,(R Z7245 u111 111),Z493⟩,⟨Z1215,(R Z4809 u78 78),Z1215,Z1215⟩,⟨Z1949,Z5673,Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z6458,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z668,Z3829,(R Z7431 u111 111),Z668⟩,⟨Z1377,Z5074,Z1377,Z1377⟩,⟨(R u121 Z2126 121),(R Z5808 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3170 64),Z6921,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z4311,Z940,Z940⟩,⟨(R u32 Z1558 32),Z5316,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2362,Z6040,Z2362,Z2362⟩⟩,⟨⟨Z317,Z3417,(R Z7115 u111 111),Z317⟩,⟨Z1110,(R Z4682 u124 124),Z1110,Z1110⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨Z2598,Z6278,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z555 4),Z3647,Z7297,(R u4 Z555 4)⟩,⟨(R u121 Z1270 121),(R Z4847 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1970,Z5697,Z1970,Z1970⟩,⟨(R u117 Z2747 117),Z6537,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z714 15),Z3879,(R Z7471 u111 111),(R u15 Z714 15)⟩,⟨(R u32 Z1401 32),Z5131,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2182 106),Z5833,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2927 57),Z6774,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3259 u128 128),(R Z6968 u111 111),(R u68 Z162 68)⟩,⟨(R u4 Z973 4),Z4419,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5370 u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2398 u78 78),Z6094,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u68 Z366 68),Z3488,Z7163,(R u68 Z366 68)⟩,⟨Z1135,(R Z4722 u124 124),Z1135,Z1135⟩,⟨(R u4 Z1833 4),Z5551,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,Z6330,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z592 68),Z3724,Z7343,(R u68 Z592 68)⟩,⟨Z1319,(R Z4875 u78 78),Z1319,Z1319⟩,⟨(R Z2029 u111 111),Z5728,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2780 117),(R Z6592 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4022 u78 78),(R Z7585 u111 111),(R u15 Z731 15)⟩,⟨Z1472,Z5174,Z1472,Z1472⟩,⟨Z2219,(R Z5850 u124 124),Z2219,Z2219⟩,⟨(R u121 Z2943 121),Z6808,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3010 57),(R Z6853 u111 111),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4162,(R Z7682 u111 111),(R u65 Z849 65)⟩,⟨Z1508,Z5220,Z1508,Z1508⟩,⟨(R u106 Z2270 106),Z5871,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3281 64),Z7038,(R u65 Z208 65)⟩,⟨Z1018,Z4592,Z1018,Z1018⟩,⟨(R u32 Z1623 32),(R Z5412 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2455,Z6186,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z431 65),Z3547,Z7198,(R u65 Z431 65)⟩,⟨Z1178,(R (R Z4781 u78 78) u124 124),Z1178,Z1178⟩,⟨(R u117 Z1905 117),(R Z5578 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2689,Z6409,Z2689,Z2689⟩⟩,⟨⟨Z656,Z3791,Z7399,Z656⟩,⟨Z1358,(R Z4897 u78 78),Z1358,Z1358⟩,⟨(R u104 Z2082 104),(R Z5793 u124 124),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u53 Z2821 53),Z6715,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3071 64),Z6902,(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,Z4250,Z7764,Z911⟩,⟨Z1544,(R Z5295 u124 124),Z1544,Z1544⟩,⟨(R Z2342 u111 111),Z5994,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3355,Z7071,(R Z275 u78 78)⟩,⟨Z1088,Z4651,Z1088,Z1088⟩,⟨(R Z1734 u42 42),Z5462,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z523,Z3613,(R Z7254 u111 111),Z523⟩,⟨(R Z1229 u96 96),(R Z4817 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1955,Z5680,Z1955,Z1955⟩,⟨(R u53 Z2732 53),Z6478,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z672,Z3840,Z7440,Z672⟩,⟨Z1385,Z5095,Z1385,Z1385⟩,⟨(R u106 Z2166 106),Z5813,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2892,Z6749,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3203,Z6928,(R u4 Z144 4)⟩,⟨Z948,Z4346,Z948,Z948⟩,⟨Z1564,(R Z5324 u124 124),Z1564,Z1564⟩,⟨(R Z2370 u42 42),Z6050,(R Z2370 u42 42),(R Z2370 u42 42)⟩⟩,⟨⟨Z330,Z3424,Z7124,Z330⟩,⟨Z1117,(R Z4697 u124 124),Z1117,Z1117⟩,⟨Z1796,Z5501,Z1796,Z1796⟩,⟨Z2602,Z6286,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z563 4),Z3674,Z7303,(R u4 Z563 4)⟩,⟨(R u121 Z1277 121),(R Z4852 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1995,Z5704,Z1995,Z1995⟩,⟨(R u117 Z2751 117),Z6550,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z718 15),Z3885,Z7484,(R u15 Z718 15)⟩,⟨Z1422,Z5141,Z1422,Z1422⟩,⟨(R u106 Z2186 106),Z5837,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2931 121),Z6781,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 Z3265 64),Z6982,(R u68 Z166 68)⟩,⟨(R u4 Z982 4),(R Z4502 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5388,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2406,Z6114,Z2406,Z2406⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3496,Z7176,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1153,Z4730,Z1153,Z1153⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5556 u124 124),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2649,(R Z6340 u111 111),Z2649,Z2649⟩⟩,⟨⟨Z607,Z3732,Z7357,Z607⟩,⟨Z1326,(R (R Z4880 u78 78) u124 124),Z1326,Z1326⟩,⟨(R u104 Z2061 104),Z5734,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2784 117),Z6614,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4031 u78 78),(R Z7615 u111 111),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1476,Z5179,Z1476,Z1476⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z6825,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z3014 57),Z6874,(R u65 Z24 65)⟩,⟨Z879,(R Z4178 u124 124),Z7690,Z879⟩,⟨(R u32 Z1512 32),Z5233,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u106 Z2279 106),Z5958,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R u65 Z218 65),Z3317,(R Z7050 u111 111),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),(R Z4612 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u32 Z1627 32),(R Z5416 u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u64 Z2464 64),Z6198,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z461,Z3574,(R Z7224 u111 111),Z461⟩,⟨(R u32 Z1184 32),(R Z4785 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u117 Z1913 117),Z5583,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2693,Z6422,Z2693,Z2693⟩⟩,⟨⟨Z660,Z3799,Z7411,Z660⟩,⟨Z1367,(R (R Z4901 u78 78) u124 124),Z1367,Z1367⟩,⟨(R u57 Z2100 57),Z5797,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2835 117),(R Z6728 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z3116 53) 57),Z6908,(R u68 (R u65 Z64 65) 68)⟩,⟨Z916,Z4282,(R Z7788 u111 111),Z916⟩,⟨(R (R Z1550 u78 78) u96 96),Z5302,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2347 u111 111),Z6014,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3373,Z7078,(R Z280 u78 78)⟩,⟨Z1097,Z4666,Z1097,Z1097⟩,⟨(R u106 Z1743 106),Z5484,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6253,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z541 u79 79),Z3632,(R Z7269 u111 111),(R Z541 u79 79)⟩,⟨(R Z1233 u96 96),(R Z4824 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u104 Z1962 104),Z5685,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2738 117),Z6494,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z706 15),Z3861,Z7448,(R u15 Z706 15)⟩,⟨Z1389,Z5101,Z1389,Z1389⟩,⟨(R u106 Z2174 106),Z5817,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2901 104),Z6755,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3207 u128 128),Z6936,(R u4 Z153 4)⟩,⟨Z958,Z4374,Z958,Z958⟩,⟨(R u15 Z1569 15),Z5331,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2377,Z6066,Z2377,Z2377⟩⟩,⟨⟨(R u4 Z335 4),Z3451,Z7133,(R u4 Z335 4)⟩,⟨Z1122,Z4708,Z1122,Z1122⟩,⟨Z1814,(R Z5506 u124 124),Z1814,Z1814⟩,⟨Z2609,Z6306,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z577 68),Z3683,(R Z7317 u111 111),(R u68 Z577 68)⟩,⟨Z1299,(R (R Z4856 u78 78) u124 124),Z1299,Z1299⟩,⟨Z2003,Z5717,Z2003,Z2003⟩,⟨(R u53 Z2756 53),(R Z6557 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z722 15),(R Z3984 u78 78),Z7502,(R u15 Z722 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5162 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2194,Z5842,Z2194,Z2194⟩,⟨(R u121 Z2935 121),Z6788,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u64 Z3269 64),Z6992,(R u68 Z170 68)⟩,⟨(R u4 Z989 4),Z4510,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 Z1611 32),Z5398,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2411 15),Z6129,(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨Z387,Z3505,Z7180,Z387⟩,⟨Z1158,(R Z4756 u78 78),Z1158,Z1158⟩,⟨(R u68 Z1859 68),Z5562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6358,Z2661,Z2661⟩⟩,⟨⟨Z624,Z3738,Z7366,Z624⟩,⟨Z1331,(R Z4884 u78 78),Z1331,Z1331⟩,⟨(R u104 Z2067 104),Z5738,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2788 117),Z6638,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4036 u78 78),(R Z7640 u111 111),(R u32 Z772 32)⟩,⟨Z1487,Z5183,Z1487,Z1487⟩,⟨(R Z2238 u111 111),Z5859,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2955 57),Z6830,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2981 121),Z6837,(R u1 Z10 1)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4043 u78 78),Z7647,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1499,Z5189,Z1499,Z1499⟩,⟨Z2248,Z5864,Z2248,Z2248⟩⟩,⟨⟨Z175,(R u64 (R u32 Z3274 32) 64),Z7005,Z175⟩,⟨(R u68 Z1006 68),Z4538,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5404,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u15 Z2416 15),Z6150,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u65 Z418 65),Z3533,Z7186,(R u65 Z418 65)⟩,⟨Z1165,(R (R Z4765 u78 78) u124 124),Z1165,Z1165⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨Z2668,Z6374,Z2668,Z2668⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3763,(R Z7380 u111 111),(R (R Z648 u78 78) u79 79)⟩,⟨Z1338,(R Z4889 u78 78),Z1338,Z1338⟩,⟨(R u104 Z2073 104),Z5748,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u53 Z2808 53),Z6682,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3039 121),Z6885,(R u65 Z30 65)⟩,⟨Z890,Z4206,(R Z7727 u111 111),Z890⟩,⟨Z1517,Z5266,Z1517,Z1517⟩,⟨Z2316,Z5972,Z2316,Z2316⟩⟩,⟨⟨Z248,Z3331,Z7059,Z248⟩,⟨(R u117 Z1064 117),Z4636,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u65 Z1694 65),Z5429,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2491 104),Z6218,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u106 Z476 106),Z3586,Z7238,(R u106 Z476 106)⟩,⟨Z1205,(R Z4798 u78 78),Z1205,Z1205⟩,⟨Z1942,Z5659,Z1942,Z1942⟩,⟨(R Z2716 u124 124),Z6453,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z665,Z3808,Z7424,Z665⟩,⟨Z1374,(R Z5070 u124 124),Z1374,Z1374⟩,⟨(R u121 Z2121 121),(R Z5804 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2846 117),Z6738,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 (R u117 Z3148 117) 121),Z6915,(R u4 (R u1 Z91 1) 4)⟩,⟨Z930,(R Z4304 u124 124),(R Z7846 u111 111),Z930⟩,⟨(R u32 Z1555 32),(R Z5310 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2356,Z6030,Z2356,Z2356⟩⟩,⟨⟨(R u15 Z301 15),Z3412,Z7108,(R u15 Z301 15)⟩,⟨Z1105,Z4676,Z1105,Z1105⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2576,Z6262,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z548 4),Z3642,Z7294,(R u4 Z548 4)⟩,⟨(R u57 Z1248 57),(R Z4844 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1967,Z5692,Z1967,Z1967⟩,⟨(R u117 Z2743 117),(R Z6522 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z711 15),Z3876,Z7457,(R u15 Z711 15)⟩,⟨Z1394,(R Z5112 u124 124),Z1394,Z1394⟩,⟨(R u106 Z2179 106),Z5824,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2921 57),Z6768,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3237,(R Z6943 u111 111),(R u4 Z158 4)⟩,⟨Z968,(R Z4410 u124 124),Z968,Z968⟩,⟨Z1592,Z5356,Z1592,Z1592⟩,⟨(R u106 Z2386 106),Z6086,(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨(R u4 Z351 4),Z3463,Z7148,(R u4 Z351 4)⟩,⟨Z1127,Z4714,Z1127,Z1127⟩,⟨(R u4 Z1822 4),Z5538,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6316,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z587 68),Z3719,Z7334,(R u68 Z587 68)⟩,⟨Z1311,(R Z4872 u78 78),Z1311,Z1311⟩,⟨(R u104 Z2013 104),Z5724,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2761 53),Z6582,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z728 15),(R Z3996 u78 78),Z7568,(R u15 Z728 15)⟩,⟨Z1469,Z5171,Z1469,Z1469⟩,⟨Z2212,(R Z5847 u124 124),Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z6796,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3001 57),(R Z6845 u111 111),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4048 u78 78),Z7656,(R u65 Z840 65)⟩,⟨(R u32 Z1503 32),(R Z5205 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2267,Z5868,Z2267,Z2267⟩⟩,⟨⟨(R u65 Z202 65),(R u64 Z3278 64),(R Z7031 u111 111),(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),Z4548,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u32 Z1620 32),(R Z5409 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u15 Z2420 15),Z6172,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u65 Z427 65),Z3540,Z7193,(R u65 Z427 65)⟩,⟨Z1174,(R Z4778 u78 78),Z1174,Z1174⟩,⟨(R u53 Z1885 53),(R Z5574 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2674,Z6394,Z2674,Z2674⟩⟩,⟨⟨Z653,Z3786,Z7393,Z653⟩,⟨Z1346,(R Z4894 u78 78),Z1346,Z1346⟩,⟨(R u104 Z2079 104),Z5752,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u53 Z2818 53),(R Z6702 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3065 64),Z6897,(R u65 Z34 65)⟩,⟨Z903,(R Z4242 u124 124),(R Z7751 u111 111),Z903⟩,⟨Z1531,(R Z5289 u124 124),Z1531,Z1531⟩,⟨Z2321,Z5986,Z2321,Z2321⟩⟩,⟨⟨Z253,Z3351,Z7066,Z253⟩,⟨Z1076,Z4647,Z1076,Z1076⟩,⟨Z1706,Z5453,Z1706,Z1706⟩,⟨(R (R Z2503 u111 111) u128 128),Z6233,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z3594,Z7250,(R u15 Z512 15)⟩,⟨Z1218,(R (R Z4810 u78 78) u124 124),Z1218,Z1218⟩,⟨(R u104 Z1951 104),Z5676,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2725 53),Z6462,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z669,Z3830,Z7434,Z669⟩,⟨Z1379,(R Z5085 u124 124),Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2877 64),(R Z6745 u111 111),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3171 64),Z6922,(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,Z4314,Z941,Z941⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5318,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2363,Z6042,Z2363,Z2363⟩⟩,⟨⟨Z323,Z3418,Z7116,Z323⟩,⟨Z1113,Z4686,Z1113,Z1113⟩,⟨Z1789,Z5498,Z1789,Z1789⟩,⟨Z2599,Z6280,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z557 4),Z3649,Z7298,(R u4 Z557 4)⟩,⟨(R u121 Z1271 121),(R Z4848 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨(R u117 Z2748 117),Z6538,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z715 15),Z3881,Z7479,(R u15 Z715 15)⟩,⟨(R u32 Z1406 32),Z5134,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u106 Z2183 106),Z5834,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2928 57),Z6775,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3260 u111 111) u128 128),Z6972,(R u68 Z163 68)⟩,⟨(R u4 Z976 4),Z4492,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1601 u96 96),Z5371,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2402,Z6102,Z2402,Z2402⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3489,(R Z7167 u111 111),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1146,(R Z4724 u124 124),Z1146,Z1146⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z6334,Z2646,Z2646⟩⟩,⟨⟨Z599,Z3726,Z7344,Z599⟩,⟨Z1320,(R Z4876 u78 78),Z1320,Z1320⟩,⟨(R u104 Z2058 104),(R Z5729 u124 124),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2781 117),Z6594,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z758,(R Z4026 u78 78),Z7586,Z758⟩,⟨Z1473,(R Z5175 u124 124),Z1473,Z1473⟩,⟨Z2223,(R Z5851 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z6818,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3011 57),Z6859,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4166,Z7683,(R u65 Z851 65)⟩,⟨Z1509,Z5221,Z1509,Z1509⟩,⟨(R u106 Z2272 106),(R Z5872 u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u65 Z212 65),(R u64 (R u32 Z3282 32) 64),Z7042,(R u65 Z212 65)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5413,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2457 64),Z6190,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z436,Z3566,(R Z7199 u111 111),Z436⟩,⟨Z1179,(R Z4782 u78 78),Z1179,Z1179⟩,⟨(R u117 Z1907 117),Z5579,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2690,Z6410,Z2690,Z2690⟩⟩,⟨⟨Z657,Z3792,Z7400,Z657⟩,⟨Z1363,(R (R Z4898 u78 78) u124 124),Z1363,Z1363⟩,⟨Z2083,Z5794,Z2083,Z2083⟩,⟨(R u53 Z2822 53),Z6716,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3072,Z6905,(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,Z4252,(R Z7766 u111 111),Z913⟩,⟨(R (R Z1547 u78 78) u96 96),Z5296,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2344 u111 111),Z5998,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3357,Z7072,(R Z276 u78 78)⟩,⟨Z1090,Z4654,Z1090,Z1090⟩,⟨Z1735,Z5477,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6242,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z529,Z3614,Z7261,Z529⟩,⟨(R Z1230 u96 96),(R Z4819 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1957,Z5681,Z1957,Z1957⟩,⟨(R u53 Z2735 53),(R Z6482 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z673,Z3841,(R Z7441 u111 111),Z673⟩,⟨Z1386,Z5098,Z1386,Z1386⟩,⟨(R u106 Z2169 106),(R Z5814 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 Z2895 104),Z6752,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3204,(R Z6929 u111 111),(R u4 Z145 4)⟩,⟨Z950,(R Z4358 u124 124),Z950,Z950⟩,⟨(R u15 Z1565 15),Z5325,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2374 u42 42),Z6054,(R Z2374 u42 42),(R Z2374 u42 42)⟩⟩,⟨⟨(R Z332 u79 79),Z3427,(R Z7125 u111 111),(R Z332 u79 79)⟩,⟨Z1118,(R Z4698 u124 124),Z1118,Z1118⟩,⟨Z1802,(R Z5503 u124 124),Z1802,Z1802⟩,⟨Z2605,Z6294,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z564 4),Z3675,(R Z7304 u111 111),(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),(R Z4853 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1998 u40 40),(R Z5705 u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2752 117),Z6553,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z719 15),Z3886,(R Z7486 u111 111),(R u15 Z719 15)⟩,⟨Z1423,(R Z5145 u124 124),Z1423,Z1423⟩,⟨(R u106 Z2187 106),Z5838,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2932 121),Z6782,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u64 Z3266 64),Z6983,(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R Z4504 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1605 u79 79),Z5393,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2407,Z6118,Z2407,Z2407⟩⟩,⟨⟨(R u68 Z377 68),Z3498,Z7177,(R u68 Z377 68)⟩,⟨Z1154,Z4732,Z1154,Z1154⟩,⟨(R u68 Z1853 68),Z5557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6342,Z2658,Z2658⟩⟩,⟨⟨Z608,Z3733,Z7358,Z608⟩,⟨Z1327,(R Z4881 u78 78),Z1327,Z1327⟩,⟨(R u104 Z2064 104),(R Z5735 u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2785 117),(R Z6618 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4032 u78 78),Z7633,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1479,(R Z5180 u124 124),Z1479,Z1479⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨(R u57 Z2950 57),(R Z6826 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3015 57),Z6876,(R u65 Z25 65)⟩,⟨Z882,Z4182,(R Z7694 u111 111),Z882⟩,⟨(R u32 Z1513 32),Z5234,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2281 106),Z5962,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3319,Z7053,(R u65 Z219 65)⟩,⟨(R u117 Z1053 117),Z4616,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),Z6200,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z462 u42 42),Z3575,Z7228,(R Z462 u42 42)⟩,⟨Z1186,(R Z4792 u78 78),Z1186,Z1186⟩,⟨(R u117 Z1914 117),(R Z5584 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,Z6430,Z2699,Z2699⟩⟩,⟨⟨Z661,Z3800,Z7413,Z661⟩,⟨Z1368,(R (R Z4902 u78 78) u124 124),Z1368,Z1368⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5798,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2836 117),Z6732,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u53 Z3122 53) 57),Z6909,(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z4283,(R Z7791 u111 111),Z917⟩,⟨(R Z1551 u78 78),Z5305,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2348,Z6016,Z2348,Z2348⟩⟩,⟨⟨Z281,Z3375,(R Z7079 u111 111),Z281⟩,⟨Z1098,Z4668,Z1098,Z1098⟩,⟨(R u106 Z1746 106),(R Z5485 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6254,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z543,Z3633,(R Z7275 u111 111),Z543⟩,⟨(R Z1234 u96 96),(R Z4825 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u104 Z1963 104),Z5687,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2739 117),Z6498,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z707 15),Z3866,Z7449,(R u15 Z707 15)⟩,⟨Z1390,Z5106,Z1390,Z1390⟩,⟨(R u106 Z2175 106),Z5819,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2904 104),Z6760,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3208 u128 128),Z6937,(R u4 Z154 4)⟩,⟨Z961,Z4387,Z961,Z961⟩,⟨(R u15 Z1570 15),Z5333,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u106 Z2379 106),Z6068,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u4 Z339 4),Z3455,(R Z7134 u111 111),(R u4 Z339 4)⟩,⟨Z1123,(R Z4709 u124 124),Z1123,Z1123⟩,⟨Z1815,(R Z5507 u124 124),Z1815,Z1815⟩,⟨Z2610,Z6309,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z580 68),Z3684,Z7328,(R u68 Z580 68)⟩,⟨Z1300,(R Z4857 u78 78),Z1300,Z1300⟩,⟨(R u104 Z2004 104),Z5718,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2757 53),(R Z6558 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z723 15),(R Z3986 u78 78),(R Z7509 u111 111),(R u15 Z723 15)⟩,⟨(R Z1444 u124 124),Z5163,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2196,Z5843,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6789,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u64 Z3270 64),Z6997,(R u68 Z171 68)⟩,⟨(R u4 Z990 4),Z4518,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1612 32),(R Z5400 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2412,Z6130,Z2412,Z2412⟩⟩,⟨⟨(R u1 Z389 1),Z3506,Z7181,(R u1 Z389 1)⟩,⟨Z1160,(R Z4760 u78 78),Z1160,Z1160⟩,⟨(R u68 Z1860 68),(R Z5563 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6361,Z2662,Z2662⟩⟩,⟨⟨Z644,Z3739,(R Z7367 u111 111),Z644⟩,⟨Z1334,(R Z4885 u78 78),Z1334,Z1334⟩,⟨(R u104 Z2068 104),(R Z5740 u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2789 117),(R Z6642 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4037 u78 78) u124 124),Z7641,(R u32 Z774 32)⟩,⟨Z1495,(R Z5184 u124 124),Z1495,Z1495⟩,⟨Z2239,(R Z5860 u124 124),Z2239,Z2239⟩,⟨(R u121 Z2977 121),Z6832,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u106 Z2982 106) 121),Z6839,(R u1 Z11 1)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z4044 u78 78),Z7648,(R (R Z809 u79 79) u96 96)⟩,⟨Z1500,(R Z5190 u124 124),Z1500,Z1500⟩,⟨Z2259,Z5865,Z2259,Z2259⟩⟩,⟨⟨(R u1 Z176 1),(R u64 Z3275 64),(R Z7006 u111 111),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),Z4540,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1617 32),(R Z5405 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u15 Z2417 15),Z6154,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u65 Z421 65),Z3536,Z7190,(R u65 Z421 65)⟩,⟨Z1167,(R Z4766 u78 78),Z1167,Z1167⟩,⟨(R u53 Z1874 53),(R Z5569 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2669,Z6382,Z2669,Z2669⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3775,Z7388,(R (R Z649 u78 78) u79 79)⟩,⟨Z1339,(R Z4890 u78 78),Z1339,Z1339⟩,⟨(R u104 Z2076 104),Z5749,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u53 Z2809 53),(R Z6690 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3040 121),Z6886,(R u65 Z31 65)⟩,⟨Z895,Z4222,(R Z7730 u111 111),Z895⟩,⟨Z1518,(R Z5282 u124 124),Z1518,Z1518⟩,⟨Z2318,Z5974,Z2318,Z2318⟩⟩,⟨⟨Z249,Z3337,Z7063,Z249⟩,⟨(R u117 Z1065 117),(R Z4638 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u65 Z1698 65),Z5430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z6222 u111 111),Z2493,Z2493⟩⟩,⟨⟨(R u106 Z482 106),Z3589,Z7239,(R u106 Z482 106)⟩,⟨Z1211,(R Z4799 u78 78),Z1211,Z1211⟩,⟨(R Z1945 u40 40),(R Z5660 u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2717 u124 124),Z6454,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z666,Z3809,Z7425,Z666⟩,⟨Z1375,Z5071,Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z5805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),Z6739,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 (R u117 Z3149 117) 121),Z6917,(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,Z4306,(R Z7849 u111 111),Z935⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5311 u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2357,Z6034,Z2357,Z2357⟩⟩,⟨⟨Z304,Z3413,Z7109,Z304⟩,⟨Z1107,Z4678,Z1107,Z1107⟩,⟨Z1782,Z5493,Z1782,Z1782⟩,⟨Z2581,Z6266,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z551 4),Z3644,Z7295,(R u4 Z551 4)⟩,⟨(R u121 Z1265 121),(R Z4845 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1968,Z5694,Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z6526,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z712 15),Z3877,(R Z7458 u111 111),(R u15 Z712 15)⟩,⟨(R u32 Z1395 32),Z5113,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2180 106),(R Z5829 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2922 57),Z6769,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3255,Z6944,(R u68 Z160 68)⟩,⟨Z969,Z4414,Z969,Z969⟩,⟨Z1594,(R Z5360 u124 124),Z1594,Z1594⟩,⟨Z2388,(R Z6090 u111 111),Z2388,Z2388⟩⟩,⟨⟨(R u68 Z361 68),Z3465,Z7154,(R u68 Z361 68)⟩,⟨Z1128,Z4718,Z1128,Z1128⟩,⟨(R u4 Z1827 4),(R Z5539 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6318,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z589 68),Z3721,Z7339,(R u68 Z589 68)⟩,⟨Z1316,(R (R Z4873 u78 78) u124 124),Z1316,Z1316⟩,⟨Z2016,Z5725,Z2016,Z2016⟩,⟨(R u53 Z2762 53),Z6586,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4016 u78 78),(R Z7575 u111 111),(R u15 Z729 15)⟩,⟨Z1470,Z5172,Z1470,Z1470⟩,⟨Z2214,Z5848,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z6802,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3002 57),Z6846,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4122,(R Z7657 u111 111),(R u65 Z843 65)⟩,⟨(R u32 Z1504 32),Z5218,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2268 u42 42),(R Z5869 u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩⟩,⟨⟨(R u65 Z206 65),(R u64 (R u32 Z3279 32) 64),(R Z7034 u111 111),(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),Z4550,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5410,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u15 Z2421 15),Z6174,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u65 Z428 65),Z3542,Z7194,(R u65 Z428 65)⟩,⟨Z1175,(R Z4779 u78 78),Z1175,Z1175⟩,⟨(R u117 Z1900 117),Z5576,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩⟩,⟨⟨Z654,Z3787,(R Z7395 u111 111),Z654⟩,⟨Z1347,(R (R Z4895 u78 78) u124 124),Z1347,Z1347⟩,⟨(R u104 Z2080 104),Z5789,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u53 Z2819 53),Z6713,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3069 64),(R Z6898 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z905,Z4246,(R Z7760 u111 111),Z905⟩,⟨Z1533,Z5292,Z1533,Z1533⟩,⟨Z2326,Z5989,Z2326,Z2326⟩⟩,⟨⟨Z254,Z3352,Z7068,Z254⟩,⟨Z1082,Z4648,Z1082,Z1082⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨Z2507,Z6234,Z2507,Z2507⟩⟩,⟨⟨Z517,Z3595,Z7252,Z517⟩,⟨Z1221,(R Z4811 u78 78),Z1221,Z1221⟩,⟨(R u104 Z1952 104),(R Z5677 u124 124),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2729 53),Z6466,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z670,Z3835,Z7435,Z670⟩,⟨Z1381,Z5086,Z1381,Z1381⟩,⟨(R u106 Z2163 106),(R Z5811 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2882 u40 40),Z6746,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3174 64),Z6923,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,Z4336,Z942,Z942⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5319,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2364,Z6044,Z2364,Z2364⟩⟩,⟨⟨(R Z328 u79 79),Z3420,Z7118,(R Z328 u79 79)⟩,⟨Z1114,Z4690,Z1114,Z1114⟩,⟨Z1790,Z5499,Z1790,Z1790⟩,⟨Z2600,(R Z6282 u111 111),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z560 4),Z3651,Z7299,(R u4 Z560 4)⟩,⟨(R u121 Z1274 121),(R Z4850 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1977,(R Z5702 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6541,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z716 15),Z3882,(R Z7480 u111 111),(R u15 Z716 15)⟩,⟨(R u32 Z1407 32),(R Z5135 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2184 106),(R Z5835 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2929 57),(R Z6776 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3261 u111 111) u128 128),Z6973,(R u68 Z164 68)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5382,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2403,Z6106,Z2403,Z2403⟩⟩,⟨⟨(R u68 Z371 68),Z3493,Z7168,(R u68 Z371 68)⟩,⟨Z1150,(R Z4726 u124 124),Z1150,Z1150⟩,⟨(R u4 Z1838 4),Z5553,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,Z6336,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z602 15),Z3729,Z7349,(R u15 Z602 15)⟩,⟨Z1322,(R Z4877 u78 78),Z1322,Z1322⟩,⟨(R u104 Z2059 104),Z5730,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2782 117),Z6602,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4027 u78 78),(R Z7594 u111 111),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1474,Z5176,Z1474,Z1474⟩,⟨Z2224,Z5852,Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z6819,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3012 57),Z6865,(R u65 Z21 65)⟩,⟨Z859,Z4167,(R Z7685 u111 111),Z859⟩,⟨Z1510,Z5231,Z1510,Z1510⟩,⟨Z2273,Z5914,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z213 65),(R u64 (R u32 Z3283 32) 64),Z7043,(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),Z4600,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5414,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2460 64),Z6193,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z440,Z3568,Z7200,Z440⟩,⟨Z1181,(R Z4783 u78 78),Z1181,Z1181⟩,⟨(R u117 Z1909 117),(R Z5581 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2691,Z6414,Z2691,Z2691⟩⟩,⟨⟨Z658,Z3793,Z7401,Z658⟩,⟨Z1364,(R Z4899 u78 78),Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z5795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),Z6721,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3076,Z6906,(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,Z4254,(R Z7773 u111 111),Z914⟩,⟨(R Z1548 u96 96),Z5297,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2345 u111 111),Z6002,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨Z277,Z3359,Z7073,Z277⟩,⟨Z1093,(R Z4662 u124 124),Z1093,Z1093⟩,⟨(R Z1736 u42 42),(R Z5478 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6246,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z535,Z3620,(R Z7262 u111 111),Z535⟩,⟨Z1231,(R Z4822 u78 78),Z1231,Z1231⟩,⟨Z1959,Z5683,Z1959,Z1959⟩,⟨(R u53 Z2736 53),Z6486,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z675,Z3854,Z7442,Z675⟩,⟨Z1387,(R Z5099 u124 124),Z1387,Z1387⟩,⟨(R u106 Z2171 106),(R Z5815 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u104 Z2897 104),Z6753,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3205 u128 128),Z6934,(R u4 Z149 4)⟩,⟨Z952,Z4362,Z952,Z952⟩,⟨(R u15 Z1567 15),Z5326,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u106 Z2375 106),Z6058,(R u106 Z2375 106),(R u106 Z2375 106)⟩⟩,⟨⟨(R Z333 u79 79),Z3430,Z7128,(R Z333 u79 79)⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨Z1808,Z5504,Z1808,Z1808⟩,⟨Z2607,Z6298,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z566 4),Z3677,Z7305,(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),(R Z4854 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2001 u40 40),(R Z5706 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2753,Z6554,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z720 15),(R Z3980 u78 78),Z7490,(R u15 Z720 15)⟩,⟨(R Z1441 u96 96),Z5158,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u106 Z2188 106),Z5839,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2933 121),Z6783,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u64 Z3267 64),Z6988,(R u68 Z168 68)⟩,⟨(R u4 Z986 4),Z4506,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1609 32),(R Z5394 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u15 Z2408 15),Z6122,(R u15 Z2408 15),(R u15 Z2408 15)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3500,Z7178,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1155,(R Z4752 u78 78),Z1155,Z1155⟩,⟨(R u68 Z1854 68),Z5559,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z6350,Z2659,Z2659⟩⟩,⟨⟨Z609,Z3735,(R Z7359 u111 111),Z609⟩,⟨Z1328,(R Z4882 u78 78),Z1328,Z1328⟩,⟨(R u104 Z2065 104),Z5736,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2786 117),Z6622,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4034 u78 78),Z7634,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1481,Z5181,Z1481,Z1481⟩,⟨(R Z2236 u111 111),(R Z5857 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2951 57),Z6827,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3036 121),(R Z6878 u111 111),(R u65 Z26 65)⟩,⟨Z885,Z4184,(R Z7702 u111 111),Z885⟩,⟨(R u32 Z1514 32),Z5254,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2293 u124 124),Z5966,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z225,Z3321,Z7056,Z225⟩,⟨(R u117 Z1056 117),Z4618,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1680,Z5423,Z1680,Z1680⟩,⟨Z2467,Z6202,Z2467,Z2467⟩⟩,⟨⟨(R Z464 u42 42),Z3577,Z7229,(R Z464 u42 42)⟩,⟨(R u32 Z1187 32),(R Z4795 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u117 Z1917 117),(R Z5585 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2713 u124 124),Z6434,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z662,Z3801,Z7414,Z662⟩,⟨Z1370,(R Z4903 u78 78),Z1370,Z1370⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5799 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2843 117),Z6733,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨Z88,(R u57 (R u53 Z3123 53) 57),Z6912,Z88⟩,⟨Z922,Z4286,(R Z7794 u111 111),Z922⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5307 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2350,(R Z6018 u111 111),Z2350,Z2350⟩⟩,⟨⟨(R u15 Z289 15),Z3376,Z7080,(R u15 Z289 15)⟩,⟨Z1100,Z4670,Z1100,Z1100⟩,⟨(R u106 Z1749 106),Z5487,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6256,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),Z3637,(R Z7284 u111 111),(R Z544 u79 79)⟩,⟨Z1235,(R Z4841 u78 78),Z1235,Z1235⟩,⟨(R u104 Z1964 104),Z5688,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2740 117),Z6502,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z708 15),Z3868,(R Z7450 u111 111),(R u15 Z708 15)⟩,⟨Z1391,Z5107,Z1391,Z1391⟩,⟨(R u106 Z2176 106),(R Z5820 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2907 u128 128),(R Z6761 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3209,Z6938,(R u4 Z155 4)⟩,⟨Z964,Z4391,Z964,Z964⟩,⟨(R u15 Z1572 15),(R Z5337 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u106 Z2380 106),Z6070,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u4 Z340 4),Z3456,Z7135,(R u4 Z340 4)⟩,⟨Z1124,(R Z4710 u124 124),Z1124,Z1124⟩,⟨Z1816,Z5508,Z1816,Z1816⟩,⟨Z2611,Z6310,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z581 68),Z3686,(R Z7329 u111 111),(R u68 Z581 68)⟩,⟨Z1302,(R Z4858 u78 78),Z1302,Z1302⟩,⟨(R u104 Z2007 104),Z5721,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2758 53),Z6561,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z724 15),(R Z3988 u78 78),(R Z7528 u111 111),(R u15 Z724 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5165,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2198,(R Z5844 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z6790 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R u64 (R u32 Z3271 32) 64),(R Z6998 u111 111),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),Z4520,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5401,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2413,Z6134,Z2413,Z2413⟩⟩,⟨⟨(R u1 Z392 1),Z3527,Z7183,(R u1 Z392 1)⟩,⟨Z1161,(R Z4761 u78 78),Z1161,Z1161⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5564,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2665,Z6362,Z2665,Z2665⟩⟩,⟨⟨Z645,Z3741,Z7373,Z645⟩,⟨Z1335,(R (R Z4886 u78 78) u124 124),Z1335,Z1335⟩,⟨(R u104 Z2070 104),Z5742,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2805,Z6646,Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4038 u78 78) u124 124),Z7643,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1496,Z5186,Z1496,Z1496⟩,⟨(R Z2240 u111 111),(R Z5861 u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6834,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37535 ok37535)
