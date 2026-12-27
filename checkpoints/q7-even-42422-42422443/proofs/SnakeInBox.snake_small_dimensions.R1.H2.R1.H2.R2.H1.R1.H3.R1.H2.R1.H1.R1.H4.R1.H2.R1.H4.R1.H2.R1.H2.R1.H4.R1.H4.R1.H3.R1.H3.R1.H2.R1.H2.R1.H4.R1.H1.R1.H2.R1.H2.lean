import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s31094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 9150566940944269787182) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 17181925564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 1153043562746331192) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 9371927887421373104206) (lf 3288719405) (lf 3288719405)) (node (lf 1810649) (lf 6789095451536813932558) (lf 1810649) (lf 1810649)) (lf 2007267)) (node (node (lf 5973155865) (lf 12483354682) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 1022407284896333838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 8191093041535610290198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445854497302812360888)) (node (node (lf 122606352326807) (lf 102265185058846) (lf 122606352326807) (lf 122606352326807)) (node (lf 118211393167559) (lf 1022425978070679588) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229124) (lf 1153025968949411872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211543))) (node (node (node (lf 1597603) (lf 3293529) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 13825065012) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644899552838074382) (lf 1022438075651555408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 990906279848018000) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387275) (lf 86870478651422) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579237) (lf 9371981935014948159574) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 1153011674090078222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389566565)) (node (node (lf 1319067) (lf 1144027564110495822) (lf 1319067) (lf 1319067)) (node (lf 12819325103) (lf 1022405086409916438) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1153030366324899862) (lf 16980353243) (lf 16980353243)) (lf 14020088513050675347548)) (node (node (lf 8191210140627843104918) (lf 126454441230366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973286981) (lf 103365904982064) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 140750106165284) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789))) (node (node (node (lf 204805) (lf 3391845) (lf 204805) (lf 204805)) (node (lf 11068532857727317475340) (lf 113262180548666) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125265038) (lf 846764700271378444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248936145) (lf 8117504245614475083838) (lf 17248936145) (lf 17248936145))) (node (node (lf 3288473615) (lf 102263641554988) (lf 3288473615) (lf 3288473615)) (node (lf 12819161239) (lf 138555109113976) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571222) (lf 7305766415188206534670) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114800375)) (node (node (lf 1810621) (lf 16912539772) (lf 1810621) (lf 1810621)) (node (lf 175926021652512) (lf 1022418280818081818) (lf 175926021652512) (lf 175926021652512)) (node (lf 12913148743045081579550) (lf 1153018271965249562) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 9445881521099733975230)) (node (node (lf 12013887651) (lf 13690830892) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 124807187726392) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 855787295105073200) (lf 15638241481) (lf 15638241481)) (lf 3522863))) (node (node (node (lf 109962438246534) (lf 3457387) (lf 109962438246534) (lf 109962438246534)) (node (lf 105015240155303) (lf 9150512914241415659596) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1153025967607234572) (lf 14027432081) (lf 14027432081)) (node (lf 1153052362329948336) (lf 1153040265150922822) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14027071633) (lf 1116988374160179246) (lf 14027071633) (lf 14027071633)) (node (lf 16644513960) (lf 1022418279878557708) (lf 16644513960) (lf 16644513960)) (node (lf 52233044189211) (lf 5903651740395191353366) (lf 52233044189211) (lf 52233044189211)) (lf 113643491687329514818043960)) (node (node (lf 52228882915351) (lf 1144052852877934716) (lf 52228882915351) (lf 52228882915351)) (node (lf 125907840311491) (lf 138001327063072) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 846773497706709024) (lf 827491) (lf 827491)) (lf 3227913)) (node (node (lf 10846892702916925472774) (lf 1135033558256893996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132458688525) (lf 124807858847814) (lf 51132458688525) (lf 51132458688525)) (node (lf 614443) (lf 1153043562209460272) (lf 614443) (lf 614443)) (lf 3473729)))) (node (node (node (node (lf 548871) (lf 3490127) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 136351119769646) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 1022425980218163268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 972881985733853246) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288702993) (lf 138552290541646) (lf 3288702993) (lf 3288702993)) (node (lf 1810629) (lf 1153006176531857422) (lf 1810629) (lf 1810629)) (lf 2023635)) (node (node (lf 10404368998033136959498) (lf 927853682484691020) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16912982202) (lf 103363623280654) (lf 16912982202) (lf 16912982202)) (node (lf 9224371956382669815962) (lf 1153022669743390742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1040507)) (node (node (lf 87421577519247) (lf 112160789856286) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023109831) (lf 1044959919126413348) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1153035864554209312) (lf 1892455) (lf 1892455)) (lf 3326231))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 15301640244) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967751) (lf 1044959922616074328) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958119) (lf 999917877149286488) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 918821194462494750) (lf 96217938911371) (lf 96217938911371)) (node (lf 1387172460663054372) (lf 138553095848026) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 119311441748119) (lf 7674638246268285353998) (lf 119311441748119) (lf 119311441748119)) (lf 16712114405)) (node (node (lf 1269901) (lf 1144031962157006934) (lf 1269901) (lf 1269901)) (node (lf 140200551866543) (lf 1022418280549646358) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980353229) (lf 1153042460952985622) (lf 16980353229) (lf 16980353229)) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 8486529181489698734110) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1022424879364341808) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 846773498109362214) (lf 66527500755017) (lf 66527500755017)) (lf 3162407))) (node (node (node (lf 335889) (lf 3408231) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 9371909862027747311674) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 1153018271025725452) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906709713) (lf 8191345265104976052286) (lf 15906709713) (lf 15906709713))) (node (node (lf 5435957261) (lf 360455) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287270054) (lf 9371981942711529554020) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 1153025967741452302) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 18144022454295) (lf 1035953267681312868) (lf 18144022454295) (lf 18144022454295)) (node (lf 13356277955) (lf 1022425977399590938) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 140750106083354) (lf 140202699612367) (lf 140202699612367)) (lf 17249050873)) (node (node (lf 29140078370853) (lf 14362001452) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980291) (lf 1022435875017654328) (lf 13758980291) (lf 13758980291)) (node (lf 16712016073) (lf 990895283926433840) (lf 16712016073) (lf 16712016073)) (lf 3424565))) (node (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 125358016593996) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 5682272792713718054926) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 1153049061244076102) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 119855827861556) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 1022421578413490188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 7010456384819777716246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956299993)) (node (node (lf 34636696838159) (lf 1134993975837818910) (lf 34636696838159) (lf 34636696838159)) (node (lf 15369576645) (lf 1022431475360464928) (lf 15369576645) (lf 15369576645)) (node (lf 1876195) (lf 1153018272367902752) (lf 1876195) (lf 1876195)) (lf 3178765)) (node (node (lf 10847144907794593103878) (lf 11677368366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59929625468997) (lf 124809066807384) (lf 59929625468997) (lf 59929625468997)) (node (lf 2056429) (lf 936852088934760504) (lf 2056429) (lf 2056429)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 9371972905825460846638) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1044959921273897028) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 140750240579646) (lf 2072813) (lf 2072813))) (node (node (lf 112159850864778) (lf 3539325) (lf 112159850864778) (lf 112159850864778)) (node (lf 97318457376912) (lf 125358687682646) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 7010483402019495477262) (lf 1761367) (lf 1761367)) (lf 1859795)) (node (node (lf 12550660251) (lf 1117004866834595916) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 1022424877082640398) (lf 8523341883) (lf 8523341883)) (node (lf 191323345494106) (lf 990895282181603350) (lf 191323345494106) (lf 191323345494106)) (lf 2089211)) (node (node (lf 122606218076303) (lf 9371873817837565493278) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093574) (lf 103365233893414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 846773497975144484) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277083))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 17046683700) (lf 11745452171) (lf 11745452171)) (node (lf 122609439695047) (lf 140752723869788) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718439) (lf 1044957171957956702) (lf 17114718439) (lf 17114718439))) (node (node (lf 6420178585566483398790) (lf 10604306462) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819308711) (lf 9372081016405773746266) (lf 12819308711) (lf 12819308711)) (node (lf 119311441649815) (lf 7010591488410552565774) (lf 119311441649815) (lf 119311441649815)) (lf 2007269)) (node (node (lf 14832328845) (lf 1026940570868416602) (lf 14832328845) (lf 14832328845)) (node (lf 17114325151) (lf 1022425977131155478) (lf 17114325151) (lf 17114325151)) (node (lf 52232909938719) (lf 6789122479731647971354) (lf 52232909938719) (lf 52232909938719)) (lf 14093884496544902398014)) (node (node (lf 10805829777) (lf 9372062969021915398174) (lf 10805829777) (lf 10805829777)) (node (lf 15638012103) (lf 1022438073504071728) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757367775272) (lf 140750106181670) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309863))) (node (node (node (lf 598057) (lf 3178857) (lf 598057) (lf 598057)) (node (lf 91276186993368266130636814) (lf 9371927876426256826426) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513254010252525584) (lf 8117396131735627300876) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15906513073) (lf 8191291225207982391364) (lf 15906513073) (lf 15906513073))) (node (node (lf 9731956877) (lf 138547525812268) (lf 9731956877) (lf 9731956877)) (node (lf 1107989973884518550) (lf 16845865059) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495359512) (lf 1153030365788028942) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2023655)) (node (node (lf 18144022421519) (lf 1144039658134208519) (lf 18144022421519) (lf 18144022421519)) (node (lf 14161633475) (lf 1022439171539320858) (lf 14161633475) (lf 14161633475)) (node (lf 122609976598687) (lf 8117459189826991996954) (lf 122609976598687) (lf 122609976598687)) (lf 3260675)) (node (node (lf 88255274414891845003001860) (lf 1035947767908483116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 140752723574840) (lf 14698537163) (lf 14698537163)) (node (lf 893027) (lf 7969849220534656024624) (lf 893027) (lf 893027)) (lf 3391803))) (node (node (node (lf 11476770955) (lf 3473779) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 139651667968076) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 6789077437138304417806) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 1153049061915164752) (lf 974947) (lf 974947))) (node (node (lf 10256777031044749778950) (lf 126452897726516) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 94905178124557991190806554) (lf 1022435872064864268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350227) (lf 6493974572352735019030) (lf 122610379350227) (lf 122610379350227)) (lf 141303956283625)) (node (node (lf 86441664369572614550798350) (lf 95668115193886) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 56630687883331) (lf 1044959918857977888) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 891816091050360864) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 127005338427555) (lf 9371783754641110941742) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 122058407960670) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 1153025970560024632) (lf 2056431) (lf 2056431)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 12482723892) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534031) (lf 1022439174492110918) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484301) (lf 140750643232836) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370651179753903570950) (lf 3441023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959840787) (lf 139652339056726) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 8560009904213916385294) (lf 48934106488855) (lf 48934106488855)) (lf 2007157)) (node (node (lf 14698373275) (lf 13825531982) (lf 14698373275) (lf 14698373275)) (node (lf 34638576082975) (lf 1044959917650018318) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353243) (lf 8191210135125922136086) (lf 16980353243) (lf 16980353243)) (lf 14020088513050675347548)) (node (node (lf 122608365592727) (lf 9371909846634584522782) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 855787294299766820) (lf 135805189808295) (lf 135805189808295)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1144050653250650164) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 8190993956846249820172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 7674737351848366751806) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842271574514024582) (lf 1134993976576671774) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577405079) (lf 139653278580836) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068439) (lf 936852086116188174) (lf 135804653068439) (lf 135804653068439)) (lf 8121147479)) (node (node (lf 1810593) (lf 15436144742) (lf 1810593) (lf 1810593)) (node (lf 4228325409) (lf 1044959918186889238) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418639) (lf 8191075029336124031002) (lf 69825364418639) (lf 69825364418639)) (lf 141304358756543)) (node (node (lf 11208532131) (lf 426028) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 140752723509296) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659625) (lf 1153040263003439142) (lf 128108608659625) (lf 128108608659625)) (lf 3457325))) (node (node (node (lf 1646727) (lf 3342697) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 138550948364346) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858316945) (lf 990895281510514700) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248690353) (lf 8191345268403510935620) (lf 17248690353) (lf 17248690353))) (node (node (lf 10805715085) (lf 927837189810274350) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119897) (lf 1022405085738827788) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885015) (lf 8191345238716696985614) (lf 16711885015) (lf 16711885015)) (lf 66527500640313)) (node (node (lf 52229017165839) (lf 1144040758250029158) (lf 52229017165839) (lf 52229017165839)) (node (lf 97926681079912863791333380) (lf 1022413883174158368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1004422578034032798) (lf 846766900636844064) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3547567)) (node (node (lf 125355601207458) (lf 16912449580) (lf 125355601207458) (lf 125355601207458)) (node (lf 8043708269824413548682) (lf 107764756799556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909387) (lf 1153030368069730352) (lf 909387) (lf 909387)) (lf 3522875))) (node (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 117661569302606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777875) (lf 8191029986742780477454) (lf 1777875) (lf 1777875)) (node (lf 811059) (lf 1153049062720471132) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 927843786880041018) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 140752723214348) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 8117288050842128351254) (lf 121510733439131) (lf 121510733439131)) (lf 141303956185273)) (node (node (lf 105014166282395) (lf 10603626526) (lf 105014166282395) (lf 105014166282395)) (node (lf 98531217821732469624815622) (lf 1022418281489170468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 1044938478381236256) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244303)) (node (node (lf 1384489) (lf 117659421818926) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 127558584074344) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 8117504242315940200504) (lf 1859755) (lf 1859755)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 9371927869829187059758) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1022435875420307518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 882809993186279486) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719401) (lf 125358150811726) (lf 3288719401) (lf 3288719401)) (node (lf 16443449541) (lf 7010456380421731205134) (lf 16443449541) (lf 16443449541)) (lf 2007251)) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1022408384407977998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 1153012774138593302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445854497302812229816)) (node (node (lf 105014166282383) (lf 8412553054010376405022) (lf 105014166282383) (lf 105014166282383)) (node (lf 118211393151171) (lf 1022431475628900388) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 8191246169420499304480) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227927))) (node (node (node (lf 106663500660870) (lf 3342681) (lf 106663500660870) (lf 106663500660870)) (node (lf 8560118009301034123428) (lf 14362001460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609573945547) (lf 1022439175163199568) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 999913479102775376) (lf 8523735119) (lf 8523735119))) (node (node (lf 96217938927759) (lf 783713205641134110) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716797751741530148) (lf 125358956118106) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151126) (lf 1153012773601722382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566517)) (node (node (lf 10805797005) (lf 14362402902) (lf 10805797005) (lf 10805797005)) (node (lf 12819325087) (lf 1022407285433204758) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 8191291199919214952470) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131228)) (node (node (lf 8191210140627843104910) (lf 136350046027806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047028805) (lf 124807187660848) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 7969849213937586257956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173))) (node (node (node (lf 335877) (lf 3424613) (lf 335877) (lf 335877)) (node (lf 11068532859376786243596) (lf 8412643141396086767674) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092016033906830) (lf 846766899294666764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248936113) (lf 8191291221909447508030) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957263) (lf 112159246352428) (lf 5435957263) (lf 5435957263)) (node (lf 16577454231) (lf 139654620758136) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 7674701296663068655630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130791)) (node (node (lf 14832607373) (lf 17046683653) (lf 14832607373) (lf 14832607373)) (node (lf 175926021586976) (lf 103364428587034) (lf 175926021586976) (lf 175926021586976)) (node (lf 122610245099727) (lf 1153022670011826202) (lf 122610245099727) (lf 122610245099727)) (lf 9408965512754617893054)) (node (node (lf 8338730055520019054755) (lf 1117004865827602476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 1022424879901212728) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 882808892869345328) (lf 15638241449) (lf 15638241449)) (lf 3244337))) (node (node (node (lf 1138699) (lf 3506539) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 117661435084876) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 8191237151226128269324) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153052362061512880) (lf 8191345269503022563398) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14027202705) (lf 1144009971924451374) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 103363489062924) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 6493947550754970746902) (lf 51133398278171) (lf 51133398278171)) (lf 13872496543862660726840)) (node (node (lf 34636696870927) (lf 837756396002181150) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369543875) (lf 1022421579755667488) (lf 15369543875) (lf 15369543875)) (node (lf 843875) (lf 7010555469509138186272) (lf 843875) (lf 843875)) (lf 3260681)) (node (node (lf 88859811084653856798556166) (lf 1144040757645852716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 114361826566224) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 1153049059767681072) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 138550143057966) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 1022431477776384068) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 990896384243367998) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270329483268) (lf 3441021) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11215841098488869093392) (lf 139651802185806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2007261) (lf 6493974567954688507918) (lf 2007261) (lf 2007261)) (lf 2023603)) (node (node (lf 10404369013426501148690) (lf 13691314252) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564735) (lf 124807187382286) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 855787293360242710) (lf 1810525) (lf 1810525)) (lf 1007707)) (node (node (lf 105014032031895) (lf 7896134291938117009438) (lf 105014032031895) (lf 105014032031895)) (node (lf 7896134315035445444742) (lf 140752723410980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 8191345248612301635616) (lf 57731273252903) (lf 57731273252903)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 15435874356) (lf 3959808043) (lf 3959808043)) (node (lf 114912858267791) (lf 140752723837016) (lf 114912858267791) (lf 114912858267791)) (node (lf 2089199) (lf 140751985410136) (lf 2089199) (lf 2089199))) (node (node (lf 113810124955787) (lf 927828393717252126) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819308723) (lf 139652607492186) (lf 12819308723) (lf 12819308723)) (node (lf 122610110881991) (lf 8191147080333092323342) (lf 122610110881991) (lf 122610110881991)) (lf 2040053)) (node (node (lf 1548443) (lf 14630469637) (lf 1548443) (lf 1548443)) (node (lf 140200551866527) (lf 103364160151574) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1153043560464629782) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 2214846489) (lf 9371972897029367824414) (lf 2214846489) (lf 2214846489)) (node (lf 13490512069) (lf 1022425978875985968) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 1153018272770555942) (lf 66527500754985) (lf 66527500754985)) (lf 3211559))) (node (node (node (lf 598033) (lf 3424615) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 119859250413626) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513254010252525640) (lf 846777894411108364) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906709681) (lf 1153042463637340222) (lf 15906709681) (lf 15906709681))) (node (node (lf 3288604689) (lf 1105964) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 9372063007504822370404) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882121) (lf 1153029266276384782) (lf 66526426882121) (lf 66526426882121)) (lf 17114783959)) (node (node (lf 18144022454287) (lf 1117018059967332359) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624713411) (lf 1022431474957811738) (lf 13624713411) (lf 13624713411)) (node (lf 122610245034143) (lf 7969849208440028119066) (lf 122610245034143) (lf 122610245034143)) (lf 141304291885304)) (node (node (lf 55528894341157) (lf 1035945568885194796) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 1022438074040942648) (lf 14698520779) (lf 14698520779)) (node (lf 16712016041) (lf 999902483181191216) (lf 16712016041) (lf 16712016041)) (lf 3473717))) (node (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 96218744414351) (lf 126457528238156) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 5903633721598635327502) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 8560262142076933308496) (lf 958547) (lf 958547))) (node (node (lf 10256524826167014998022) (lf 425989) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909018) (lf 1022424876948422668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 8117261029244364079126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303956299961)) (node (node (lf 52228882882575) (lf 1144001175226777630) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369609413) (lf 1022435873407041568) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 846777895753285664) (lf 1892579) (lf 1892579)) (lf 3195149)) (node (node (lf 11745435815) (lf 1144009971319865390) (lf 11745435815) (lf 11745435815)) (node (lf 51132458639373) (lf 120958896332892) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 990895284463304760) (lf 1941707) (lf 1941707)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 9371981913024715604014) (lf 12416524455) (lf 12416524455)) (node (lf 61029271347279) (lf 140752723673156) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941709) (lf 936856487249707076) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 7674566188674247294990) (lf 48934106587207) (lf 48934106587207)) (lf 1859763)) (node (node (lf 14698143899) (lf 1135019265344110668) (lf 14698143899) (lf 14698143899)) (node (lf 4228243487) (lf 1022425976594284558) (lf 4228243487) (lf 4228243487)) (node (lf 1567320846287716428) (lf 999902481436360726) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 2056411)) (node (node (lf 122608365592731) (lf 8043744273325080887326) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466157489704943750) (lf 124807187578918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1153018272636338212) (lf 131407277777095) (lf 131407277777095)) (lf 3408159))) (node (node (node (lf 581639) (lf 3244381) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1144039658134208564) (lf 12550758563) (lf 12550758563)) (node (lf 122609439694991) (lf 140752723886174) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911055) (lf 140752388063326) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600770206283894702214) (lf 1026907585519583262) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819308695) (lf 126459138850916) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631447) (lf 8117396132835138928654) (lf 122609976631447) (lf 122609976631447)) (lf 2023543)) (node (node (lf 14832607387) (lf 1117012563415990362) (lf 14832607387) (lf 14832607387)) (node (lf 140200551768223) (lf 1022431474689376278) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451407) (lf 846764701210902554) (lf 69825364451407) (lf 69825364451407)) (lf 14093884496544365527102)) (node (node (lf 10805821584) (lf 11677319212) (lf 10805821584) (lf 10805821584)) (node (lf 14027399365) (lf 1022439173015715888) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757233557544) (lf 8117459196424061763622) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3326247))) (node (node (node (lf 79791760605869320014184452) (lf 3211625) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513254010252492816) (lf 855787292689154060) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248886993) (lf 8560226106682844512324) (lf 17248886993) (lf 17248886993))) (node (node (lf 10805715087) (lf 139647037456428) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 1022395190134030348) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 8191291195521168441358) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2023639)) (node (node (lf 34636831121431) (lf 1144039658738401380) (lf 34636831121431) (lf 34636831121431)) (node (lf 8338874188302428700867) (lf 1044959918455324698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579551) (lf 1153030366593335322) (lf 140202699579551) (lf 140202699579551)) (lf 3416479)) (node (node (lf 125905424130211) (lf 15301640236) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893197963) (lf 104466221916222) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 8191210149419573297200) (lf 893003) (lf 893003)) (lf 3440955))) (node (node (node (lf 13624254603) (lf 3539315) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 9298185946023162839116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 846759202847375374) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1153042465382170712) (lf 974931) (lf 974931))) (node (node (lf 14429708439) (lf 138547525812276) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 1022438071088152588) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 6789122477532624715798) (lf 122610379350219) (lf 122610379350219)) (lf 141303956283609)) (node (node (lf 86441664369572064459407374) (lf 8486285987109820284958) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 56630687948871) (lf 140752723378208) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 972880884343177248) (lf 57731139018789) (lf 57731139018789)) (lf 3326221)) (node (node (lf 15503515811) (lf 112161863598126) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 124809469460574) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 7674728341350577111096) (lf 1958091) (lf 1958091)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 13690830900) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 1044959921408114758) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 972886383780364358) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1532083) (lf 9371972927815693402198) (lf 1532083) (lf 1532083)) (node (lf 52232641470487) (lf 1153009475066789902) (lf 52232641470487) (lf 52232641470487)) (lf 8389599349)) (node (node (lf 102815008776331) (lf 1035941173053407310) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705583) (lf 140752723230734) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810651) (lf 1153025968278323222) (lf 1810651) (lf 1810651)) (lf 1711436586065756268)) (node (node (lf 122608365592719) (lf 119857371365406) (lf 122608365592719) (lf 122608365592719)) (node (lf 5973286983) (lf 1044959919260631078) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 882808892064038948) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244321))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1144052852273938484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8191291231262545068174) (lf 1152999579327774732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 8117459209618201296958) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 1144001175831429150) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 136354877866086) (lf 12819259559) (lf 12819259559)) (node (lf 135804116066455) (lf 990895281644732430) (lf 135804116066455) (lf 135804116066455)) (lf 8523800679)) (node (node (lf 14832607393) (lf 16644104312) (lf 14832607393) (lf 14832607393)) (node (lf 4228259873) (lf 140752723296278) (lf 4228259873) (lf 4228259873)) (node (lf 52232641437727) (lf 8560009910810986151962) (lf 52232641437727) (lf 52232641437727)) (lf 140203773386943)) (node (node (lf 11476967587) (lf 981886979388424236) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 140749300523056) (lf 15638077641) (lf 15638077641)) (node (lf 16712016103) (lf 1153042462026727462) (lf 16712016103) (lf 16712016103)) (lf 3522861))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 139650460008506) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 999902480765272076) (lf 14027448521) (lf 14027448521)) (node (lf 1153052362330144976) (lf 8117504250012521594950) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11879456909) (lf 11678048302) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 1022407284762116108) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 1153042460416114702) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164312)) (node (node (lf 52231030448159) (lf 1135043454599921784) (lf 52231030448159) (lf 52231030448159)) (node (lf 11953940559313576148996) (lf 1022418281220735008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144036915530088606) (lf 8117306070738196004896) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3383707)) (node (node (lf 15302172834) (lf 17046683692) (lf 15302172834) (lf 15302172834)) (node (lf 1679437) (lf 124807724630084) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1153035865627951152) (lf 909355) (lf 909355)) (lf 3350935))) (node (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 9150548944137946316878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810643) (lf 1153003977508569102) (lf 1810643) (lf 1810643)) (lf 679987)) (node (node (lf 5972893719) (lf 981886982408585274) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1022399588314824718) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 8191075027137100775446) (lf 121510733373595) (lf 121510733373595)) (lf 141303956054201)) (node (node (lf 122606352326811) (lf 1035914782559338526) (lf 122606352326811) (lf 122606352326811)) (node (lf 98531217821735768226848774) (lf 103365099675684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 140750106132512) (lf 130307766132933) (lf 130307766132933)) (lf 3260687)) (node (node (lf 2751782949) (lf 8486466139891008454702) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 17181409379) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 1153035866164822072) (lf 2056395) (lf 2056395)) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3440975) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 125356003328046) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 140750239850558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 891817192441036862) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719377) (lf 126457662455886) (lf 3288719377) (lf 3288719377)) (node (lf 1777861) (lf 8117261024846317568014) (lf 1777861) (lf 1777861)) (lf 2007219)) (node (node (lf 50031738740763) (lf 1116994971229945914) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 1022413881966198798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 846773497035620374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9187586568371679461560)) (node (node (lf 122606352326799) (lf 9150422816960100646942) (lf 122606352326799) (lf 122606352326799)) (node (lf 127007486173379) (lf 1022435873675477028) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 1153030366995988512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277079))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1035945568885194804) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1044959922079203408) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 140751448539216) (lf 8523735087) (lf 8523735087))) (node (node (lf 113810124972175) (lf 86870478716958) (lf 113810124972175) (lf 113810124972175)) (node (lf 1387172460663054386) (lf 126458467762266) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 103367511432038389123694614) (lf 846773496498749454) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7852564533)) (node (node (lf 12684894363) (lf 1035945571099918422) (lf 12684894363) (lf 12684894363)) (node (lf 17114325179) (lf 1022408384944848918) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 1153035863883120662) (lf 1810637) (lf 1810637)) (lf 9445872513900345131196)) (node (node (lf 8191210140627843072142) (lf 138549069316126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5973352521) (lf 138001327194160) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 1153035864822644772) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 598021) (lf 3457381) (lf 598021) (lf 598021)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 1153035866567475262) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731789) (lf 113258757996588) (lf 2214731789) (lf 2214731789)) (node (lf 16577257623) (lf 139654889193596) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061472918) (lf 8117423154432903200782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130775)) (node (node (lf 990895282853200012) (lf 17046683655) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1597507) (lf 124807187480602) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 855787293628678170) (lf 140202699612375) (lf 140202699612375)) (lf 17249067261)) (node (node (lf 1351717) (lf 1144026463994478636) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1022425979412856888) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 891816092124102704) (lf 136904835899593) (lf 136904835899593)) (lf 3375413))) (node (node (node (lf 1006739467) (lf 3539307) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 119860458373196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 8191291194421656813580) (lf 1728595) (lf 1728595)) (node (lf 1153051262549885104) (lf 1153042464174211142) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1812127763) (lf 102263641554996) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 124807187365900) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 6789095455934860443670) (lf 52232909840411) (lf 52232909840411)) (lf 13872496542763149099064)) (node (node (lf 52228882915343) (lf 10603560990) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758963909) (lf 1022424878290599968) (lf 13758963909) (lf 13758963909)) (node (lf 811075) (lf 7674638256163890004000) (lf 811075) (lf 811075)) (lf 3293449)) (node (node (lf 10847144904496058220550) (lf 1135043453861691436) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 124808529936464) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 855787295641944120) (lf 1958125) (lf 1958125)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 139649654702126) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784587) (lf 1022438074846249028) (lf 52232238784587) (lf 52232238784587)) (node (lf 7315497005) (lf 999903583498125374) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 3473789) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 119861129461846) (lf 11879702697) (lf 11879702697)) (node (lf 2007237) (lf 6789122473134578204686) (lf 2007237) (lf 2007237)) (lf 2056419)) (node (node (lf 10404369013426501148682) (lf 1026932874287022156) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341807) (lf 138001326915598) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605901) (lf 891816090379272214) (lf 68725718605901) (lf 68725718605901)) (lf 1007675)) (node (node (lf 122606218076311) (lf 8043708244528061857822) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486430125394151096454) (lf 1022413883576811558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 1153042461624074272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195163))) (node (node (node (lf 122887) (lf 3490139) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 16643981364) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945487) (lf 1022439175968505948) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958095) (lf 999920076172542044) (lf 1958095) (lf 1958095))) (node (node (lf 113811198697611) (lf 963857190736281630) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416606375) (lf 9150621008329054142554) (lf 12416606375) (lf 12416606375)) (node (lf 135804653084887) (lf 1153018271159943182) (lf 135804653084887) (lf 135804653084887)) (lf 16980549861)) (node (node (lf 1810587) (lf 14630469639) (lf 1810587) (lf 1810587)) (node (lf 12819226783) (lf 124807187447830) (lf 12819226783) (lf 12819226783)) (node (lf 52232909938767) (lf 1153049058022850582) (lf 52232909938767) (lf 52232909938767)) (lf 14093884496544902529118)) (node (node (lf 2214846481) (lf 9150620975343705309214) (lf 2214846481) (lf 2214846481)) (node (lf 14027399367) (lf 1022431476434206768) (lf 14027399367) (lf 14027399367)) (node (lf 13282128667113555558440) (lf 1153022670817132582) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227943))) (node (node (node (lf 335897) (lf 3457383) (lf 335897) (lf 335897)) (node (lf 25841409253391) (lf 8412697184591615311930) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396576851988690042896) (lf 7231952416195958210572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248919761) (lf 1153043563148984382) (lf 17248919761) (lf 17248919761))) (node (node (lf 5436088337) (lf 126452897726508) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675349635222) (lf 9372081021903331885156) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882073) (lf 8117459183229922230286) (lf 66526426882073) (lf 66526426882073)) (lf 2089207)) (node (node (lf 34636831121435) (lf 1135032459483644004) (lf 34636831121435) (lf 34636831121435)) (node (lf 13624729795) (lf 1022435873004388378) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 8191210137324945391642) (lf 140202699612319) (lf 140202699612319)) (lf 3162371)) (node (node (lf 88253503491431971867082756) (lf 1144031961552699436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 999900278990553144) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 1044938479454978096) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522869))) (node (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 136353133035596) (lf 105015105904783) (lf 105015105904783)) (node (lf 1794259) (lf 6124994650483552600078) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 8191345275000580702288) (lf 958515) (lf 958515))) (node (node (lf 84023517438318590189256710) (lf 425991) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751532957843482) (lf 1022425976460066828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 8191048005539336503318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136905775456473)) (node (node (lf 52231030431767) (lf 6862972508620426952734) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026932878649893058) (lf 1022438072430329888) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1859779) (lf 1153022670414479392) (lf 1859779) (lf 1859779)) (lf 3244301)) (node (node (lf 15503532199) (lf 7527109347266800336942) (lf 15503532199) (lf 15503532199)) (node (lf 59929625468941) (lf 124809335242844) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941675) (lf 999902483718062136) (lf 1941675) (lf 1941675)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 9372062977818008420398) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784527) (lf 1022431477910601798) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 990899682778251332) (lf 16980484325) (lf 16980484325))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857203) (lf 136353804124246) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 8117288046444081840142) (lf 52232775721031) (lf 52232775721031)) (lf 1728691)) (node (node (lf 12550627467) (lf 1144026464598868044) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 1022431474152505358) (lf 8523341871) (lf 8523341871)) (node (lf 191323345494092) (lf 140750106050582) (lf 191323345494092) (lf 191323345494092)) (lf 2056379)) (node (node (lf 105014031999119) (lf 117658348077086) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 1022424878693253158) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 8117396144929766834212) (lf 128108608413863) (lf 128108608413863)) (lf 3490079))) (node (node (node (lf 1171591) (lf 3277149) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 1117019159478976564) (lf 12550758539) (lf 12550758539)) (node (lf 122609439662223) (lf 140753059471464) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911023) (lf 140753059151976) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 1035914784774340638) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577454265) (lf 136354743648356) (lf 16577454265) (lf 16577454265)) (node (lf 118211661586583) (lf 1153022669206519822) (lf 118211661586583) (lf 118211661586583)) (lf 8523817079)) (node (node (lf 1319053) (lf 1144034161180262490) (lf 1319053) (lf 1319053)) (node (lf 1144019321196232862) (lf 1022435872735952918) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 52232909873183) (lf 7010483408616565243930) (lf 52232909873183) (lf 52232909873183)) (lf 115457101795695841518534718)) (node (node (lf 1335331) (lf 1144009971319816236) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 1044959919931719728) (lf 14564270277) (lf 14564270277)) (node (lf 15638257893) (lf 1153030367398641702) (lf 15638257893) (lf 15638257893)) (lf 3375405))) (node (node (node (lf 1187975) (lf 3228009) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 126456320278586) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010118275088) (lf 882808890453426188) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17248886961) (lf 1153035866970128452) (lf 17248886961) (lf 17248886961))) (node (node (lf 11879456911) (lf 95666571739182) (lf 11879456911) (lf 11879456911)) (node (lf 3825639449) (lf 1022399588180606988) (lf 3825639449) (lf 3825639449)) (node (lf 1549304248486395928) (lf 1153035863346249742) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 2039929)) (node (node (lf 52229017165847) (lf 1117019160485757030) (lf 52229017165847) (lf 52229017165847)) (node (lf 1613893) (lf 1022407286104293408) (lf 1613893) (lf 1613893)) (node (lf 140202699514015) (lf 1153042461221421082) (lf 140202699514015) (lf 140202699514015)) (lf 3482023)) (node (node (lf 11275640994) (lf 15435874348) (lf 11275640994) (lf 11275640994)) (node (lf 14698504387) (lf 124807321976894) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 1153025970023153712) (lf 892971) (lf 892971)) (lf 3473723))) (node (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 9371972922318135263308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 7010438366023221690382) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1153049062452035672) (lf 974899) (lf 974899))) (node (node (lf 117658348609670) (lf 139647037456436) (lf 117658348609670) (lf 117658348609670)) (node (lf 103916399583387) (lf 1022439170599796748) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 846764700942467094) (lf 122610379350171) (lf 122610379350171)) (lf 141303956283577)) (node (node (lf 88521357615255) (lf 9371729702649489375262) (lf 88521357615255) (lf 88521357615255)) (node (lf 98530627489893313900199942) (lf 1022408385884373028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 990895282852692000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162383)) (node (node (lf 15503581351) (lf 9371864819434403758126) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 138003608993886) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 8117450199120411656248) (lf 1958059) (lf 1958059)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 1026932871938015284) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465414) (lf 140754334302278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 999907981544636486) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723245044590043142) (lf 3506559) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466531) (lf 9150621006130030886998) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 846766899428884494) (lf 52232641372183) (lf 52232641372183)) (lf 8121131109)) (node (node (lf 120409073901723) (lf 1117005966346223694) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705567) (lf 140754333843470) (lf 69823216705567) (lf 69823216705567)) (node (lf 139103053766861) (lf 8117459187627968741398) (lf 139103053766861) (lf 139103053766861)) (lf 1711436586065756252)) (node (node (lf 7010483411371519295630) (lf 9371927861033094037534) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047028807) (lf 140754334040102) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 990895283121127460) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089))) (node (node (node (lf 204807) (lf 3514795) (lf 204807) (lf 204807)) (node (lf 11068532859376786292772) (lf 112162668904506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781587041621250719886) (lf 6493947545257412608012) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248936169) (lf 8191246185913173721150) (lf 17248936169) (lf 17248936169))) (node (node (lf 1140973581) (lf 95666571690028) (lf 1140973581) (lf 1140973581)) (node (lf 12819259543) (lf 138553901154406) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061571270) (lf 999902480899489806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800663)) (node (node (lf 1548429) (lf 16912449541) (lf 1548429) (lf 1548429)) (node (lf 3825606689) (lf 1022405086678351898) (lf 3825606689) (lf 3825606689)) (node (lf 69825364418591) (lf 1153009475872096282) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106334)) (node (node (lf 12013838499) (lf 12482723884) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 140754334122032) (lf 15638143177) (lf 15638143177)) (node (lf 15638257833) (lf 846777896827027504) (lf 15638257833) (lf 15638257833)) (lf 3408175))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 105015240155307) (lf 9371972912422530613306) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448465) (lf 140750105968652) (lf 14027448465) (lf 14027448465)) (node (lf 1153052362330144944) (lf 8560226107782356140102) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14026940557) (lf 1026916381612605486) (lf 14026940557) (lf 14026940557)) (node (lf 8120639513) (lf 1022408384273760268) (lf 8120639513) (lf 8120639513)) (node (lf 136354006221000) (lf 1153043559927758862) (lf 136354006221000) (lf 136354006221000)) (lf 13872496543863466164280)) (node (node (lf 17044242358287) (lf 1144050653250650119) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940561512599404548) (lf 103364831240224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1144036915530023070) (lf 8191093047033168429088) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178761)) (node (node (lf 15302197413) (lf 1135032458745249836) (lf 15302197413) (lf 15302197413)) (node (lf 51132458688581) (lf 138001864163396) (lf 51132458688581) (lf 51132458688581)) (node (lf 811083) (lf 1153040263674527792) (lf 811083) (lf 811083)) (lf 3375425))) (node (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 9371909873022863589454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728709) (lf 5903651735997144842254) (lf 1728709) (lf 1728709)) (lf 111830139851395718072385586)) (node (node (lf 3825475609) (lf 12482723845) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1022401787338113038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 8560009908611962896406) (lf 122610245066907) (lf 122610245066907)) (lf 136904835801273)) (node (node (lf 88521357582479) (lf 1144001175226843166) (lf 88521357582479) (lf 88521357582479)) (node (lf 113812943986883) (lf 124807187562532) (lf 113812943986883) (lf 113812943986883)) (node (lf 134705812644005) (lf 8117423164328507850784) (lf 134705812644005) (lf 134705812644005)) (lf 3293455)) (node (node (lf 3288670247) (lf 9371909855430677545006) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 17181728956) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 8560280143281303289912) (lf 2056363) (lf 2056363)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 126455514972206) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 140754334236734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 936853188714823742) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 136353267253326) (lf 3288703017) (lf 3288703017)) (node (lf 2007257) (lf 8191048001141289992206) (lf 2007257) (lf 2007257)) (lf 2023651)) (node (node (lf 50031738707979) (lf 1144016568994218042) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 1022418280012775438) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 1153018271696814102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1024123)) (node (node (lf 122608365609119) (lf 9371783745845017919518) (lf 122608365609119) (lf 122608365609119)) (node (lf 127008023044291) (lf 1022438072698765348) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 8191291205416773091360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293463))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 14630469684) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945543) (lf 1022439175700070488) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 990910677894529112) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198713999) (lf 837756401169678366) (lf 113811198713999) (lf 113811198713999)) (node (lf 1387172460461703204) (lf 136354072559706) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610110882003) (lf 7010555459613533536270) (lf 122610110882003) (lf 122610110882003)) (lf 16980582645)) (node (node (lf 14832378011) (lf 1135024762902249558) (lf 14832378011) (lf 14832378011)) (node (lf 105015911243935) (lf 1022413882503069718) (lf 105015911243935) (lf 105015911243935)) (node (lf 2072797) (lf 8191345243114743496726) (lf 2072797) (lf 2072797)) (lf 9445872513900345000124)) (node (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047094345) (lf 855780692867924016) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 8560280132286187012132) (lf 66527500755045) (lf 66527500755045)) (lf 3309861))) (node (node (node (lf 204817) (lf 3539301) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 9150548933142830039098) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 846773496364531724) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248919785) (lf 1153040264614051902) (lf 17248919785) (lf 17248919785))) (node (node (lf 3288473613) (lf 360453) (lf 3288473613) (lf 3288473613)) (node (lf 855785096216887446) (lf 9150621013826612281444) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798001593970114710) (lf 8191210130727875624974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2040055)) (node (node (lf 1302559) (lf 17046757502) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1022424877887946778) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 999902481704796186) (lf 122610245099679) (lf 122610245099679)) (lf 17249067257)) (node (node (lf 29140078338083) (lf 13825065004) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893214411) (lf 1022431476971077688) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 972880885416919088) (lf 136904835899561) (lf 136904835899561)) (lf 3391797))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 9150566957436944203852) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 8191345237617185357836) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 1153043563685855302) (lf 974965) (lf 974965))) (node (node (lf 3422773267) (lf 112159246352436) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 138001326899212) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 846761402407534614) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141303956300009)) (node (node (lf 52231030431771) (lf 1035914782559272990) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 1022425977802244128) (lf 125907840344261) (lf 125907840344261)) (node (lf 811043) (lf 8191147090228696973344) (lf 811043) (lf 811043)) (lf 3326217)) (node (node (lf 10847144907794660253702) (lf 1144050653250650156) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132727140365) (lf 118759873077336) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941731) (lf 891816092660973624) (lf 1941731) (lf 1941731)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 8486529190285791756334) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1022439174357893188) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941733) (lf 1044939579771912254) (lf 1941733) (lf 1941733))) (node (node (lf 13758505101) (lf 3506557) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 9371927891819419615318) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854691524) (lf 846764700405596174) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2056403)) (node (node (lf 10671579275) (lf 1035940073541779532) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 855762001170251790) (lf 4228341791) (lf 4228341791)) (node (lf 191321265094732) (lf 972880883672088598) (lf 191321265094732) (lf 191321265094732)) (lf 2072827)) (node (node (lf 105014032031887) (lf 113260301500446) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466154191170060422) (lf 1022418281623388198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 1153043561135718432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244315))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 16912449588) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 1044959922884509788) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958063) (lf 140752253845596) (lf 1958063) (lf 1958063))) (node (node (lf 113811198828687) (lf 981871589245796382) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416606359) (lf 9371981937213971415130) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881943) (lf 846777894545326094) (lf 122610110881943) (lf 122610110881943)) (lf 2072821)) (node (node (lf 12684845197) (lf 14630838362) (lf 12684845197) (lf 12684845197)) (node (lf 17114325167) (lf 1022424877619511318) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 6493974574551758274586) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902529086)) (node (node (lf 1297054836638023696) (lf 9298194927933650157598) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14564270279) (lf 1022435874480783408) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 855787294433984550) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260711))) (node (node (node (lf 598041) (lf 3506535) (lf 598041) (lf 598041)) (node (lf 34637770711055) (lf 9150566947541339553850) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 7674674273965792755724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248919729) (lf 7969930296323065118788) (lf 17248919729) (lf 17248919729))) (node (node (lf 5436219409) (lf 136348502523948) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287171734) (lf 9372063008604333998182) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1549287205854838808) (lf 8191246159524894654478) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 16577781975)) (node (node (lf 52229017165851) (lf 1144039658134208517) (lf 52229017165851) (lf 52229017165851)) (node (lf 14161600707) (lf 1022438072027676698) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 1153025968546758682) (lf 140202699579599) (lf 140202699579599)) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 14630469676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 1044959920468590648) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 140750106263600) (lf 909421) (lf 909421)) (lf 3359035))) (node (node (node (lf 10403029131) (lf 3424627) (lf 10403029131) (lf 10403029131)) (node (lf 105015105872015) (lf 138552156323916) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 6493929531958414721038) (lf 1728707) (lf 1728707)) (node (lf 1007735) (lf 1153043564356943952) (lf 1007735) (lf 1007735))) (node (node (lf 10256777027746147745798) (lf 1105972) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104749883086422042) (lf 1022431474018287628) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 1153006177068728342) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 136905775325369)) (node (node (lf 52231030431759) (lf 7527055295275178770462) (lf 52231030431759) (lf 52231030431759)) (node (lf 1630279) (lf 1022439171941974048) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 855787294031331360) (lf 1859747) (lf 1859747)) (lf 3260685)) (node (node (lf 11745419427) (lf 102266258800686) (lf 11745419427) (lf 11745419427)) (node (lf 100344827939109294114947140) (lf 138003474776156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 140750106329144) (lf 1958115) (lf 1958115)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9372080992216517935150) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 1022435875957178438) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 999906882033008708) (lf 15906676941) (lf 15906676941))) (node (node (lf 81604190059559036492267526) (lf 3408255) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 8191075022739054264334) (lf 52232775720983) (lf 52232775720983)) (lf 9224480056518695862450)) (node (node (lf 14698111115) (lf 981897977524863054) (lf 14698111115) (lf 14698111115)) (node (lf 8523341855) (lf 1022435872199081998) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 8117423158830949711894) (lf 14832853197) (lf 14832853197)) (lf 2072701)) (node (node (lf 122606218043535) (lf 8486466131094915432478) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528773) (lf 1022425978204897318) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 8191183121224739258404) (lf 131407143297191) (lf 131407143297191)) (lf 3178785))) (node (node (node (lf 1237127) (lf 3342685) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 1144040757645852724) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131406606491791) (lf 140754334580840) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 1153029269497610302) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581174406) (lf 1116979578067157022) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416508055) (lf 138553766936676) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 855787292823371790) (lf 122609976533143) (lf 122609976533143)) (lf 8121147495)) (node (node (lf 1548449) (lf 15301927012) (lf 1548449) (lf 1548449)) (node (lf 4228325425) (lf 1022439171270885398) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451359) (lf 8117288053041151606810) (lf 69825364451359) (lf 69825364451359)) (lf 141304358953183)) (node (node (lf 2617548835) (lf 112155286732844) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 140749300326448) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 1153035864956862502) (lf 136904835916005) (lf 136904835916005)) (lf 3440941))) (node (node (node (lf 1384583) (lf 3309929) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122137102) (lf 136351925076026) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 936852085981970444) (lf 14027448525) (lf 14027448525)) (node (lf 15638077617) (lf 8560262135479863541828) (lf 15638077617) (lf 15638077617))) (node (node (lf 14026940559) (lf 837765197262700590) (lf 14026940559) (lf 14026940559)) (node (lf 8120639541) (lf 1022401787203895308) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 1153040261392826382) (lf 14564384969) (lf 14564384969)) (lf 66528440295513)) (node (node (lf 34636831121423) (lf 1135033558995271782) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953832472922519257092) (lf 1022408385615937568) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1144036915530088654) (lf 1153043560733065242) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3514795)) (node (node (lf 125355601207458) (lf 16643981356) (lf 125355601207458) (lf 125355601207458)) (node (lf 14698504331) (lf 138001461510206) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 1153029268558086192) (lf 909411) (lf 909411)) (lf 3506491))) (node (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 8043744299713359953998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 8117243010447808053262) (lf 14564352197) (lf 14564352197)) (node (lf 811091) (lf 1153043565162250332) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 918836587625283642) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276715) (lf 1044959917515800588) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 7010483406417541988374) (lf 121510733439179) (lf 121510733439179)) (lf 141303956185305)) (node (node (lf 88521357615247) (lf 837756396002246686) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 1022413883442593828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 999902482107449376) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211535)) (node (node (lf 8486285992611741450374) (lf 113261375242286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 127555966140515) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 1153030368606601272) (lf 1859787) (lf 1859787)) (lf 3227975)))) (node (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1144026463994478644) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465358) (lf 1022435876628267088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 140750777450566) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044522893318) (lf 3539327) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550824099) (lf 9298194958719975735382) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907479) (lf 8191093037137563779086) (lf 65427317907479) (lf 65427317907479)) (lf 8121131061)) (node (node (lf 981886983952621706) (lf 1135020364855738446) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216607263) (lf 1022401787874983958) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832853197) (lf 8191246163922941165590) (lf 14832853197) (lf 14832853197)) (lf 1711436586065690716)) (node (node (lf 8191075032088930599054) (lf 125354929586206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5436416069) (lf 1022418282294476848) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 999902482375884836) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3326241))) (node (node (node (lf 139269) (lf 3375461) (lf 139269) (lf 139269)) (node (lf 11068532859376786292748) (lf 9371864826031473524794) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8781650092566125297806) (lf 7010456379322219577356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040927409) (lf 1153030369009254462) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214731791) (lf 9060122668) (lf 2214731791) (lf 2214731791)) (node (lf 12013854871) (lf 139653412798566) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 140750105985038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986798679)) (node (node (lf 1810573) (lf 16912449543) (lf 1810573) (lf 1810573)) (node (lf 175926021652528) (lf 1022407285701640218) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825364353055) (lf 846773497304055834) (lf 69825364353055) (lf 69825364353055)) (lf 9445881521099734106302)) (node (node (lf 11476983971) (lf 1144016568389681196) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 103366441852984) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1153022671488221232) (lf 16712016101) (lf 16712016101)) (lf 3457327))) (node (node (node (lf 1646761) (lf 3441003) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 113263388508236) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 7969849200743446724620) (lf 14027432137) (lf 14027432137)) (node (lf 1071986469257216176) (lf 1153035867104346182) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 11879587985) (lf 1116988373152940039) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 1022413881831981068) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1153049057485979662) (lf 1794139) (lf 1794139)) (lf 13872496543863466033208)) (node (node (lf 34636696870935) (lf 1144050653854679160) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758931139) (lf 124807187529760) (lf 13758931139) (lf 13758931139)) (node (lf 1144036915261587614) (lf 846768000148488224) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211529)) (node (node (lf 1368103) (lf 1144039658134208556) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 108864268427334) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 1153042462697816112) (lf 811051) (lf 811051)) (lf 3408193))) (node (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 119860592590926) (lf 1450033) (lf 1450033)) (node (lf 14832836805) (lf 6493947546356924235790) (lf 14832836805) (lf 14832836805)) (lf 2023669)) (node (node (lf 5972959257) (lf 12482723847) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1022405085873045518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 1153009475603660822) (lf 122610245001371) (lf 122610245001371)) (lf 9445854497302812360920)) (node (node (lf 105014166282391) (lf 8043618172535514284062) (lf 105014166282391) (lf 105014166282391)) (node (lf 118210990497987) (lf 1022424878559035428) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108474179749) (lf 8191210140623480274976) (lf 128108474179749) (lf 128108474179749)) (lf 3162391)) (node (node (lf 3825541159) (lf 119858445107246) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 17181409403) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1153042463234687032) (lf 1663147) (lf 1663147)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p31094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a47f04fe385360b227f0c6a90b7e16027efc4d909793f7643488449fb700b4187830d01393f66388871504ca0cd27ebc61d0b191d8643a876100a51e7e40981af0fb61e7a7d2cfa500a53f56421887d11151dd63ba88810f2e06ba7e9c26103ed3f4640c877f91021dfa436c88910da19f27dac1af1f6a1e0a7e7c50d14e13f361d084d49f9730dc3af4fc98a1a242a7e2c7111f8a3f1e7e38a8b0a5a2a627e3c52f0a6629e27e2c7130e223f0e5558fc194fe14e45464eef958a2aa42978a968ed73bbc3b54fbf806e00e41684fbd8d4a21be43e886f0cf91f1e44487c6903b21d440e4fbb8f2e3ee644087749f6f20747dac8750f353ece35d861d09861304295836f0e6a3c4c2c64fb1901a30de441876a983b037c0304b9d986e2e742c58c1c9f5f0ee437f4fad81c20182498c93100c13eae26a876380a61d8c40f4fa59f4a1d827d4c3a501fe135422a8fa7903a3e9643a880e9f4700d413e47a590ea1e927d0c95300c13e7e06b80609f3b3a3c19f4f9b84520bb27ccc62f04f13e5e07c810109453e5638785271d113e261768f8909dd3e4e238834f07153e4607a82d09eef1c4c28285030be63dda7c7c34f0692123a7c6c0e103653e2e14f8f149f131f643f2882e9f0f1c4436486310e7d3a8638786af1d413e1606f81b2902b21f440a4e7b88da39ea404c83d10113e0e10e80e300c13e063f287d8909b21a44264f7f8c4e02547bec28104a93dee1c4859a9127224c3e7872f8e121cbc33a82e89ef33b3c4424f778d121d0a76ac70d061e04147ba82eb0bc23b527bac30f1d251efe2b187be9ee71aec30e872c9ee303540594f6f8bee1a442834f6d86e616327b5c21d05c13da625b82d09ecf115c21e4e9b8e2a17b474d4f6585020d0a7b1c3c708013d861db80609ebf0f2c23685170a0d3d7638a8e8506063a1c14f8f189eb70c1c38a85270c223a223c5c8810f153d663b180529d0b1c542ff8233046a3a127abc5950b991d6e3ad87b49eab184c32d486190c2178a7a9c62b0e793d4631782749e9f1b2c39e4f4d8e0e1af43984f178e2a1a5414f8f170a11221e38a85030d2a0c123a9c753110d3d2e14d8f009e131c2c1e186091e113d263ad88850e353d1e11786009e8b3c543004f43815e10fa7a0c1111e69209644a88248e671c243994f3f87123a0279ec6230e653cee1a18f39910e22243ef4ed78e0e224c44b875b0ea622144138ed69e6f0444788c3230e2a3c4277ec71505363bf279ac71505360c8c17f4f3388de008a798c71506561d0a797c21f05213cb636980f305a1131636982d0897f131434484be9e570f4c1e780229e533bfc793c7090d76187439745918ac61642792c56b0c660e2436785a29e471d1439f4f21865e1cfa78fc215041e160a78ec56b0ade07da42dc75b10b6178a416c5e3110a225442d47578eae20b238cc6090a1a14cc3848ecd0e3222143ad882511263aea766c533078a188c38486670cd61cb476684e69e3722244134f1987ae3c5e1ea80229e2b0f341e480229d9b3b344134f1390962262788c29b06093c3e2b6856f00453c3635e85390e591ffe43487fe9e1711ac2614f09912e1d4c41388930eb6221428687190cd6139a783c7090e5d3bee14d8715064608bc77d4f058ad21ab430a85829e07024c21e4f018da603cc1654eff9dee224a3e0c695098d1d663ac87c08eab1c243aa484b90fa212a42ec85d0bc51efe1b985908eab089c18a873511361d543df828104a53bf619182fc8e5b1c2439648518fe6214277dc11106093be64128ef7912a221277ac8690f7d3bce3df886911351d8e43387629de30d241c643f380e60fcc0484eeb841e3baa777c8830f310436238850282170434005810a9ddb1b4c07a4e818da23a02253c4a7095a1a5a775c1b903ad3ba601d834d078e0e2a218c431069a0e2a773c1bf046d3b8e7718ee507220e3c213834908013b961d583ad08013b8e2188e7e9dc300e410980609dbf0f2c3004edd80760ec403047a391061e8a3f9c8810fe53b6e3838ed909d60bac412866d0eb622143904ed98e0e1f3c3eb875b0eae22144168ed789d213ac33585d30e4105c618c809502e13b5633d84ec9da70eec03048019002178c3ab88629da318ec2214ecf912a1f3a766c753112d3b2e07981a69d073a0c2844ec99c06314c1f28e069d8f1c2418d862504561ccc75482ec8af3158435286070af13b162b485809d871e0c43a87789d83072c6ce4ebf8da61a5a75ec7130796141a75dc7090c460f14396867309cd1f8e3ac87e29d730ed437f4eb7820a0bc275ac71f0baa0ba2759c71308e2150c1e885009d631c4c238854307a21422757c56906d6161a756c6a30c161c6a755c71505360bf2752c7091d551f463848ea50eb6221474f87d10ea6225c755c7310e66199c2e7871a9d3f0bac3368e9e9d53225c753c8890fa13a9638487cf11260bac33a87309d470a541744ea18a4e1c8a2bcc1cb0af13a7e17685d50e353a763848825104e1d6c3a98885112e1c642e7872c9d370a6c1814e998bc6225c42ec88910b93a5e34d86090e353a5634f82d70dbd3a4e385810505d93a461408625062a0cfc3978e8f8fba3a3644a88929d17182c38f4e898d5e1ca2743c5070d2a0c0a742c5071d0711d40114e818ad618d40fa85a29cff0d341c94e7d8d9a1d0a73dc5190a01) (ReplayFast.packedGroup 6 0x123a832c74f0eed418e077877f0ea1418603a80b2a0bf0f2c28b8500a0bb145c82dc46d0a01416630487209fe3185c7f850578d364156304850d209a414e77c8720a0a3035c05b504f8c6e3d3a826c4670a1a40b61e184e6a043085c0ee5007878a139a7f8c6b11fdf0dac7624fe981a601827ebc4710a013f4e11582f09f671b047d4c6370e793e6e4028f91902a12827c4c0d5016d39861138858887717cc21d4db99b72162c7304f6d86920e3a791c7091f653c860128fee9dc71c347c44eb58e0e3ad275dc03520993ade7df8f909d071c4c7414e9f8e0e3a7a748c7091d2116062b485809d4703347d44e8b8d7e3db23aac6250ea93a1e01d8ee2912b1c5474348898a663aea441c70d1d6d163e2b1858e91031c24816487d8e26408243dc711200d21d63888f2090e71c547f848718e1a3a8a435c5631fad21a63888fe890cf00e47e94865843a3072274c70909d121863868f9a90bf1c1c74548558e223c8a176c70d05d915d62b085748b1b158c2c641cf804e073a0e8c02703a1073601381cc86bb00a41ae435980520d621abc02906ad0d6e014835a810f00940434089804a0222041c0250105021601280848117009404540ef805e03ba076c02f01d903c601780f081d700bc0754097805a025a04dc02d013502660168098813f00b404f409d805a02720f1c03103c5079601881e483c300c40f041e9806207a20f3c03103cd0dde019837686f300cc1bc437580660dd21bdc03306f51cc6384873090832224420483d912a217a00bc867002d1fb643387ec8f5f219c3d7476f90ce1dba3bdc8670ef5204643388108ff3219c3fc47f790ea21523f5c8750fd51eb643a87ac8f0721d43c147e590ea1fda3e6c7e50f991eee3f287ba902f20f440b4795907a1e5242cc86910c1210e43e887a8f9321f43e4483790fa210a3edc7db106d1fc63ed87f090af1f6c42c48238fb6208a409c7db10251ff63ed87fc907720ec42b47b190761ec23d3c83b0f4d1d3e441874e9063220c41847e991061fa23c6c8830f191d36440874c9073220441c47a991021ea233ec8730cf9218e438867c90bf21ac33e45e390ca178a3b3c8630bc51d9642f85e280a71d9c029475f8eca014a3aec75f00a51d463ae8052802f1d4400b474f8e9e005a413c537063a0414175867b0e120bb42f086750bb61cd444b8889104e13ba79ec7091e790ba638682e885e31c3417842eb8e1a0baa177c70d05dd1c8638387208e3f1c1c38f4e978e0e3a5a39ac7090e6913ae38584ea89df1c2c27744e78e16139a276c70b09d915de2b08576a07b00ec81e5039806a40e2812c56d2049404e38890129fdb1c447f64f71806a3dc27f5c56b1fd5408e22b9022a033184c80c4f9380763e4a7a9c7111ea53d3e3888f4e9ddb00dc7764e898e1e3a2278fc5691e3d3bc601d8ef09e1b188c786410d8e260432218c03b086107de01c81f6871f00ec1c7439380760e4a1c6c03b07190e2e01d838a872300ec1c84e7f807639fa3a0c7110e811cfe388873e8e7b1c4439e47438e221d0a73ec7111cf9141638985048a071c4c28143058e2a0c12284c7130a11140638985008a0f1c4c2834e7b8e2639ea393c70f0e4d070e2b781c286a715b41a940b5806a02d205cc0350171168e2b585a281eb00dc07a40b7806a02da058c035016102ce01a80b28b0715a42c145858ad216122d0c56b0b41167e2b5859e8b3b15ac2ce459b8ad6166a17ec71505f90bfe38a82fe86031c5418043038e2a0c0a756c7071d59161e2b485868e531c3c39447258e1e1c92391c70f0e4540fe01a903e95631c1c5584f5f8e263d7a7f0c60f1fc13dbe3898f6e9e3b00e478e474d8e9a005a826c0b100ee412e03c8600a093378c6ee86d91b7d0d3e1c7856d069e1a5a823c5f9046a08cc34b847388e6008a822c5f90bee01fc78750439af641066f7833d1b9d163e30e858ea07f035c2129038a07b0d341c6503b8d021a1c37f503980f202ca81bc22f064209e2805c56b03ea402a81ac6a90b7e1bfa819c607039608f2818c29b06463cb2817caa90a6e2692558c70b0e122ac27bdc6c50c5a15ac2dd8f7aa05b188435d87349c03380419e8d8e9d732a2429c8a968b031aa475c8580a0571b1435584d90e0540a654485331551409e1e980ab00fd40961d783b506a5408e31683c7087d4086355846d0d2d407e16f8060a03b1b1c2e582df0e01406e02b801b03b1390e6638e43082238f269bcd3719f2057464a50198c5a115c3304ffb8d56136c37f47d98fb21f947fd4f498e0e3d22449c31b0c4a1f3e38388928eb71d6c3e750178d42180c38dc7070e3540562b5900aa0271b047f65011862e3ca2807c7cb0f7321a43dc500d86e6306238ec7070e393a8e1158ea2a01716ec3618feaa01318a432e5007864a3fb277bc6ab0e0113a6233852f09d1224e38d8ef7112540168028e0e900f21a440350058ae6380a801c52f0e59400627a811e9e933d243e74fff91221f8c19f4f298e0e3ca438d4ff783963fda7fec29505453fee44f8f269ff30a8c422c84510d21f2a7fbc6a50ac2181c14082270aee08f43dbc84310fa1eda7f2c2811fc93fd62fa86609fe73bd43ea4b9b83f62e6a7e5cfcb00a53fc612f826506093fbe0298fcb01153fb6315873e9fd718a42ce4fe98aa63d4a7f3cecf0fb93f9611382529fc3)) (q (ReplayFast.packedGroup 6 0x328c58e834f00be0ebc1d8907719ae47944a5ccdf199632842c2894aa3d70ec42e64f578d621aac4a5848d1995257610a8f5692971b642b9894a8fdb1fb440f48df8062328c0198cd10b2a07d466f86d912ba0c5446f51e9896a12ec34b51e79dda45928f2c1b903a9478e14f823305f947862c3821b1d89477e62d8d9f0472372a8eec6eb0dea1a5a8edc037006a069a8ecc11d1e2e047474183049e2f1a5478b4e838bfe08cc11a8e82a3af119c27751d5864a39f28d1d1a310ed474e1e58500a3a308640ee51cf8ef61e42332d0950e59198e33285e50cc53a2e2b18e8aa39b05a464744fd8d2a13c427e8e850609472e77c84eca3931c8477c9006a38f1b3487651c58a8a1d0a78bc50907ae3c5a8e1c4710979400e35e9002a3831b1c87651bf8a463a22876c71521d93abe3588eae8aef181c16b81cb0aed46f62a880f3097d46ee78385db05d146e616b8ffca36f16d4314865a9e9f18ac7a7486390b2218a88cd1191e0d21b616b829510da21e436e51b5843607728d9c3b706d946c61888229229946be2db8704a35b04148384fe79fce0cfa8d5c22905d146a61b58fe0a14b1a548c890a50605469e1e583d506d915de2bb86dd1083210443c45c79d1a3c1a2e2c6170802101c76280dd0b8e171403051a58d121c128d1ce8d0e59468608c8f5e9cf3162c73c519f8232467623890b2a337172c030519982ba45728cbc24f03c11bbe37e86ef056e16728cac63504e9102625880f4880710242f58402a32703343cf844ca3230a7c1198302a31f162c0f1457b800e02121fbc57b07ee0db28c6c5ed0bfe10128c5c0d31ec1462637e83bd0b9a161c37e91878c1e1732220c7fd0f1110ee21d8440a30b18c43a1518386ae1fc43b94e758d9a0cc43a04db99b7239d28c0c0eb22ff00440f0517d88da146c8bdc1130a0545e676791778fba0d028bac2b31b7d45ce1ce8760a2e31a8c38d47c18da603cc3e08f2ca2df1b4431a81f50b3945b61f883fd0c010b3e01c81eb00c10b1e167868b058d120e23b84830d2d45ae00f8090a27f034489f5169837a07628b3c2b9055e1a5a8b2c2bf0d2d1dc63d38770a2c716d41c65161801602123d0c7a90f414576032915c8eef30dc3bb515f88a21de28aec09922ba1dda3c7c0e5021203b43c1878ea2bb30dc042515b821245663c58768a2af01b406880b28e5f3a34767872ea2ab1f7c3ee8ea71d1a1cba8a9c6930d0e0b328a8c70d229e21643ea889b0e5d453e3388679229b3c1c8a5cea905d145261e8854b0a11451e10b81d8a28b08640eb51438d8e0b228a0c15101ee44d407287790f0603b289fc06d012144f623884c0a27714bc5514fd59faa15d289cc67505d144de07280ea9acb030405f8d64a26b01ac04c5133819a030c64544518f0603aa225c44b00961142898c6d10b4544be1d28c24a25b07ec7d2512b836e0792894cc171732162c6144fd981aa09947ec8ebaa24f1e9c3af51258ebe20ec2d95123843a0a42890c4730981447e35d8f271e2621aa88ec68b0d2a130212ac22b04a93db61d58f6ca2371aec793884f2233210c44c41cd836e073288bc09900d62c7a88ac26501aa0a42252c36f0949444e38a829b1d7d440614d91009fd33fa413c511181a602da887c63303e6168a886c6250e69442e0ae8c90a2131f24152510785360b2a882c2071eb1440e34d871ca2030c841178304a1fb3d6487e50ff8d6a1cc287ec81f09a1411e82382fca1b30a6c19090d8a1f707d41684087819211547d88086a1f3182438f50f78626089c86450d9845e436483950f5913a223c39987310b9e199c39050f384563dd2878c6cd064a1cfa877c5f5060943b614d8696a1d718cc36783890b3543a60e586a50aed439618f90e4a1cf19d439a50e58c4a1cca43ac6cd0c7221d2871c6b710dd43860f78f1491070c641158882a1bf072c15150cf864a0a6c36690cf0e7d437631c83290e85436e1e28627084143660998304a1af3cac30050d58eb2178a869d0470605428e31990a2a1a31a8c3058720a19f17d4182813305f943360368022a1973b5c3984e618c4e3982864c0950c4e0952863c83d110943161e280950c4e107a861c5a50b05430602e81b2a17f178427750bd9df213aa85dc35f091d42e629f83171e793d7608c8f5ca16f18ec30050b590861f4a859c3cb0a3e141a7d2cfa5089d42c616b82a4a15f1d5c44e8730a15b180c3508720a15714a439450a980ee02e2853c233214b08d479950a3871210e282ec3cb20b93a763518e9ca1431b24318873ca13f182c38d4e9d9d3a139c2e985d90e423bfc396509d862e1cc284dce8d09ce1764396509989921b6a84bc46d091d425677f871aa12706f40ea509181ae09e2847c2952115419e1a4838a9fdf419c7f7908d877a1372845c71b21133de4175508788d6123a050c231014209e26c2cd891b0a104464d50859e36139a841c3570fe2014a840c6150d5a1c8a83fc69d0ae941f675d843ca0f7149420045818b8a16021b3c61706ce3b1283cc075016141de35584db0e0541d63a98878909f1a742d386dc90931aac37f4817878a119c424884f1e36202440b84ef084205742525073845e0bf2829d05309d541c614a82eaa0df01d405c4fef8c2e3fba700ce011bc141b63f48356a0d70f44236851b0a0141a610681ff0b1d419e236851706d6) (ReplayFast.packedGroup 6 0x3b4e10f8ed280fb01f403d86008b271ac497644298b2610a41c6531f853a008a98ec40b07194c6e0388090a63310b498bc0d708c54c5631683c72627184c3005311852a499c90982a487df18241e1850d07dd1fb63f68356a61f1b2c7f64f538e8e3d4a986c2d7202e41d4427530b822a3c3a984c613078e408c983c25f01aa3aea540c3c107dd26762b6856b0d221a1c25e8999875a0e324c8ca8113322644296899c95032a0453e8535151d2a0629d85311501457e93780e522bd4c167dc877f01324c0e00580ea84f7017426e427384f617d4139466f8ce219bc2f1494b8c2a252a980c89f0e654bfe14d9072a5fb034c83052fb88e2151428052f98c52166a97bc50702f614027ebc5471fad4bd62a68740a5430e7c1a3840f25414bce77692570d2d4bc625b80f4a5234a342079290a5df30dc96152ed8c1e160a975c05b03654ba61f392e780ca4b9a757c6171d5d079e12781e6a5cf02f404252e5836e0782971c029073e3d62970c347072e0d5a96fc0bf25754b761dc80608ed71dac04252db875e0182939c06b24e546661f39198a5b3058c9395201832e480296bc6d909a94b567ac879d035d079e2c581e6a5a71de404c518387ca460c96252d188c20db2967c57106b54b36077844106f14b2e2bf85cc8fdb1fb426752c9830a06ca963c3f908c54b1606483e501094b0e0338084a5830f8c3fa52bf8d96153c9345291901e20343f28c3725220e641ba52bd89c2266a95dc0f702923ed407652b98442018295bc51b256b11b428352b381a606ca958c0bd07ca10548ae52af82ea03d2956c065017a0262955c14703654aa62df92a78c1e1972952c2bd05861a5a809c74720254a8e1d7838aa54312741ba529f832a03d294ec2b505561a5a94dc21b1db94a4e61b87e925254a662368502a52f22ec030529588f2121c8b3529387d60d5c948c00f010945ce0199172a51f0064030528d8732103c226528b831a497a944c01300160fac8c18084a50f0fac042528587720384231528386960db2940c033068e420a93fc2210b9949f65348aa30a1a2ada93dc155241d01ce1a48f6d071618cc2ce407180e201cc30052798afe0db293bc41502b2026293ac24f012d479610791e4a4e7104404c527182ba092404b526f82ba44d2936c3470b160dda935c18f20f11c9e35787268f2311ac2634425884a10bc300476f8f1e042402387910ede02123fac397068e0dd41ab87e90fe949a631b8742a4cf0c3443852658d361c6a86ec54f21b9413e18882290e5d09a62a7904e84bf097c1348600a4c7063407a4771893203b2121c0dd07e201cc04841cd81121dc40e6423b847617541214fb7835e3edc26752618afa3baa92fc4af01e94976018839d0b161d7c92dc7b103c9441601380fb005e0ea4882525981ee03940a48fb501d5495e25980f4a4ab0e441c9805d003e02d2929c4350715430686084dca4a307ec0db81d0a49f088410c8582a49b10d483040058ff23d640028374a497118c924c613080d491e03b825f016949161d5843520cd3b4e0718ed2a48701ac04b524186722f5291fc499167148f619d8ba2a4772e8c19e8bc0a47301d47875141817e450291bc0370072454a91ac0bf162948ce4a48f2712a548be3438693030605f4168522ba45630441cf8c24973748bc5cd8b888163034403680b0a46303140338082a28f15a42b79146a45f081c1008b74a45b00a40138b7ea4570e9c1d18c0aa453102c8b25227818a0334577522580da02d28fec3af23f9486606280672431488e42c87d505dd488602d82e0a43f017c1704fd181da3f44267521d817a3d6290dc0c500ce052490cc0830ed71dac0d7521784420b8290ac5690ade4512909cecf0f8948462b98b64a41f03dc076520d806600bc598520b8d0e1a442b5856d09861304213838ca41330d45e8cc2b0db22f42052c0a5087d481e34386930ad615bc0fb832f059548162b4856f2407086c0ec5201885a455a8fdd1fb16ad47fe41d875ea3fb15ac2b684ab071d47ee2c58b66a3f3037433051f787ea47d61d9836ca3e71a1c349856b0ade0b2c166832d03ed47c61dc84dca3df05f416551ed979e0cf45da4bc396f215cc5e151eb96da2f2c19e8bb0a2cb03742315077815a3c3a7d7c6870d020eec7d7500d8a72263a7e0c53f14f1257634385ef0bee1a442b58037006a00ec49c84c70886248c4ae89189eaf1cac7e38fc099bf2dcc5e8833d1771306660c8c2709322cda65ac06f1e1d257629c900c92971ab439448df822e008a3b1c6370aaa39f2377c52f148916661d8895c890700bc2418c7a8b2f1d8c2674483806600c46688ca31eae16542cb859919be120c37f86ef0e01120e58d8b1d0062328c0198cd11eae166466f85951296237c66b82bf03da120c8f2858491bf00c465182b7196a3d5c1608cc91f0e237a4a5c03119460adc65a8b1b163a00cc6688f570b32337c2ca8eeb20ee335c4a5847d22c941de0188ca316362c740198cd11eae166466f82bf08f21a5a66fc03319a200c46518f570b2a337c35882b71dd632d48f68ca09eaf00c4651803319a200dc58e8b1b058a0afc15b8cb520ee12c48f4902b19ae1ac477591eb19423d5c66f5077996a00c4651803319a241dc35586b11dd632848f58cdf23db3d5c2438cd6a3d708548f55077806633447b68cb50062))) (q (q (ReplayFast.packedGroup 6 0x453aa1ac5df0cfa21bc7c0914f913246ea2efc5df229d50ce2308ee0a847508c52d9431862a27baa15d42b286214fc29b8a7ea8632aac29a8a8aa85f188c4fb5351a6a221c2a16ccbf02b235eaa15c9a7133614cc4c74f478c5e3d1aa14c5331481509e305935ca84b04f4202542386220c34506542184220a42a0fc0bf24b150762b183c5276d506e38886391e8d50662a693fca82f15247d452f58d9a0cc497a54158aa61d02a09c2d72621504608c8e84a81f0cc4366873ea81b1b341988feca7331534195811d273146b618791aca81716d432f4f318d96154c798540982264d2aa03c30f05d950161e5851f21663dbca01c475278a1802a00c61308ae4e9a6beccc51a2e05446be53ff878a041418785351dc54ff61988e7ca7f7154c73e50c3838a1ab486153f98c6e47529fbc55524d14fd6140935295030c1c97f459b8c62166a400c80115010cce36586390aa60cca9f9c6cb09794fc631c833386661d0a9f7c05500454fb6187830d12e94ebe305909f0502089c9d7888ca7d7158c30f83c510b14fa62da916ea1c7158c87153e78d0e0a6c1918f1102364f967df8f0ea7c7032c9f0c20b25a94f7e7678678a7bb17dc34b4431a6ce10c49b846798bbe19e417453db87a214129eccfb10109469634191a4a7af047478853d5864e0c029e9c6c30b354f46342868b0e094f3e3d681e4a79b189c42c53cb8b4a45ba9e4c0390076168a3d7c1e10f5e1e12658c09519613ec67d8844c837306e40fb476b80ce03143b553c78d6e1b72877c29b064a43bc8ea48298ac620a29bcc29d26f14f16118822d00454f0e1e88f42a7830cb487d53bf84560bb200bc0170f094ef60d180a300c14eee2b1861f10b14ee62388696a76f187c42d53b5845208f480791b8a767479414e8f2c8b431b442d04aafa2de2aba9d8c4ed0bc317841764c4f86160cfa626cc4f07c631329d7c7b9047d3f9e7f39358905f177443748298d7e21ba178c70d105220bc4378f810bbe0bc29d6c1051dc5205e1b988171d154eae8ab8144a75318e41978e7c994f056465353a7878e10126fcc08f080531466fc83e518a14e962f5865e9dbf184c76f4cb3829632ca9d1c0db01214e863068858a73f323c67a816b1aed4e7664a8cf902d6362a9cdd39b1a260564639539b82aa054465e5399860a17d42ff87430d1214229cbc5e50be610029cac5b70d86167297fc32125fd4e4e01d838700453c0614d8f0120624e4610981f6a71f17cc284507d8bea17e42ff907ca32b07d48ca50fb8da243ea9c6c037006a0692443c8870bfe14127b8c2751ee209f278fcf1f03ed4a461f39290a717174c2765389a3aa17d479b4f179d063c5c18253878b0e47840ea538583de008a9c1c3170a7a3d327a1c63b1e854e06117832706094dfe18b85370e614df618b85370e65421680184670a5e421444b537b83ea1b448b782c90b4a0b4c36e50d58c4e0a0411390d4a6f308b40f781c2886345bc74083b11f2610c42835377a02e22147678e8d0d42180c84582ed0cea176c7835375a6e2237c282937387ae008a9b8c47507aa140285ec3c30a1a42f485650d5878a435486452238456188491148558c22215433f8724a4471c34911536f83964d649b6d21323714dae140822720654d3644285db26994da629b81050e661cc42ed85d90ce63b8a9b3ce8122de4d961d8838aa6c73ab477f90e4a6c3046414d8302a0a70f0c2869052a6bf1eec448535da12a3c1a9add1711ef221c29acc2952355466e2e4919a8b8b1aa42e250d38e2a434a823c715208d3c8e2b18f229d331c2474c47ed87421fb27dbc0ff1f6d4a460649290a5030e5c94041cd83f6073292ec20124b9001601980048aef1a942bb5163875a458a40bc535102d0d3e01d834ea6570ea49955325817a4c928afc15d22bd4b7e07292dea577039495d41e78402079a96cc0c325b146660619198a5270314949527180d649c2377c6ef149546261109188a29f175c8a74fef8d623fba96bc3a925ad4c861d993209f5b00dc7d65273818649ca93bc0c324ed49b61d1926c80e70eac039477181f61dc290dc0f72435457605e915ca31708848c5518f8402463a427c6b7109d4b2e10d92caa67f10b499f533787624cda1fbc3bb07ed10a61d88428a4f30edc93c50dd8d964372926c19124993a2e30f8e8aa36f183c8db510f8da2443a6b2c0c31ac944ce0679132a0d31aec834458f8d76163a435c6bb10d521a6365886890cf084443348558c56215243dc6cd10f5491e06a9246890700b4241522581a248923b1c3310ec546163649184a37f18648df50678756419a778c3ab1de14d5e31d80af04f93a662b18e991e4d4d561928eaaa3731a7c8dc5353861a3f9c93350c58a6a43129a8cf8111221c727a9c6c11ea54d3e0d88060a69b3b3c17443678b820d9a9a5c3cb0a3e14129a4c53309d54d1e2e785d522993da674081f51ed14d1610e8060a2d745ac1b648538fd2214a965c3b7259520d64088834a68711f42468696a6830624830533f832e414299ec02f01f61d8299dc2010ae606dc0e753398d52160a99bc59507194cd606b842d2667064483053318c5a197c997c5eb087d4cb631d843ca6570834994c1010ec14b5e08092d6801300a43f5876100120d5a993c0d520f14c961f5915ca647052c921532181ba0fe4030801d06d9) (ReplayFast.packedGroup 6 0x7d41168231293914762ff86bb15761af454a86750ce2199c18d862523561f547c0889f0e6614aca8d8a870a7e14cc7eb889313462a9c536851d158152a633d86730cd64d361889347a68e52a49a6871aaa83221438d553f863221d450444598da218cc9e481f5065a02bc9e18ed304e5029622c80a4aa7b3de4a6654d3878e534aa9dc31321a94e3e9c78742aa73169c7454fd388ce0414277479390c23de480b4171820a0f140b887931e363a9c277867b1fa554de84f8f391ec939862b08e60a9031c34a40553586160b22a99cdd70ae6364a97ec17725f921ae2d3886aaa630c449ae552f8c5a10e284dc825213539863038e6087070e0c21c552d9eaa500480c80db1e5d3926724815719b1427635a909caa570c4489c55298c4a0c54399510f844e2172851c3892146443c79550f58eae43d289cc7330e62176c89c552784564f32a92c5311529548e08990b29d8f14ac7635005a00a3662873c7090c460f0442c87d51136439c17455218c0e21629bbc31126ed547e77f9016aa3b505c55348178d7e205a826c53120995066a0c854d02264e3aa8dd0eb0ca6428a325c64b0c0154663098f46aa2f3be427755158d561c0a2c0c6a90c561b042c051ffa3fe16c2a89c3af071d54461e885490a01543e3628704aa1b0d8c98f550b8c3246fc09e8406a55304e42474f838e923b2a2c0c60f0b7e4aa42c0865b1f061c02a84c075023d541e29f8f3caa0b1044692550387764ae2a80ccdd02a234aaa7fc2d70d3e1b72a7ec6110e8a3a8273dc3d10a9639eaa7dc5551f6553e63638704a9ef11b4a7954f582263d7aa79c113229151c619894708e5b1ad439654898b4a43a2890c5252131160e3588582a0f7183c1e3836b08ae41ea765c6111d411f060df82cc870303cc36985510c7602bc1968ecb034a52243e081ef03d653c489091bd098201ec1c0869504f2219416554f180c20ebc1dc843a8f830cb42a887c11e5a4d5c1c18231263d5226057863b01c2037ca4454ef870210eaa76c46b09b21302a75c6c10e8546063c187ad230153a60328096a9cf1a9c39154e5867637c2a71c74b0cb950461e384570801225644a852128214f56117811127a93e2e30993810d263e2c7a354e18a6241527aac4570c5a3d5285bc22f216d401e233852d200d0fbe1d083a507dd537e0e285a51e0953767e880030b2d536e1e18858a9b3149c4a554cf8baa1c6a413c31d104d51d63039474a83b1c2ca0e4f478e2a3d1a9d9c32b27653b7e3898edea5b301ac96c5271818249c2a05c60f281552c635e94b08b231aec2c854158d9650529f3c5f927cd4f0e2a593c2a1d3181c87448558e8a21528c5c035231545160de9144912b1484183811906061a14a6788949ff3181c87481cb1ff1535e309865ca18716d47f848418c0e169c8748841109d1b863e488430546430c37054d58772118a2cdc6c90b35534e22b843884c30984a10503da5f63acc81e54d18eb60ba2768c0af1da120061e08800a99f17ac39454cd84560ba2844d0890e3952ce36794b2a8971abca2554cb8a42517aa64c3a90b2d512e293944aa98f0d241b654c58c5a10f2a61c6232929502e314940aa1331ac47f8836b0b4a426424750d78c5a435aa60c51b25313f4607d8fd0a97f17cc20354bd8e1a18941158858a97744fc9d183d3087d4da628d945e904f209c7549368a9733e0444f87d70eae119c29787350bb3176427754b789221e3aa5ac519253152ce1c484c6a963188c29c8734a95f02340878144961f025458754ad811a0f3420254ab812a14fc66350db812a436aa54d34726b9529e1e88500a94b08aca50d4a105d1528e7eb889aa9433de439054838c52520aa4fc9bd1d5a2862a4ed3930b4542ae30c90aaa93700dc01a819ca213442444554998ca61002a4bc11328c1520e3079482a90308aca404fd78e1a08a4a4a451d879614747eb549587824e829d9c54d23b1161e356858727664e1a3dbc7b72065524e07a82c6a923484c153548f8a56068aa46c74510f5453618d862504564532a45c471222552267a185ff04f1521e049827c91073b3c41f42f1820a1c3444182f10fa620bc277548582b232daa41c5b50cb9520631383c110b5501631787130c2650129e6c3c5279951fe366947d8e7e1d0431b85589f233e4444c41279d66049c7584ec58c1e3b12a3dc1ef05910d861b08352a6e74dc49b98500a3773a3476791baa8f307bc7b854778c4614fc39653b78ac64edaa3ac5a721d1164630e8590912708a43058892a8e714bc4ca50c7852a431c8b854718d9a515aa37c31926b5488e2b19222a8db1b4c23880f30a8e1302a35c5452751517e089945ea8d30c443e854679c5638d436c8deea8cb1ab42c1546187a25182a31c6110e8a1c8aa30c54b0a09517e2a3810ca8bb0b5c35a8e90a8b718348a854598a0204cc28454578c561d0aa2ac1191d61514e7548860a2a3188c1e09150a8a315349d4544f9d9e4d628e2c6cb2389513618a943ca1ef0a0487b544b8c221ca2765c32d1d9551260578272a88f14f454654458c124d6aa21c62d08ae197aa1ac709286951061838f4089d314bc85784e8a87f02bc811543d8c4a3c1aa1dcf271525500e7b794030a0d4dee196937aa8731b447f5500d823244027e0cfc10a7a40327e0cfc1132950be312942ea86f0a4c174514f8fa6)) (q (ReplayFast.packedGroup 6 0x72ca484f498f920a9a543c2e7154e146c22c82e7154e3fcc5438f4f141224ec4d18f4902062aec8a587d51dea3dfa8a5c253277e295a7bfc93b1346094c52b822b15763dfc4eb50ef8d761cd27f9d5110d1254727a7c87508b13d26516825314ae0b9c5538f49079629b4304893b13462aec22c887526b628227a4c2e7256a2a9a55dc25314ae0c74a9f8ac2952b3dbc38985030a0e0f441ea83d70abe4c7c3668696927728b41738aa712764bd4561493b85ce2a9c089825314ae1cac188845915821484a659461152a275c54387e1a6b23aa4a5842e784a6295c1738ac3062224ec54a87e10a5614dc29989a3150e11ac4eb8a2d26b23e0444f8f491e4e2aea7a4c0f329651f861298a5705ce2b0c18887e113ad24ee4eb825314ae0b9c56183110a5e1f8627288971d4e24ea291c22b21923fcc749451da6ce3a040108349270d0b9e1738ac10a46268c28e86758d5e518a291c2e715821d14a06451d85ce2b043a2851d0eae094c52b81051e9e148a173d0e105cd0cce046840685cf19d42858f49134611641998a6d04a6295c28e87570d9a0cc43b19457150e14ac2a983c5152a119c27790ef141221d430987e10e36222c44282e715764d9c8b7835f07925262173c4670e1a20a4173941ca1df11647a489a30ec62a1c1298a57061a1f8486ac70d0e36223444293df2a4d20b62b08603105a405a33acf491346116433a8a95215f154c86a4f4984a6295c28e8757020a3d2476a8f8111221c7438f866b27153d264eb850b04a6295c187810508b20ccc53682290c1621843c987d51f022ad43dc88911d5e1c6c0e2866b04824ffc0409401150d0bbe7a482ee8667143430483c30a3a1d5c1298a570666268c08284eb09da42bc335867b0616422a199c33321c31a8c51643338a1a18241298a570e42221476790e10cf6119c54a85530d960ccca2b8a0906165332870c50d078614743ab84e70a5619d454a90d58d960cc4a2b46758a3a1d5c8038674a12b268ca4b8a86980b15ac2b485cc974f094c52b831d283614fc29e8a871d662a5222cc4590fc3182c4eb44599586094c52b831115861f843118a870c3a2aec3128a0927d245bc79f8ab5152a1a8484a852f0a7a11623f0cac304a6295c3f087ce961f08a418887cf8f9e2c3c336914a961f3c1c33387ce9297268c187935913ad1f8611489d68ceb1d8c543451d913a223c4eb894b0cea2824516851d1d5a1f824a5c9d70fae094c52b894b1412499c516494b8fae094c52b887515860c4449dd359145911664d18459154d14761298a5706221474a0d8f271e0e2aec3118e8122de2a1c3298389152a14bc29e8aa72786268a33ac25314ae22743eb888f061a53343368675213e51343f0cac10b8f1d1456144e584a6295c188941a869b168c2ce834d26c90bd635885690d9a1c442f682311e661a5ca869386853f0a7c119830484a70bd488085c70646252c12983071581094e50482531586189438489d7044e171c17a90e112761c5c305874b1a9e3014a8d8a2d0a563ab48ec888d154e139442c42539276171c9d98aa70e160cac50489d70502089c8708a2d04a60b4c910876322462a1c5d3833f0fc24f34305948d1581094e2e3832b1412275c140822721c20a6c3b186cd150e0b2431381df04a61ef43a98ead28822b024a5c5c705ea3cd22e3c5c705ea0a6c4a58307060617b47ca494b958228b44eb860b05ea44045048281044e268c87086a31d5a22344488ef50fc6432419f8a8705a6252c5618625212a05647be494b85360c9436690ef0a9e03d416545c785ea440450490e113ae171ca468ac1145a1a8ca9b45c79586275c870834b1eb62b021a5c6251eca54dc3ee86670b8d0bd617a8119154d0bd61a58307158228b435189d70c16040c4a58ac32a8a04444d190af20a629b417a893b022a3c3c38590e10e2a18ac98a8a87270a41bc5048b0f21a94e1649d8f0f0e2a4c5442a93851ee142be85786cb2a4921561e495188697551449d81151e1e478c01188550696527242ac9d72a8a252c56188551582182c8708bd30222268c3858a09050243546e08a87264e4afc7c280f520e732dc6b781511a150d2e30791e31e8e41cc1a58685270d55164a583251585550e68a8151197d252e4a585370222268a4a5c94b2a37275c560860b21c228b43519095a12a506aa4ecab523c643844eb8a2d03b6072c6cc494ba1c2546c3da89d7060e040caa1894b156a28b49b5949caa8743842918757113a506aa8dce8d28373cf439987311ee62a1c31286bd1576282479f8a948bb33a3441284670a5e176480153b984722b62870d3b914124404081951b045e0c2c4eb871512760c1c08c8111022a28b45608aa713463c3c30586a3062e2b0c31c93a90a56414c53693150c263dc4870941a8f7f187c3df551ba772527697f8a08a773275c516893b0626268c18a8ac327662a9c3b18a87078a1c2c36693e705360c2c9dc8ac102220c148538ead21da22343588e6115694ee6189944113454d261e29348a15f14ac29a9269150d3d3e2958f4f2a493f5e85784ea9127189418a87348a47142c27583c30a4629b2337c7132771147628e86bd152a1aec55d8f3f150e188c31a916f0ad61cac11486750e9616d4188870f0c2246ac55a86011f02181c1df866e8a3b1aec55d86bd152a1acc2fa851d1412) (ReplayFast.packedGroup 6 0x4dc8fd85f90d2648dc0908303066a09bc51b51fba46e1a1c2f785f90d260b24166817f2732034c13b9465066947ce02e805b180947b65be8ba304722b92893c5ef0ad2179c2b586610cba0eec0708215233617325c3cbb1170e08e45794b9f973e2de411c8ae0989f08141048b7693c7278c2f785690bce15bc8a3920329c52e3e8f981f693c7278c2f785e7240a451c32f49e3959e2e3c4f14acf8d0e1a0438286530e05278e2d48acf0d0e1a044f187010cb247b2567cb7113c7195c4a7c65319bd16a62b594990b52253c56789e3157d2e3e1dc92370d0e1a4c0708061041e507416449e38d0216943438705171e0ee434386930ad215bc0eb8eeb00b60b2416689e3273247ea5c7c6870b4a1a0438283b90e02196434386930ad215ac77582cd13c62afc5c7833d1756162c5c64b8f971e162c5e24bd183d6088a5e1d30b22012b3e34385a529321a042d4894f0e0219649ee8acf13b62f0c0e58a3097872de45bb833d16a92b3e91b80e115974f7ca284a37826a41124a8c3f906d9253e9ee85a90d0e1a042d294990e0a1b542f785e70cbe219c4a889e3228e12142f785e70b4a197c91b856b0ade253c10881f713cf0a3c030494f9786169491588670d0e1a4c16489df129d278e2b5856d09620e3a4efc0df2731254634385a529321a042d484db0e09253e106922d242203f43d38031129e2e0c5c080cd0b1647fa4a7c573036e302c60480cd24b91e9e5ba8573172916a62d289e7158a15a44f18acb0d3615ac56485ab0b525264343869304fe277c84f88910fc61e9c1088a3705921b6462747a78ad2278ca4c8acb246e17e434987a72a360c2498583048f4f2b14a4c89e30ad22b2c2b58ac90b5216ac3d382912a360c8418447a78d0e1a4c1478f1d2a6a15ac2b48ac91422188413f869b12a2253c4ef82910c16427c11380bb2972223416e82d70f723bd43af823d1fca1e9c9284a3784fe15ac2b48ac90d6e1a6c4a8894f0d0e1a4c146821113be2844164860b213e4ebc11386210616223444595370f723bd442180c5047a3f9436f8e9524a20b7489349e3958a15a42b586032a1a54445679265111a1ee45e8828d13c6284c9b58a3697a315aca888acf0b4a5264a8692370bde179c3a5865b17a24b7607192dcaa3715a42b58a3705ae2f02a88c5a704a554362d289e78bce17bca7149e393ce169c4f154d18a1650647e752d18ad215b41d992d1203d52e62b4827f051e28444ef909f11221f8c19f830d062629749f389aaa9671a1c349856912a63efc185949d9ffe405aa4ccac505a64f7480b8a310d42276c44594918f9252360e582a8a90f427c9af936aa8cb4c2c18148678d0e1a4c2b5856f0596219c8a95211a4222d52a28c13502424112a0ed39905993f3e7e78aaa866717dc2f38332a83315bc2b694189773072c5c44b8b97162ee411c8af8a837085478e541991be3dbaa04c0d327bf1a1c34981b3030647ba9eec56915714f4e095813d20894f0e343869304ca098c16453bfa4762d7a8f9c5ef0bf20cb48f9817d04f14ece1608278a73305fc0d9538f84520a5419e833929a240ca9c5c2950d4a08a40e59033201e0a8a9c2cb870ae630327f4c5ef0bf23fa478e50818ad24e1251cc3bb180928de51c8a330b4e28da239d08108e54e1623586b122254cbe06f91229f3f0ee47cf45919ee63c4c2c852f58c164992840d3e71efd40c62f2932e9eff11ac7bf4f4b88d61abc8894473a0620c8c7a582130da60a6c7df80f30222487c9109381060a11cc9a78235016a067275fd1090e4139be98f8ebe9ccf19fc34190809cc739b466c84111cc5397e66a841b1cbd33767378e670822337296dc8d7012a229a8e9c47123a546363658471210124ee1e8893aa2a301647a984dd22971b2c23590809ecf18b401d8035078e3d9a396c6230e5918c631886c92791452631685eb0846196a7a1c3af077210e2768cf430f263b42887c5bb27a53c06305910e88e703cc2a883231e220a7c11a8f0108e652ca84ac2270c160c5431287090a1a0f0c42f888d110a2164746867128793df61138f7ca10300dc01d84c6a0cb419404c50598da60a7434b4ff388da45227bfc6ab22253d3e08e93990d161a549c74f1784be3aea74cc6c710f92e9e1f3841522b92b0e07d878e95830cec7084abb80764b6a55ac0db01c64632553c1191e2d1d6e0ef94868bc30c449ac45dba4ce1d6c9b542578bc23b6a128c2570bb60942543c229063629b631287ce94af1af4a5c4a098c3a08a43068e9893af143482c49a38296331a4a5c46d0a36544249dc6370885163e7938f130b1d1efe2da94648f270eb41c744e5852a1a8ca5044598cda1c6a173c6bf0f7d094e1738aa71276147c2728ac108b20f2c97d825314ae252c75e810313ae3fbc55a8a090f25252e173846d154d24ee1738aa708da1394560825314ae29b43048a2d22e22214767845905ce2a9ca0c894a8b8f1c4c9ee850889cb28b450485c714da0b9c55385211276094c52b89d726b23e0444f8745158613945d3852b2812268a2e3ca090b8e18344eb4a0985ce2a9c1298a57061e0c4418689a31586514450445c793ae0b9c55385211276094c52b822926b23e0444f85c705ce2a9c1298a5722a22e9c84a493b85ce2a9c1298a571276268c55d8a871582148484089d7156a28b414a86a526b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2cb6049844507322bac2858b2d183204d4794c5f70ad2179c2b6840506da0164a284c19967a04a40618ad900ca0f9c9ec4b2d81262cb42b6856907b60db402c93d328a22d7a596c399018611344058fb925b2030c035844d10163ee44068c37010a49bc60c8b5f15ca2cb45ea80d92731306609e813715b1304e30186a11e51304639f8556981f3d5c57a49518ad215b41d9895098130c6c1814bdb86061a1c348856b1de2131c7ab4b9598322e5424a849716612e5660b849d16692dfe3bb808296cb126495d4b478eda20742674aeb95d65072597c6870d222c4601b803b09852bae5758039172a015c02c8c1316fe47f4604856b127213642c58c0518212bae5758bdb16c92bae6098b7f095e2cbc24893df168e2c445758c0b818a4aea588cc1316fe12bc59780f70922303c9dc8f0f27be2d1c07280ed0f0a1dec19984d723fa30240368b1124e645049148c0a98272dfc343869327ca03d483b82d122a6481c609855aa2a72dfca0e91fd181241dc5ca868127ca03d48a992150ad64624608858b165e00d402a88b5162205440d98b64a8cb2a94535850d157941de9f28b7f0072481c83b941da7724fbe3488681091d481e9dc9418a0ef47f401c80f50d0e17bc2fb855b0ab2481c10982b11e3a1cfc37d91f120ee10f2903c6870d261a0416592070e72017c10a870109b94f965bf85f70bf24f9401b9263032e3c3ca0e807ea7cb2cbc9f293ef168d4f965bf86870d26043c0c993e4a7df4fbc5edc13717b54fbe9f7941d827a2f6a9f7cb6515d6031492c4c0f829205445a393b31621303634386910aba155c0cb84c296ff17dc9dc8c0f181a4f7c5a384e10d2214042b4856f03b62dfc5518a270396273a9efc12b17b54f7607b81aea77305045ed53b3806a48e23c9c56b0ada1e4a9c0c21104c63c72990c7050db2094a986c23924d7019c063808284cb09949354c138e72304a97fc17d0365490606681aea45b00dc9169450a46f04848fc522d82fa3e128fcc037208947de0878f0e93bb1a9435189dca25f17bc2fc93b3283541d605f80cb160941b69208bc09473085451c4fa19f423fde0a4814b15f53e8e01a803904f9046e08d80390bde17e41938fa302371a4c08d4fa19642057457f4cdf8a4a118a61ac22929410fbe1f7859697872c9459c858b1661021e5f68b7d17462b945f283e70472021a5d4cba916cd2ee65dc83a9074e307a5dcd12f18512ed61ce839b18512ebe2b4856d23ed2ea65ab858b16e12e3660485731701046e9c0811b1e1d2e2e2fc869328c928de0c181b291071eec12045a9a1d2220c9ac430386063e0c2d485690ad6094c55f89db157228cc51849df877a277a519c6b70aed278e2f785e70cba198466f82211471277e10f8c048b5315ac9ee82530b4e2afa181c3030e9628dc2d48c348607278c4b0830313be17bc2f38a330df2466c06d91f894670c0c2d48a13827a2fe24f1c30313be16a45198a3717162e3450989e317f12e3602c845f29a204fc6174b8b85be17bc34885690bce1a0409f8b8b0cbe197499086fb091d2e2e169827f01b652cc80f4a3793be0c0c51982df0d2215a42b686810b921bf409f848f26420db450980db13c6466c76e80351ece24845f28be108222c2a519d2170bde179c170821d29c528562b4856b04422852509c5ef0bce197c37c866093c7036c09783092202448a181c30313c6284a50bcae517b60f945f24a15876e1732509c9df0b52485c1848bf893c716a44ef830306122fe437c8bfc8607277c2fc869313c60154910921513b64c2c1818a131716277c90a85a90ad21be45198b8904722ed2509c05501aa41124f5cfcf1589278e5e18a3713be0b4c2d485690ad6278c89189eb142a0a045098a10942b15a42b5856f176a2b7c110941b240617341d883b7077a00940628b8d16ee0e541dd8bab17522ebc01881fb175a0d1c07f875d07ca41b2509c607142e284c83a8a1493d7277c89185a90ad248547d088e3142227ac8cd8bb89f43277c16f85a90ad20a047fb8bb50b923e827fbc5a91fee0a0447a919b1769278e51b89df0b5217e434988d313c60c14159922d2336485a916caf71672486c5a94bc38d0e1a4c1908fbf178541d69329075109d3bf68808b9f82564bfa566cad916b208e45aa4a378bf21a4c51b8efd06062d7c08a81b30ade15b49f74a37826e277c2d48b71242e1be45b949e391a64c2a4efc5a913c6277c51b8b9e94771adc9864a33861244045198a3b159a3fdc50b4a3b9d5a1a8c44693af1fba43a45084a33946628ec4f586a1275d47fe77a8f7c973f4efc0a0813d13b647ac66f85f70ad2179c5cf91ff176a2ddc56f8653080a2eb41f38a750396287a8ffc33d27722d5258fcb1f15fa054459e4fe9842a07da51bc5a9146e3fa28fdc3bd180928de51b8308a24f084478e4a37946e219c91b85a90bf21a4c89383051e2247ec148911501b641128fdc6910ad215b4340805f043e050409e80f527a630bc57b84911f12102ca00836d1822123c1f584090fea306a893d237261528de095910093bf15ac2b78a3713be08440fb9127061204948805127946e16a47f4cbf9171f19545fe49df8d2628dc34382c913be219a51bd237026e28dc89391fa946f16a409b8bf90ad615bc3a591fb146e172c5c74a37826e47ec91b8a370366017402d8fe8946f) (ReplayFast.packedGroup 6 0x1fc8fb942b0aba308c6138c2d097a303c1f38ea2813f026c575808703521a4c01a808900ba131c04f82531e1e01b403a814510e6079a59fc03300622e5a439d1230e9221cc1844afd806a15b42b790cc813f026c575803501121b5490f409b95d62c1c57e809f01352c1e02f805701112bf62b4856f03b1026e0438b2d17922ee45758b3f16322c5c5838b01041a1b64013809b16822c2c0958afc813700cc015809b16252d067ac90fd0f3a12440d7814701ea3fda59fc087165a2f245dc802d17062d045e38b4d16a62cfc10680271eb2207c96b4bc79772021c5e48b2d17062d04016812b02522fe45e2820d1eb2207c96b8be8968300b45e38bcb179e2d045bc82070252009c3ae8ae1186e4ba25e4c0ff01fa2f225e2c027004a2b6a5c1c02d010e2bac2b5814b167a06bc12287970f3a3ee489a840b1de22ebc7ac8027170649cc5c04baf83f23c745cd4b3d82961dd49914b2d819a48d24e8cc29247e306a04fc03515d6022402f809f222a079e2f785e70cbd027e34385ef0d26179c16493810cbd02262b485e70ada022204dc5690bce15b41d5808986da52b4787408795d602240f3809b13a2502401a8485026e04d43438693242a2cb404f808700be4e0488a922d05a12cb606983b31dc22b1e91781b2810f15bc2b68bb90046018c0434a35830606143a149d18272022204dc1e70112026c090813528a2450458141e795d60224596865303cd02260f3809b15d62bfc2b4856d01120edc1b680350bee179c2b7848913a2433420249d18ca6022601a8bdb0766035c4e89345090a2dac2b58acb13a24e045d48bc516aa2dc434385690d022d6c38286d901122b1c0e58a3493a3254456c8b59018e2f145668b710ad62b2c5b3839d006615a42b683b306da0f6c5d78b6d01ae2d5410385f70d2212149d98b6b01122cf42838b5b00ce3c840428ee101f61db45ab8ba916421eb40db81e313a20914270933f16dd2f6e2f785e70cbe2da401a856f0ada2f6c0648c1097b72f149c080d5006a15bc2b68bdb1823433456c4bdb96ae00c42428b6b16e22da41d38b55040e009c5ed8f59103e304496b8b5a98232dc45aa8b57004e2f6c0db821d00c20eac92e8b6697b712145b5810116b6087403083ab17520d942b5848916da0f9c5354bc5a42a2d6c5b886870d0212149908b6a811315a42b683b306da0f6c4a88ad916d64ecc59e806701121db440e92d683cf026c0f38b72972b409c78741e795d612140f34acb88563bc20f3caeb03ce2cb4565918b16352b2e2b483b70d020384343856b0e06173402b8aca965b0edc04f41e783ce131a04fc5f70ad2179c2b6809f06d9131e2f385ef0cb5027e292809e83cf2bac0f384c694f705f407a44c7876615a42b6836d01c240ec2f785e70ad6115c32e8ef1163600d4263886524122cb49168b9514f52c0e2b5803500722c4c58c8b030b1624e2263c6870d2206cc0c2817d098d079e58d80d3006a17bc2058687036647dc0c2817d03ce1cf45ed8c3283cf146c7b7409f826a101204dcaeb0136079c04f4b2d8d0e17bc34881b3165a06040c390b3098630420f3caeb0126079c60c4b63984a104460d41e795d62544049923715d612142b4856d07660db41ed89510ad6102c77881e70eda4b9c5768af115aa0e6c24c812115ae0574592c0e51fa1079e57584850ad6102c77881e7172a1a4434384c30126248ca2841e78f0612142b58ef10d221a1c26183b312a22ebc04985ef0bee048428385570ab2061c809873f28a204dc3298057028e0b840f38ad715da3ca456a41e7805a009405e8be903ce2f149958c1a83cf02f4012881d01c200b404985ef0bf20e6c0f3933d16c62ca490a8ee116462c940db91270cae088413b8b2700c208e412488bca24f2c943d68bc303c9079e07085690ade07e4030803903ce41de0ec8b9a83cf01340fc839b0ad215ac2e686530daa134424c8b3a813f15ac2058ef116ce10445b485690ada0ecc1b683db12a22b64973876d103a254456c80bd004a0ecc2b4856f090a2dac1cd809f1642126499e80fb03f213440ec86d516aa30141038b70813f1eb456c80bd004a024c2b4856f03b6079c5aa8b710cae44bc5ac8b5704060924972409b8126026c04f8b6700764f4c5af409f95d615a42b6809f076625441b683db224e41dc576512792a203840499127228300ec822512780762cb68fb81b2813f2bac0498c188137024c5758b2d0136306404f85690ada0ecc1b683db20ef45740a38f8c813f254404f8adf024203044a88ad720ee2b540ae926f0ef21e0c7945077812647e23bec7b10ef9027e4a8809322822b5c0358f57013e011c83b8098813f25445d78af301c2027c122912715ba093c574939915ae3d5c0358ad522a62bd48c4c1871f09454e270849d0f1d45064a88baf06de1a1c2f785f70d223e3497b817502f605e42218af50e862f6a04fc95101262b5c7ab806b013e41de3bc87831e5247e456a4f5781c2058c0ae8ae927322b52794c0e50ee212145784b6387364ca204dc5690ada2da41d9895106da2b641ed802500ca02f4042876d0ed23ee404d824516c6506c5ab82490cae2d625b1cb7103ce12145b541e7873a1eb4016932b16b648545aa8207267a2c8415982b716c6079c5ab4b2d95d62cb4794848916d93ca65758093088a306609a81391e51)) (q (ReplayFast.packedGroup 6 0x19645638b1a941f0b3c063808b16b226a632c8b7290cf20642674851810e0d549f745b1875a482a167c2cf15da00ec56a808b15b2011c04383550d2215ac2b68681027204845798ad7091e47f41d78f0f15ea0e3c03184e102c252da167cad50096012405d808706aa17dc1678491093a126457a8af110ce2b4c06180c115de2b7c1dc91f10cae2c0436a8af709022b742c5924b081649b442885b0859f021c1a38ad5059e2bbc0618ad327662b5c07289a915ea103c0b08aca9353030c569886781162b6405d92c8859f022c56c8087068e2b54023804b13522b4c0608adf0cae2bdc0908ad701ca3d5c07687810fd2219c16982cf0ae60d6a4d4c08b15b2021c1a38ad501764ecc56b80e525562b2c2058139010e0d542fb86910bce1a042039285091d022e02580bb010e031405f8a15160e489c569865727022bdc56e8aeb15da0d1c2c5808b15aa4ecc56b80e5029226a41bc8441241d26a65758aed010e0d542fb849d09322bd4578842d07721204925408b818a2c1c05f8ad3006a48e40458b07018a285405f8ad327022b74913865715ee2bac576858b010e15a42b5914715b615cc5078195035a26a2507cad70d0e17bc2fc86930ad215ac5748305029a29544d4819701521d0c6048a0e960f2c1c57e8b2c962f06dc024925a961708440304b0180722c02565c04700962b2a583ca15017e2bf432c8b1a96034d144334aeb88562baa3d3c08706aa2e342c587a695d715ac2b6899895972b2c0764ae1868e0dd2567c04701d51ebe3d780ea95971e143fc8374942b41d457e8b40810f2bac242808693c70e747ac495183f215a42b7907684cb0354132494fa5de1d72439c0d52665021e5758489010d0c0e2f785f90ad615bc10981f71dc20ac40719090859f2b6c90a8ae081371264267408b806e3c3a044c3a5089a3e9c2674087810e2bac2b4856d01360edc1b683db240a022c4a88129011e2c1c0448c051dba00dc01a802b00721b545808b2d059e307c5c28c17162e2e641cc8027082244b2167cea3169630545b28b328117026c045920515d60edc2f385690ada0db42fb84050cae2ddc1678303126e23bc0e588ca859f2bac1db85e70ad215b41b685f7080a195c04381a9129d022e043809b15d60edc2f385690ada0db42fb8405011600dc1678303a5a22852167c65703522b3c050c65313c5022e575809b076e15a42b6836d240a179c2fb8405059e0284043865716822f141ed856b24162c047b6808b0ca630aa167c657189e080c0fe8b7928662dd2045d20d011608e459182cf1701022e9068f2101160e6c61b8b310f32486c0d78b4902a221ca050c08701362bac1db85e70ad215b41b685f7080a195c5a09205178a15ac5788adf15b603fc10180a124162b547b6802f15da0b3e1cd809e814300dc05093d315c902860438aeb0cae2b7c06b8f6104420cf4570409b810e2bac34386910d2615ac04d83b312a20c0c01b80a1059e02ec06580c500c22b4c56f8acb2702087416493c3253e4cfc25e42cf95d6026c4a883b3060602842b6856f006e008c031856906da0f6c043856b059e013407f8bc9162e2bc490a82b7159602145c28b9922521db40db93ce859f2bac04d895107660c0c050856d0ade00dc0118063283215a41b683db16160b3c9d991f716322c5c56980f5075202142488b46859f15b457580370ad20ecc1b683db0d22254404386870bde17e4349856b208a035c5658061166a07e45a980f5097a4cfc16782c9043a09d25a9c569028e2d4c7758bc525aa00cc5a4876b15d92d4e3438693059248545e28b3f25a92c2e01b8aeb12a21a1c348856b10e64114565929f097a10b499f832f181921ce9d9812b16150286575809b076615b42b78303006e008c031856906da0f6c4a88087035215ac04993d3295e076c07a8491014221cc59a84571de12ca6904825290e72f1405f802d10e64b9c3b687690ec23ee407f8bc905660adc6018b9902ae49d2050c0370bde07e45cd8baf00c20b0407180a090e72f1457b8af115b603fc5944303813615a42b7830303b6021c05f856b15d60ecc9058f6d166a2c049068951178a21cc57b8af115aa2bb456d84991653081c2cb487395d625445e28087017e15a42b683b306da0f6c2f7856f00ca4b9c3b687690ec23ee40fc8b9b175e00e4122802300c2025c07180a102a2313c1588b28860715ac575809b0766482c7b68951010e15a42b788732766076c1814873810e2bac4a883b30ad6482c7b68b3516a615a4439830320364112439c087018a00942b58aeb0766482c7b6920d0ad215b41b683db12a215bc01a80d70046018403181f910e52d4e5698af115aa2bb49d9849915ae2d360a48b249683032c0628ade90e72c044394b35976a305c1d48c1a960303fc07b8b3490e73d643ae879d186e06bc0428ad502922b5a181cbc5241a2c6458b8b0115a62bec58983a901fe081c062809f8932165a04dc5ef0bce197c57585f70ad2179c2b6809b013e0164a12836c813f026c04f93d28137026c2b58037007200ec49c8b2f22522f0c491849917c1026e2f38aeb013e026c2f7808900ba448c32d85f70bde2bac04483ab087a506404381a90bf2487c78786d50e8e0c0c65a8873065a09f415b819c90e750ac2ae8bf286070c0c2fb85ef15d602241d5843d2832021c34386910bf2) (ReplayFast.packedGroup 6 0x16f4a1c44bd843e08447f541f3a1d63c9410a81f307121b4431993c9214612f47958f9f08853da635281cb271e4e2c7fe833b289e1f120f0cd870efa0782128c093067e094416981df059a06541644f618e16536a7abc5bf0cb53ad61888f07112e3a9c3a9871d0cda3ad2789ce8b1e263c32791c46b1e453d3e06381fd1f9649aa7a4c6bf06e6187c29683c508ce3e6c20e409f81f6027a796cc5d04723682794c2e71e2652c2790c0f901d50f7638383dc960f0a545834f1d818a4f72780c7071e0120b6383882c8a470c642914171863205c276ec5292a15347e2fe8d1e80f701ec5e14ed58e2a42da733c6a31ff9398e01b93d2946f034c51b434d8be60d32720c56f20b102961e380a4902f187c40b4b998c722e62570c39715c12d061e98b4095db0c845764e3b83f64b92569c54515a5211e3a288469b0f02fc99148558ada215249dc32b1e9d15262a4893a9b0702f4a744d6d8a8a4632691c1eb04e50bc618c82f08b0f18542c34d1f8bda41f2669c70b2a7532d6316930899671c24a614c4f8d4a3fe218fc31f295530e63519350986b1c2c9e64c338da23da2616c029250130ae1de821f18392c5693b8fbb16e9001e1f280090eda0214003800f162930a69308595069d309e92b91e698470f945a54c1f9af60ce46f74c198ea63a9c14a91710baa0ba260bc6bd26992e6614e8331045a07bc5cc827c915717e41824735806a00ec455843b0e6a156c1e894c498231a9c3944c039a52336c0a88d8c910334a40ae8cda90b3052c63b4735982222ac7598947006a00ec5e3843b0a5622c4497890b0c5a10f439a850d12823a24183882712011cd660a8939078622c439a88db063e220444b8f1b08d613ac60188ef04a6040c4588055006a00dc02b81b305c234dc16b8cb28e6b305449c86bb0c3a158c1e18709122e0c2c39a88cb1136183442c82290642240260ac6cf279130467b388aa981f00ec01b86c509b23c2a604c5bf12a52f1e2f285eb087922ae455894692bb27c445b48ab915622c448c895d0abe11c460182530d6a51dc44c8843178e132474a88ee978f11c401d8037178d300e01d803709b21b142614bc981fe03f436f4bc78da6130a4aec8b10a7e2f1c4ae8bdb1791257629f8055003200d46078cd320ba242c1f38091187122ae2ae8947115622c4497891912ba0f145ed8bc918063cf444b8f1b1812303e01d803702a2303668f84111a45302649788b1003200d401b8c790292321c277811f08ca119c4918e672225300e01a803717c3055c0a98c7897b701540d94bc9807600d46c38c970822360a5e3c03b006a398a5e2c3b706d617325e1c23300452ee67aa9019043e115c31683c7204610e406a8edc976b3d5480c821f08ae184c1e394010802036c1aa80871e8e0a425d9c437086618025d8c19901e92ebe91081b2975b03fc0d74baba4ae459a5ccd3a90d9a065c1684b97a63e3cb25c6c5bd20112e1681f80b70166118c03b862f26252e0e24e92ba929f00944a74b81829203b259ec0bf16792dfe3bd87f90132003c1ba4b798406091c9724b77868e0e5c1ad4b7582b206ba5b5c2df22852d9ea3f855a96cb11ac3628fde96a71b4c25e84c301e615724c9ce3b198a104472045398a7214fc4c94b4b818a4b0a3dbc29503961a947a4888a8b531a9411487b71ff20cdc2d44b499692360419b8d6c96930cf4a724b4781f603b25a0c231015a01fa59ac7d71f021d5c44884ed0ba61c7a599c3210c5e08bc13a4b31904a3b3c76a4b2d80c24d1410f8700964f038c76993450e012c8e09b812b03392c8630785bf26712c6e01b8060962b00a41f2839f21052c1e35194a4960b1b341928fe285470a549339213054529b63519486941f0a6c16848838d4a437a423c6110c56197241fc607141d20de14a914c8e4b0c1c2f1c6110d4e1d2439243df863629b21eec6090ac2072c41b857907ba434444687b907be21621eec3dd07d6220c2f148378c1220fc423883710b61eec445824107c24342580c4c91d290f7e1ef824095ff18a48874a6d845629b257ecf9d0e6527c630889f095f708bc190919495e300bc8314aed845e0a6c79f81f50da24d5c75b4aeb8ac23ef2574c60920a52b7e0b2815d19f52b7664b816118d52b6e1f292e695ab34d48858cf695a71b2c89e4ac78c1630d250ac065017a2dfca744a0f8ac2216c3da903293e31d24a7347b78f6e43a23ecc7d926b1245e01c80350bfe17cc13e48ab915614dc29f8916915722ac29988ae93530eaca634793804a00b490e45b182c6490a167c317061e27c2024c479090e1a5a008c011011604d41678b6901860122167c08b002204d44d48011011604d45ac80c100932bf457f40118116021c1aa86910d020b3c0638a0f00224aa45ac4011941e0b3c05e808b010e0d54348868100224e049548afe80232b4c32b8a0f0b621e4c16780bd0116011c02580490176021c5638a1516d62d5c5d48b67068e12641bc92cd0ff6004492d4ac7859e02f404580bb0d0e1a4c5908ac715f516c634386910b62130a507ca0f15a70b3c06480c7175a02f458a938101162da405d86870d262b1e51b82d0941f02ec04383550bee0ee45078ac7250a14949254ac7810e2b1c16780c7017a2c145758bab164e102c2168bb3093a1fd41f5848117612b1e16780bd0176283c1dc8b01142b))) (q (q (ReplayFast.packedGroup 6 0x324a006c0c10019326664c8d3b02ba33f269bc90b12821434497473b8e761802178c46705e122064408d54965b036c5964cf988663c5a63fd21d18fe32240a88cee99e354cc6f14c7f8296052463d4c6f98fe33c40a5814918dd33c6645815d19e133ae06a8b2c990b48e46a0485999d6321442c8d3698e7054c0ab8c72992b33e40b48c94801b03e4006406f80de02423e0c237053a1f0297fc3cd00fd4bbe2f385f708014b9619b8d60a5b3179c2fb8406a17f3c5485f929e99d7321467552d780be1372877c21f21dd47f68fe90c68dcb0ebc1c846e38dc6199c3724ac98ac2158c56452d3844609d40ddc1bb03b52f4616391e517a14b461398279007217fc1168231253d2f468718bd100c1166e968859aa51f4a3c08f443d9e5610f2883c325220d4b462559184a59b487c26e52c9a43e03cc26e529f80463ccc1a9525b84320b828b4c615270d37f60ea916924b500261f580089b4f37f4102820d1b4d46064c4929f13352b568c08ad4a53f14344d240b5a7521b3494f80b4a58f057c69940b581a201b405a9156a53f1d8c0584c6d805e31b2940c15918d149de21f917988760f3c1c74ca9819632a265cc0cd19712b5656a917918fa05a46704c93992632a278ec14902a605546a64c93819e324a2bdc1551e390026004857b210700a43b0876d07d64a1c00790828af71db42bd525d837a076c92dc56f0d2d31b6018802d18d937f66ca82071bf9495e1f18a68961700e4585523f81a64bfa61ed2ad226a30f291ccd690292341a91bc49725bd48d603a818f023d48be03292769acb03346b250ef806a43ba611cd411892308c6eb5181a2f246040ab815318d148b68748de0a453378424b8d06a2a705848a9522789c2143a90ecd3d1936057467f4cd599aa0544692520781ee481a899c03501a201826b2c0bf19a932a66b29133195116de6df8d69067237521c6c3b7069226a42db838c9fab405c3508fd4a43718d49e4504b8462412c13b4c938182324a909c1912a11483e233918aa41b052c956520b8472274a904c239216928561258a14816b4fc405a409f805e027a4f1c03313c5481e0a88774a40b184ca0850cda19a28c28fcc3af096213728fbc029210547661cf83472305472e39c874a9b5b36b40fe8dbea31b1b3c261518b87864eb28c0cce91a6a05446415179a2f2058c0a6815f18d545e656a814b029231d2006c24900192b7e56e8adf0292053c63c4adda2f22b7c56e517998fa33840b58d38a28332b42088dd8a27b337420a840f19a1001e1cf8006a25f3cb46e743838c6e153c1c150bf86be008a65cc0bf19711166114860b08b20ba2749c105104a3b3c85f8e928b031d1c2c0512d81c2540a3e7c2290f9d44a611482951d5a221476782e911161f2444687b911060cdc8194a878c162a1a7cfc0351f3d449e0dd81d4a22b0e9459251138d0a1a5424750c78bee17bc21e4001805e4c1404c80010ea13e5e06e83b3258d3bae06b80352a0515fe2bf8eea838f440414d822f065e1b3431c82d104ea09f406a81c7268134be38390c6982f0a543518c1699c73e5c1a080f701fe128a56fc14b15bd31fe63f8d2f02a2338a887c4f50339005e00b80ea990b03a469b814902a23212869d0d3139d44364fc852f13fd442e0ce81a1015e155a877c0d500c143a685b89a7153214c455550e3806e00e416350df8072085403041bd837a076a869c52f13914336513852f144542de85b9447133542de29b9472908b220c4228578a16b15cc4e94fa38bda17947d14c458052009c0128c449f873f1c7e150a399da054464350918ae60e8c892507d84da40fc30050778b4a1ad4a7f50758b4a53fa831c63923a941668bc90709ee315348be4ed1852a0ba2576ce950dba0ea41058596953f1a5c2478355010d2a762a591d890970c9480945a99d2a42d4838458d852a16a2249c6b91096210c871858d09261b6a512c8850e3d27ee31a822f064207d48808aed1ee201d413e49cb802a07924d7cbc70cc1265e350905492f70e841ad49679da20cb42ff8f2b03de4d5a42dd3c912a91fb62da8ec48f5f14bc554463383ea18ca399c3111e0e3aa483846a789b2094a20cc6d30da23db2128c025018e3d6204dc0fb0736026a0f9c0ff0fd90726238854303e5071e95f93f701e9025e072815d021101a635e86bb00d211cc04b9441153d025e35d86bd00d211cc19187af05361acc33389cb213e223444288911dea3a343f18097220227ec312953705021ccc0d48251291d025e08880698d761a9c4d7897b220225cc31286bd0f5e19c4333870912ce025c305909f044e54dc14093af111a221442d80c500d21ee477a8e8d047a3f947be87330392071c0f284190f5a4b4a353c6bb12f61af44cb88b50d6a2a7414d86b30d4e0c1c869497b8d7a1aec4cb88b50d6a2a749858f7e8f5f1af435d87af08e60c5477d89fa8f5f1aec18a8efd12e5025e4bd8473144900360fe91810ef2025c005800d0f5d414e2579045830203d281dc15301e11dd605e87751b0518ce3199131070a02bc19693c504f9408e18d910ca0370eb42159316964f0ee459350098cf60baa250c4c909413ff630e90ee953b26b42398a9c9ff30c3486a4ff7a04602c4a004fe38786275c28691ca9fbf11ac0f94fcb81e63ef636994ec8373083c0dc4f9b81e23b0c95641ed83da) (ReplayFast.packedGroup 6 0x19962718755176a1d2c3328a8d10422aaa332c4e3176a1d5427187150e96227441089c90c161aac8d486d714462a442ab8a790d46072c3118d9f0cca47440de91b50d66469454f489d9562276c8d486d714622ae42ab8a8b1d5a072c1e2888d1b3e398481091e516662832410c6d507b62f0c26acd771c5203fc7518e230cb2194c6e58e310676082c1d48f4d09aa225c41087531076405c2d9475589c62a5c554875514de0f0c562852f0d7a119c4ec889d028a429489f8a2f17f61d2c1298e2b1af6352465f84cd28ba2cf25fdc6ab23812276081811109de26943ab889d26fd1f4635587d08eab138c5628a97155214bc55887550e962ed65da93f68eab2a5c233852f13b21d5454483c51e1a226c44b87b91e3613bc08181452322020478a951914160a0473093c504751d563098a970d7a18b41e38457240a3b543aa8a0a97871b5c2ab4755862a224c31287551136077c77a90151efa3db478148298ab64d0479a47d1a14a470236bc6130e2a115c9029315295a0d7c5e144e39dde138c5228a5b14b2286452594110d7a119c74e44e39aea138c55886d717f61f4454c8a3108ce0a54351871d111622144148ecf157e499c8058a0c8fa30c4470587d1219a43a461c832d22191f467058e2d0fa2156c0cc819b1a22507c65d4eef89c63bbc5228a5b14b2286468b94110d7a1a8c8d48a530c06199430e862514aa402c4f74eef9dde1b5e54b8aa9158a1af429786d69ddf2fec2868fdb1dde3f0c2708c65240a4ddc1b58df29fb728c44f591a9157244a44ed4eef9dde288c53191a9152244a44e44eef86221af466245d98bb222125fdd41b144d138e129874b1c56138c54b8a59145e2aa456286b908ce1a7c14a83112869138e3a582531c5e50242058d7b1dde38cc2ad941d1a92138c5228a5b14321ae416b8def1fb63312271c2530e962ac42718a2314621ae436bc3111989138e129869b17f60b5c14a941b1bde0a9427192170f8a38d436b883ca83b35ec0c98e11183e3f6e19d8f6b1b9d3bbe3a590cd1dde5044a0d84e11fb63522a0dca8d182e2aaa7edcfdb28231bbc52d4fdba1d203fc7ed8cbf23fa48d468a8e11092e0c4454c4fdb828e02fc5ba87971f724c147ed8d1503163842a04c74b28073f0c9fbc5571c654fc6a2990fea7df325c0b48cfaa7d7035ca6a4d038c82340a9b6d36d20e1355e2f585f30cc134c6a148a4a880b1014320860095df021c1f583e315dd34b619682c6970b035c5c24d179aae28f2681c64d0c0133966908d2d0b16340a640cce51902054469842ef8c160bba662c731112e3a9c3a98cc51a2e306422c89b89a2f28bc9ac89d8998b527c52c42ef84520bba63bcc7702a605446624c779a2e055c63b53e58c5a110a9efc3b926314f761de83b90cc54f6604383a3072e306a7f3c2d71fce4d6411c936ca79f33ac7cf8660a79b1874a9853019f024c02798c035007610ea73cc62b1e6136ee7328e791b754f261e18a0893cf0a344f3496d86220c544b653c5838a2c8455b53a58c5a4e9421c53c3a0321bdc9dec61328853b3618694cc91133b3438e8885104a3a344444ea99d52408a9cec2950d760c6c8118ea929994a0630189d29b1740e412f4777a5ce1ddc6c14ceb806a33aa693c2d712f1099e238945884bb0974133860099b34e746c58d2702a23362851c16519213b0e7618d8299df428c677815f02c631ea677cc8902d233ba851ccc91a3605746a74adf868e0e5c1bc4add95be2b74851815525014c5e9568caca2c31e5c3cc877f186e45840764b8181ca2e0272fd3171cbe540275ec4711d794ee698f82caa73f2b54216842b0f212dd605f8b74800f03240034b15819a2c5217ac22d05e94e6e9cd939e95bf040c56f53b38e164faa7eac6031fa9436e29a90daa07703dc81d4b8181ee2e0229cc5330a7144ae0fd912a86970c541a541718a6a05c28fec1892a1109ae03b826a84df063c1374ee7a3fa3b9a883c6cd220d4eb637e921687070f3c1c147bf8c221efa1b0c3c906c14e3e31694d29277153449d4f45a1c63d12370c6150dc14e2e07d94dca6a30cb49de494f818a253a581c03b16053afe3518ebe9c931c4ca014dd39baa35040b38de09b1705540ac8c769ac739246c54ca7994e374a167c313059d329e6538d62a68b17a42fd8406a277064c2db4b49831616de5a485b69dcf17dc2f7843e9cdb154421d409780d6025a72cc5ff03863caa728c55b0abe0f4495a4c67a1a6276a631cc631cda319c1f28e5884d709ac77349ed862a0c444f64df3952244ec55c4c6594e229942978a62989b31341f383eb1be5318e7288c6307c63192728c3e707d63942164d1e521260b229a0c1110232156a78ccf1925694cfe87690a71e21355e525850d14b134f66ab8d3d19fe05846c7507981ae41e26abcd570292053c6955339827a410a995ce7501e94ca620385ff03863c5289ec12b2085397e0ac815518f5337689e8e5f19b94c8e0979042a64303140424251873a094298bccff1b1e05ac64d5313a0fa3aea985c0c70192376a984c18f20dd355e67781551aad48e6aa18d7a84df09bc837521d817e031461d4fa1986e4a1a6c4ca0b13fe14344f94cd599aa362278bc3c7265932a66548de29a7747c467ec48508052c7e7d08b1e995336ac2c58dd89927121409e84028bcb1794a5f40c19952)) (q (ReplayFast.packedGroup 6 0x123a7d3c5951fd137266e483371bd539ae4fb89ff0a662832202c5c11fe108d63098715079a08d42024e5787ca0222718c4cf1f4e114a6cfce311b3e385c8ef90b4898319fc34184c09ca700bc9c54e4f9cae394c73583a31c9d395e1d28e56a7cf38246f286d91c1d395e1cf83a71cad394e1d083a91ca5135662084d51ac14f961d2859689a70e9426951799c52126468942418396181c12051778aae45e27b2c6b505ae0a5418891bb22ed3a3e7478f64a7b7015c17090e2a7af0c547b28e8f28794e9e04093a6a6030c6c98094cca7ab3a149eb53c587323e927abc60f1ead343e24a849d1a1d4dc60c09370a76300d401d93e4a723487c770537182fa10fa9a0c315287a3bcc7f2521b8ac618847b0438f80420e3a87dc60b21770a04113823c8eb7187c173c373100e2134210875b05cd3d9618a8f649d3f1aac79991c08db71a6c36d4a478d6a1af452346338da2486c31940e99d0203a487d4b35a9520c4459a8e9f1df242ea99fc72d1dfe440a772c6b528793b363ea8ecc9c373b941c84d0d9c3a386c24b8d0c8cf33b3c1868679290121b634f886ca60b1ac476250bba0124ec2252c61709493e2e0e28eaf15451a2e34587028bb31764756488f8eae223c87c411b82360c9ca8c89171f1511be23790ba894b0dac98240e981d21292982c6b1270d4bfe9c882d0a0470c8c14d93e720461b1c7df52e59c56345424b8e32a54f2c844e949678c66259a54fc687153d4a0680b871b0c16274a697c6a31a5d492635186a1145146be36186a9235d482e9f3933ea3ff08bc1484ea98d7a2912438c31b1d5221c28e7d017157117161b585c4a367405c52951a783460acc0cf4b07861a2c1a8d1cc1f1c2133866708d769157408c34988aaa32317ac2f9865aa2f33f0c71645c38b8637028a4cf2b253d439e8a494c4a14b389c7cc4d759a66058467a4cb9997235d46bf4ce19bda0cf46e54b519afa34d40b68ce0966f2d440a48b36a123052c8ae505b83fe08246d546518ca2097414850238d5647047edc29b214e0c1227ec4fd0a0d3f0610c82c6953f1a043498691153d3d761a492789e0708640ea4edf9dbe34640af8c789ddf1a0434387048b8740146cc920b18a517062e185c100c1191681f86510c8a4c1a76fc1631a31331676f8cc526613ba62f585f30cbd3b7e316843f266216ec8bc4e9d84624bfa6a6c6ab255132e66ba8cb89a33331c6a6815d1a313a268338ee92491096e22b862d254e47d20dfc1bf04b608da724c25d0669268e724814d134539266a68157190d35d66ba8f1d19da056c6744e278bda17d432f4d7d82c2059c67b4d6b9ade4b946b544f38e2613cc2a592470c012b065608dce9aeb05340a48d189abb025c8e7926e9a5710dc06a864f19f1340672681531a5533ee6638d1902a235fa662c3b1087532567e08a99134e14ec5454c779f7644d2228cc77192a35f2001c981134e26944b28a8712e1000698280010ea21de40018450997739cc69484991cc932e669c815f19f5327e22d845d00c1319664f8d0102a2357261cd1e5224e4d5a5fdc9a928163db2378c689091d1b9e37886e70d2d2f0e3059280976b1ad48d186dc961f1a7436e4ab1a36647d432f41f190a207c4410c6111d111e7e089850689ab08e46ac41f189aa3d740f843f38d56425a1c9c61d070b182c58741f183e21354089814502260e14a7a92b50e9617ac2f983d704864e8c330438595620fca0f8c1f1148a296c4c086bd0a7a0e120f8c1f109aa0e4c4b289a7134a182c5878623131e0f4482d439383e213543cf8bb513b64dc41c9810325310e4e54c830f10c21f5477a906b151614ec87b8a0d26ce0e4c4108abe976b2ed408193db028a455c07a939a976b41ac5e1479f861e07c426a8a97158a276429e8229176a2fc43179375045a3b7c537860d21ce41ac54441f18a5607c45228a5b13021af41c2c317198907c629584d503e20e144b289a7132a0c447a6889708b33a9c3a98458870b394418784d503e20e144ed8103022e21847c0889125ea094c363879f263e21f23cfca990d561e7c7c780f51ae633d424c8d708f3f1aac51890971ed20d8c55c43858abe18b41e8852b28d2040c0a2850701ea1a0c3cf94051c9244fc2f68ad518fe1d2c327864704ee0ac4a7c41f18a5627645da8ac5062226944ec855f0a563944081838510c23e0444f909d1ffa094c55e81f120290e16188810311be21847c0889f213a3ff41298abd070a2bfa5dac229158a0c4454b86bd134a0cd45058bb51ade1894811814b23fe226a5e1cfc128d12ed654b8a59158a269450586bd1d52501a599d19b0dfd1186230845f00c12ac612192b4913b473c04b43f38d56425c95a83f30bd617cc02e80db234e16fc32f48298c8220a23cfc33501622b52103c20721211d5623686659ca2140a271d16729f1135627184d50cca389c3aa85570c5a102c2ad81471c5e35d407f871526820514414913f1c4232e43cf47558eaa38b23cfc3a50f3e114a414c64d0fa3037498d47559e8243a226ac4e30eaa19944f584d521d231949ea850d0c1236245468a27062a189435e86a326b9135627184d5105238ca26ac6650eaa138c3a586d509aa2a344f589cf0fa204448c086d7a706225c3a98ead144d13564f5850d14c620a426a466589c61b5c332482186e6387236bc6d71f85) (q (ReplayFast.packedGroup 6 0x15cc07b80010816118c1ed8951185900060168a3f006e2ce401a8b1902a203dc01c803b27b2004401589510001018e0f3808706aa081c05081cd0606018c0f394190b4a0ccc043869107d62b64045856f0ada079c011941917464f4c095842d01562b5c57a814f25790736181806301422bbc34840a183ce0c0c03194190b4a04f4045c56f0ad2076c34081e70bce1ca4150927c80c70c0c043856f0ada02845b8808b0046018c5098af707d602143b987db005a15a42b5825314d229ac50d8a3b0a2902860168333039a277c05041cd86660c0c01680870ad215ac2b7856d0d1a2dc45b489df098e0ef42e390df073e0f8c5ac927f03f2086c5ab8b5b16aa00c401180630d262b645669083039a0b644e14693827a2d7a346c08706aa15ac2b7856d01161a349158c2507c6008c0318a1315ee460c9498347101a306c22683af26391a3601685690ad6277c1de927f0d1a2bbc01685690ad6094c5348a6b138228cc50d468d827a48ea181c1e70d261a34181813d17d91a360f3865918610c0e0f383330d1a30bc181921523d50c0e0f3808706aa4e14181469386661a3404381e7185e00b41aa85ef0ad2179c129865f228e3dac9c28bcb05ae28a2348c02d04a615a42b58a690b4e29aa346c1e7005a15a42b589df077a49fc8f545c7805a47ea2b9c0350076431c0f3808706aa4bbc0168a3f184a2c641f18b6312110cce3468a9f03cf12040f3802d147e00ec01b85690ad62cbc4918c0513a1079e34986810d220ccc343812d0b8e05040f385730902196432b802d0d0e17bc39e8b29043a327c3a88bf28ae704e409f857283cf04e435f813f0282079c90446bf827e15cc32986be8ae70ccc096814109022d7c99e85728d7f04fc2f381410ade15a4901802d025a17bc3308a3909022b92263c02d23e50cce35f83330cb24f72199c1390a4e0ccc0a0802d0d7e2e3c26391cb10a10cce19986bf8a4e04e42408141277e050409f86bf242a482235fc13f025a00b42b4856f24061afc51c8ae48d7f179c2f78661005a472c88b8b5e8ae72d145f9814f27890cce0168f6a83cf48549df402d810e0d542fb86910bce00b40f386bf066630442b9840717b64bdc69b8bec8ae704d401641e78ae61afc01681e701c20ee404383550bee17e4090813524962e547c641e7805a079c7c286bf010e0d549778333171617bc2b7856d17da514409a81850306008c57794eb015227b45ea41e78ae61c0437b81e68d7f04e401645738d0200b404383550d224aa2199c13700590c0e2b48b8713a50a860438b7d0ae62fe2103c3331e1d00b601686bf0606021c8a382a10dee1e9c36a80290ad615b426c95130e062d7c5e08b7d17f2022c07e820690a341b45af47a786061bec15047018bde179c33046bf86060a8401686fb277d0a865fe802d810e0d540a08b9302822c4c4f883030282214401691470ad615b426c95130e0604f437d86f70cb24f643808aef1436451c2b4856b121629a45358a6314de29949e990170d7e1c1c233938111161e9c5758bcf05422e22380c12b010e2db46108bcb1b4e2bcc5a780fd07ca253a016c8510606451c2b5856d09b2544c34386810e020ee432b80e308c62c9c67593d91616102c01b812b1736004458f8b03005a2dcc07b8b3a8e0305042f394e710a20c0c26c86870bde1a0450b870102563dbc26d8ceb1dce398c58f8c312302469ca078556942f0c0c0a08851027a0ef48778c3115de242c9e948518282021c1aa8b930282285c59f8749027a1d1c18184d910a204ac7b78ba31a6e04ac2fc8f0f27a6409c9ef918101ea43a459b8b6e97470ee404383550bee492c9f5805527a52cfe2f785e70cba05040438355167e2e4e09e92d8967f0c0c0a085e729ce21441dc86870bde1a042e593cf142e2cfc69b93d2967f05045894a1782820c0c50b86fb23d52c4e0958f6e942f050461848518bce17bc32f83030bde179c37b866086070c0c428470396264e0459f4303942e0c0c77786810d0e19543814a1782824efc181c68d153e04b43468a9f142e050409f921506061be45c94303942e04fc90a81410d0e1a0437f8faf0cae0c0c5724b938cb24822572c08700522fa45a2933d15ca2df45d18b93074208e40188f4e942f1a3454f814116be4e1c0a086d5010e0d545f48a171d462f929eec14117f948265d180870ad22b945be920917f148f602c805508c5445e91e8bd4933b156419585568ea326747e1402d805a021c01487511f72000488b4b5981162da40678b58a78b021c1aa8b5f142e2b943b58b44a70f04fc428533d96be03fc5f44b13806600b4589464b8186192a8c3d3dd09b9416e1d4933c980b094c49b85a7127128fe02c8057180927b64f689f5061a28fa75ec62b230d36b64d383111301192e20893c48c7f18fc3254cf3a0b636b2646c55d1d7a157a39dc71505f61cea640c60f270d31c66408c71191a05746794c718296052463852ffa5fe0b2a9fbc4231a054b1e9fb9405258e33d2a02c153029a339a9fbcd6f1a1605246a253b987f645928c3c663230e19829c5c21b1d8a076a8c6c62b0c5a15721c4c389231944661368bb28dbf1ad488c86dea3bf08044f14f99845e3e62818c6d327713fd606692e28f871eb43e14dd18bda3fd26d1c62d2062198262fcc5f1ba208e46d150b58df63daa7f4c4c31352) (ReplayFast.packedGroup 6 0x4fc0a0902b14ce1d1ca154a6798b635dc70b8d471c52383406283a114c305347db49c38daa1a9c5b2846b13861c4c388942b02822fd24e1c5f10d563e3c24783ab1de20db48d782b7272925be9b5900f11051f869a5851f19191b16362866e8c2f3b3c082830f20123a4a2c3cecf1d1a14cca95455384563fe4334866d186a3b3208ec11d27a9148e353841f86d6149484344078116094c7c185531462151c2a8808b15562a2c4a38253158a1a8c203850b1f9e023c23586a70d56421c55c8b531de2180c8058ff91419101e562825315562a2c4ed86a3052a0b8c305822921a22b1c44694232766402c55f408b8aa6107c203870f13b608a451882d70d5e11ac369869705261c349fa8a0d0a46022c55c45239082313c9e58abe81170cb42a9870f13b6149c357846b0da61a5c1498a310aa22a2c2a38aab078a251c2c3808f27d229c455f8ef10c1a158c30f86b716a61d94264808a883f101c2a385510a46051c35a841f144211a61888318883f1abc235870f0a561b4c34b82930e5a225c753841f062246ac4dc441f8a561cb444b8ea7083e17844e7441f878a124429583110e5a2264421889b100e188c35a82d71eca107c23444078a46154420386b50c2e2a2451082952699185e20385230a8e14ac30b4795a13228a230bc46b0f2a188c35a872d1136226444b88430ea6185c3f089d9157a08a42b18cb3224229ba3f0c72d112e1d4c44c88430d6a4cfc74b909f0a1642644e047958d9e188c396889b112e1d4c30b869d8d620d8230bc70d25022aa44ec8ab7078a08a42b09520880f154c34e43618b6a3fac8f292ec811f11ac358836b0c2e3fc48f09087077a0184255808f06c24d1420383cd13a11a765628a3105ae0a5459f89da8a471a6c34f8a2f0d3a1a7c33486990aa2154c295870f08d628845188a290c4639044dc84a51436528c39644698dbe2cdc36e441f817e033420f4371860e536205ccf5b147a286c05c8a631f0611a200bc371002d11a635e83190d7a270c2f087e11f02298444f87310a5614bc8358a6686330a548a787c904b31a7c85841739872479410b944881730c4418a8317147a0c1c7a08a8112dd01e68548079017105c629a83c50c4e0254879822b0632041429181710faa1f5c77180cb1dea201c3ca846904b2436c862817303fa0e6407b8af096a31b143558b4f88d61a5a5a2c4670a623a4a59fc6a322123ab259dcf870332428259cc77d1b0529d635e90030a5e119c7c84a47a796295250fc2d70dbd27d6082946884ef374413b49c58e6244e45234991877a46447a1443f8c5a10fa4c5ce4d1b02055468d45ef8c5a49da2b4c9f5143e29d49b589c4813f32e42b4809e8a7326442f789910a7214bc29b898a90c7187c4314b3787523eda03cc0790c011476319851c965f343468791788bdf14e42f74b29a0a209c45664b1fa0f2397a58cc0d720c12c4e1cd8fb69607041476d40018002446239dc0010e752be600093f68c7f000431f4235800208d257bc0011d3d1946000865095eb0004724464580021912579c0011a5513ce00084f28dcf000437347d180021f42577c0011a052bae00091dc90530004414425d80020972572c00126252b660008cf895af00048254acd800241f254fc001263529de0008c26947f00045d54a3980022eca51ac0011da928ce0008f44944b0004a8c4a1d80022e1250bc00122cd012600080489427000494a49ed80023a624efc001260d27460008e6e934700047a5466f800219ba4c6c00121ad25fe0008f4692a30004a45407d800201f2484c0012685221e000931490fb000465a4071800201c2212c0010849097e000825e90a3000494e47cf80024bca3d3c00123d11d4600091e68e7b0004876472980024702381c0011fb11c06000916c8dc3000475d46bf800221f2253c001094d180600086008d2f000434b469380023dfa348c5a505a6543a346c001238d196e2f685f50cb51a2e07a8ad48d0f183c32f468185ae25f22fcc6b705b616ac36e45f7a92a22322f7ca770a7a26322f3c6a30d4228722e3cb31144915ce7c4800101aa362a2b7c31112fd15b68b78a5489c70004271456b9aea053c0aa8ce6813f32e404f8b511e3a33a22b4c15b16a113f627e856902ce056c0b78c7c8ad313f44d18d3902c6325a27ec4fd0ad2428c69a4569829e056464144fd934635fa263c00125490d5e342868a86674e2c0ea4303874e115216cd0e320610a86312930084b718949a04207a1ce10ea0f3ce7f1c35075ea008e88839b040c76f40ab89fa221a050c25b0cc5027e0a78d7c81171a7c3704087876230a2031c39b013d00b61ca835680571ab48b440118c161f3a000c6810bce17dc043835503ce00040158011026e048409a87291ede101c69b402b8002079c2f3868100c6079c0008333010e0d542fb85f90ade15b401580e10772048409a80232496409c7c6402b8056000401686870bde179c32d865f1f0a514451a874a80c704dc394402b80020044043813500560fac577865315f100ae0f3808706aa17dc2f3802d0666000409a8407026e171c10d89df23da2702008c00103ce04dc5f64001805a021c1aa85690ad615bc0318057007200ec51f800117522dc44a481d724210006031802d0ad215ac602802d00c628fc01d80370022015401c805903ce021c6178b391836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45042078bc081430f6c6ec806f07f60ffc6ed8dd7173635a407e80cd03f230b2037c1f900b6017c0a38dbf1dc208641108dab1b26378c0db8b9b1ad22ea4050806f1bb616b46ec875d07b616141ff8dd719e20d1c1ac87ef0fce1ec43f9918f24da09142059225228116166548ddb019a364c0138dab00624b5407f8ddd090a121c67893970b0a167c559475d9bb6033411080a10432364c013805b00be3b846d5803103f204fc6ef92d501fe377424284871bae33c42c292568b5b36fc5cd8d6900de376c06682211752028410c8d93004e016c02f8ee11b5600c40fc81470b5a3d643ce92408b5b016c02b805f01ee03fc6838ddd203e47e2037cdbf04422ea40508b9b1ad208646c9802700b6017c7708dab006207e41d38dd719e201bc8b293b907b60ff4a6b8b8d0c5e489465680bf0b5a26640f3834509220d640f987e91bba1d7425880f71a0d16b66f18dd919520d1c2d6885306b101be6df8ba9074e2e6c6b4814700dd1d860948d4080df102c10c822119e2375c0508d93004e016c02f8ee11b5600c46f181f9203201bc5ab913f1a8232b489a87790fca1fdc3b0926d0b6603dc07f8dd90daa341c8fc8ddc874f3e5c3168a9e8143378c1d383a3073a376c6eb8dd91f2e0d240504ba99b7e2e6c6b48c49018a08646c9802700b6017c7708dab006208846f181f9028e2f2c6ee8ba907462eae2428dd69753051c0fc8dbf00b6017c7708dab006208646c98027173635a462480c517524b546b480f70566341a5d4cb9b1ad2312406282191b26009c02d805f1dc236ac0db80310442378c0fc81471baa2ea46568bb31a0e065c0c48d4100ce2f2c6ee8bcf090a375c5d5876d0ed21e943c5933b225e05046ef928917452f3e1d383a3073a376c6eb8dd908560d2425892a2979703fc1d492d49767051c0fc805b00be3b8411082191b2636ac0db8b9b1ad231246ea8ba9195a03146f180f717663774882878501e244dc5e4c4971a822f060c88de0976703dc62480c50442378c02d805f1dc236ac10c81f91b26009c01884851bae0e8c7ac875d0f0a1e8c89b933b1a8204ac8974bab9892019c0629231250e44bc0a08dde975303146d5806524ea1de43d69196974735046f08dd309c204225cdc1371b9d2e5605f8c7716e92e4e1ed913e971f093c6d58b8b856e16da5c4c3bb21bd2e1e25481ae93c708344f14b57818a02fc5ab4b8582822b025bec4891bad0e2e02f81f907160d148fb4b5798922b0e89f8cac8e03048c6244271827a2b02136c1a1033e489413682710e01200e985806709670f9c8ad8084885313840338ac287c30e6c24c8fb68757109c833409b9bbe312407f84a9018a06bc3cc84291bae1e6c40e87971f7214ac5dd8bb707563504578876b2432376c1ed83ed07c20ecc98c8cad167a4834313822710ba200c20e839b01363edc5ab8d06875704ac1d584b31a0d10a61d09292875703fc2548c49018a06bc3cd881d013637643cb8fb907560d24214849120ce494c2059316885303fc2548c49018a06bc3cd881d013637643cc8c370f2e1dfc7db9161168e0ea41ed800b1bc63d7421443f7831a377407f84a91bc20fdc6838497132a12fc0958129189203142bd8fb70f2e1e648b083a907421dfc61b83db1bc6375c93d8f5d001610a6897808287ef12a46ee818d11622ef409480f5189212440628fb707520e941d0839b1bc6376c6eb8dd9069212d421483f700fa12344e8418d8252377c6ee80ff0952312406281af0f2e1e647dc8c3716fa06346f08b85195a019495692e7250e102c20d83db1bae37644d494831de106366248b7d1bba03fc2548ddf018a06bc3cc8c370f2e1dfc7dc818d266a064c6838cad1baa01949569287081640ec6eb84910932419c6ec4b858f3620740c48d070136125c6ec916107b6406a5becddd01fe12a46ef80c5035e1e6461b8ddb074a4ba47db8cad032206249144b73819a02fc6ed8f9f19592dc60988c48895306a42548c850256373a5adc129189112a60d484a91bc2053c0ad8d411baa0acc89e44a989523504259c1a902562d6a254c4a91bba2dbc25b8dd9073600cc2598491028e2d8c5de814b029a32b46ea82b316e2131c2468dd70052165c0628b6900da31225b8c2c119e52dbe0a380f496db10b450e44a9828e497c2544b6981760334059842d1bb512a65b48dd516da051c6f08159029e32b46a080f5081212a45b79157016204c475983212a112dbe6ec84911bc20564656814f1a8201d40a381a91892410c179811f026651646ef903f2522376a5b6cb69056637525b4c14d02b635049458de096c72ef407f80fd01ee37746df8d0716bf03d415c82af090e12a434b4b5ba0862d661598ac0953f2ef406e83f907662a7c307916a80c712140318ddc842b087c08182151b5600c41ed821f1a82052c1108dbf01fa02fc10d8d93004e07e40d48b5918920fac6eb84851bba2eb403187971bb23ee41a489a9187a102c8b14b59843e088499c40638736018c96a85971a0e051c5abc49101e92d5624b8fb6967f303463c4b3786ca100a42cc305024a3aaa17dc85908a20bec9474af187ce1daa563c797099e012c0d74a819f26140a533c10318fd0bc629882f085bb2f2416e83409387182c84f935f04790e362358b650daa1a9c24886ab1386138c1c6848f1a9a146c2638a17025a) (ReplayFast.packedGroup 6 0x2143c488230f0a00b46ee8b9b1ad2004c68380f7005e06340508051099d02160098d07173635a45c0876080c71e040168ddd173635a40098d0701ee0054656814702862f24078402d802a32b4031802d1f3e376a016cb9b1ad203340098d0701ee0054656802d1bc206440cd8485170e1e6461b8271184500b600a8cad173635a40168d41031e048a016cb9b1ad2004c68380f7028e00b4624876b07ca2eaa016c0131a0e00546568b9b1ad2018c068913315760ed46ec8dd7093a4a842208b80802700546568b9b1ad2018c0ca81971bc202145b98f9f1bb6024c6ef801301a244cc55d8395076a37646eb840f068e0f8c226880f0fd600b2009c015195a065c6f081891a822e6c0ca80851ad2018c7cf8ddb0126377c2708b731baa051c6248af107ce200c0278b4b00261db43b48773090a1fac3c588130fb6375c085844d0a260d641728413081a20b2049cb851ad1021600a8cad031235045cd8d69028e377407f80931bb602140bb8c48810b37740498ddb074a021400a8cad032e2e6c6b48035028e04fc7db8491265604f40f84093810a005465681971bc22e6c6b4803500c6051c06b8061072a0eb46ec84951f6d021600a8cad032e37845cd8d69006a018c05d80cd018a01846ed8c49075a0ecc6ec8dd7092a0d1c5c981f2802b2e6c6b480151a8207640c98de10316341c07b8b750f3230dc04280bf0125076600a8d41173635a4091c12b1581024e0968129090a377c6248dd700ca4a1a042c0151a822e6c6b4818d010a37840c98133158102165cd8d691bba03fc00a8d41031a2dd43cb8fb9010a48bc5b84085973635a46ee80ff16ea1e6c40e8799186e1e5c7dc80151a82063428580bf028e2eec5db8ddb02623124032808501061dd4956860d044e102c313841b100237641d083ad099e124424b83911a0e044c59d8fc2802b2e6c6b481d9002a341c0818093033e078407b80bf028e0cc40a1915f0f02102c09141e1973600546838d6909224b7a00ac1d9173635a400a80fd22e900560ec81991bc20c2c00a8103173635a40a381e11bbe4a645ba84e10f2e1e643c588310216489c2889445144d07865de848b08f6131a0ecc0150206024c5cd8dd5171e067200ac147173635a46c387790f0600540a18d06802b00545cd8d691b0e07640cc8de103c20adc6df41e19f721e5c5cd8d6901fa2dd20ecc01517362e2a00acdab042a2e6c6b48d870ef21eb471d8d930fd6018c026804f01fe07846ee81b5002a12140ec92cf1bad08565cd8d691b0e051c3bc87830286341c7dc8797017e085418585b7173635a40a38bbd14262eb46ee4215828e2e6c6b48d870ef21e0c0a18d071baa06646f08b9b1ad2361c7dc879716e9050e07b913682471e342ab84df012d03061d88fa70b2a0e3a037c4972229018e0318d41024201bc1698063227a3502031c1b700c60f6c0378147035203f4060876b18910306091806e81430fec1ff8ddb1fea375a031c06300de016c02f8147173635a407e8143189202846f080c12036376c0bbc76b15e20f945be8dde818335a40338cad162a376c231840b172902860a18c4900de2e6c6b480fd00c6016c02f81470142377c060846315e2376a050cb9b014201ba0a1c14300de2e6c6b480fd00c60b4c0fc805f028e03048b28ddb019a49043ce870109064b8c6eb89a920ce3bc481584ab0b72412412940c19ad2102c21384351bb632b40608c772481050e0378b9b1ad203f4081806300be051c6f081431bbe13840bb821508162e545614215925624b453281f900be459453f8ddb0892111c96a4177a8c22a02031c1b700de018c0d480a185a60504821406382ee3124062802500c601bc07e8d41014237640fc805b00be051c6ef826d195a16146ed84630816424489a877922e608546f1426d82ee31240318d4100ce01bc07e8dd904da341c8a983391bc2066c6ea426d80de06a4169826c8b0b49047dd9272828706a41698143208505de03781a902470b4c99c40639bb201bc16985851a0e03e4091806326463122031c12d00de37642c28d0701f2048c6b4859f1bbe00cc0fc8025018a0fac0318dd68247341c0a3812302ee05ec6248cad1bc2106c24e8f9a8b0b01bc1698b9b169102866ec806f05a602845cd8585169235022c2cb9b1ad201bc07e83db05a607e42c28b9b1ad2051c3b581af18921e5c3ce8fb9102216b46eb83a71bb649cc9468cad032e37822d6c03300520e5c96a4585973635a405f8cad04db06542db40a18142377c1ed8dd900de051c5de8d0701f216146b4859f1a8203942d68de1093a454c3b58b83001e31240668acb1bb6102c13645ad80de0b4c1ed8d0701f235a42cf8d410b5a32b4380c19b0b6d16b668380bf2576341c0fc84991bba30b45d5459f9a0e01bc169859f227637822cfcd6900de03e41698147093a167c656818f0b6d167e05f8b7522c22d6a2c2c06f1a0e03e46ec81470b0a32b42cf8d4102f6378424e841b01e21e143bd92ad0e01167e2c28cad1a0e0f6c037814701ca3c843c08c3725ce167a2c2c06f1a0e03e40508ddf1bb2051c0c2818302ee37846a0849d01ca03c43c0878d0b0a167e09a8c488b0b35040338ba2814302840dbcb9b1ad102860508c4907b6376403781f901fa03140db8ddb07ea30b46eb41b7818a00946ec80330732253c6a08fa51bb2)) (q (ReplayFast.packedGroup 6 0x7ec19a80011c8209b474081e115f20894242802b2292090c10a88ba83f714ac4d1867503b215744f8870f0d5e065425384ab03821844391918d08d639049ed8f2b131a0894135823703f6531432990eb090a00ac121821512ea25ac4be85db135509ae308870f04d609b60388b4084d70a4c357861113e211ac3878e4127b63a044c6818d229208941aa8243042a26c44b5897d0d0221144d5424392ee261452a896313060b5c4204215862250dc7c0889f21fe3c9c4d641c193e21c3c3578195094e12ac25786110e4607648c686750aba268c23581c1066a000442882bb1c823a040f084230cb2194c56b8f8d18e231bc19e8c99090a00ac602929e83c31cd421e41c193e21abc0ca84ad095e184439181d9231a19d42ae81c1175e42d49d6939f0cbd07060ca84ab095e076433a855d03824acc7c694c5079e0f4c16c41c18e1e0654257861103b219d42ae89a315aa28e413582c6832b1abc4f8882103b219d42ae89a30a5611ac38781c1006e131c3e78751027a39047929401032a089400181e11556296c1878105187e094c4ed8fe7146107864f88709062e094c84e889b112e3a9ca1b8a55147a292c4de85630c3a0f0c9d041c19042076433a855d0d5e04f4a00861108d60e2484389f10e1e1b4c7208697162207840ca818d06c62d040e08f1f058e493c17041fb80ee28e20f0c46b1fd1076623585190a0e0f5438783d70d5e3ac47af94b50a8a274491e873483830bdc0e083351682008a0dbc6b508d1066e68981491aed065638786111319063e35a831882ef54f438d400380063e0c00185270d5e05dca3189a682ef094c0bb898106221ad418c8978800705dc0c78003031e269c4d28177032a2624304819b133e1a846d68c130e362684445900b22de210c12985a50d6a53fc4bc419b934a06540c789a70336094c0db900b134106de30e817713020e144b2419b931218240bb89810d361ad49f493cd134106564588525032a267c7578ff106d6086c2308df9080906560c789a502ee26044d393770622304c081901713423d7c442899b1d1a3b3c2c3952b131e3cfc874418f934a063c4cf81771302405c4bc87b712c9063e0bb898111621ac42c082530d3625e46938195031e45c20cac88b110a1f244218ecf2372499c0e2897125da4fa42d293c71341063e3058964811b023474e417782ee25920c6c6b100460d8c6404177853625e40bb81191336040c38a818d16a22654392884b134a17644d3418d84a63d6c693897902ee04644cd8103134a06345cf8970831b4bd444887e3111a1ee434f8227050251749b589c3067e269c4cf81c5061618ac73e8eaf0a562ba44c4417782ee26941838e9b1f2905de0c6896512f21a8c0bb8195133e427c446860b031e266c1408227138607147578989243642544d089a70d920d820cad10114da25c20c7c6ab0d621abc4bc8253133e26944b292f5111a1ee49b5818da20225c20bbc8b10a3611b444a8e850a0e4a644d289790bd617cc4b286a302ee1a1435586b1060a094c8e5899f25020c2c693949d111a09fc7ee94890cb905de45889511529048e3d384c4821b19fc37840d1828e2f6a042c085026e32fa042ccbf0076334401c8ca3006e31ec58e8483193603dc068810d027a04ac61d8c89010a050c01280a10f0a32840fd8f58821b015402b921d01963594097801304861944a4d88b081a300dc65f812b18fd028602b801b03a902161cb839b1996121466b406f874a04043af406389160512009c013036d00567c386e48027004c25480151bba01bc62480631bb6021428583e719fa2622042c0851bbd018e0318d41025a018c6a080151bba0ee40378c49018a004c5b184a9177a06bc3cc8c3702562b0404d8d0701424b9c8b08cad0922287499a91f11f6641ac91640a19bbe01bc62480151bba0fac5d5409b9dda024e15e804880df1d84031c06f019a02fc6ed8063195901be00a8ddd00262d8c254806f195a01ac0428ddf090a375c6e781af027a1e647d08c48810b00542408ddc80df00546ee848100c6376c00a8ddd00262d8c2548ddf15e2312424291571bae102c1cf83e32325018e00a8ddd020612a40098bbd077240fc5b68de10902377c28292bc802b01bc04280151a82018c5604015802a004c09681290135018e00a8063056649646834063818a018c6244085a08201be00a8013027a050404d4063802602fc656806d16d1005600980150922378424b80f51a0d005626484a90026265400a81411b9d00b63c4877f10462b1a00acde10952004c6ef83f7021a4af46a04013828e2e6c6b48015195a004c683802d1bba021462480c500de376c0318d41032206346f084970126406c1fa8dd707423eda049c02d1bba004c6838015195a018c6a081911bc2125c5cd8d69010a3124062814716263762031c015195a01bc6ed8b9b1ad202146248063186e00b46ee80131a0e2d2c1ed901b1bb21264605406f810a018c61b802d1bba004c6838015195a2e6c6b4814701263504611911500de124424c8de1248a3762049c02d1bba0e945cd8d69010a312406280131a0e0054656814703222d546f04085810a0054656802d1bba004c68384971bc2066c5cd82711ad1021600a8cad227e02143c48823005a37745cd8d690026341c07b81470126350488a8ddb074e375c1d084ce8127) (ReplayFast.packedGroup 6 0xb5c47940ef803a46dc1858f3d112e1d4c01580ef071e2552077c6230056007401a808501de10f44708095116e0c8c4828385119d10f6467832106322412202c30b1e7a225c3a9802b119e09767568a2c81df183c1858f3d1132210c44d884d0056007401a808500aa015c34d840501de091412e82910b4a004c124858e880b188c5da83f78b4a0972077c01d20d20c2c35d860f236e15c401a8085006e09742d28f13223e1b6c2c7841102023494a7f83f71b4a4b2c72a80ef0fce2dda077c77f0f5245fc07743f7a4a21e8471d425d80aa00ec01c80570cc62e748c8825d05210e9e6fd84111bed0e46185891d123e43fc44b8753080900ae00e803b006a00ac1c6ccdd071900ae395843d00762bfc185801d00aa00d402b80590056081ca6285bf07a23b2c6078391074e225c3a989411a6e3c248568930874f3dcc39886bd12490e46489890f18262432015c01d0056067e765894080571cac1c88482803b067c295801d0e2e0e9c3a5802b06160fdc1c884470892251c241803b006a531473683bf125e11a487a84e688d319cc23387311e12298a223c3911ece120a1c8c3910a3e53d439a439180762bfc2958c0f0a3611b439a94f303260e421fbc03b15fe1c5c295850b088e1cd42a58547022653d41c8d2b5077e0c2c38389471272242c49189190ac618747b9860906e63ca444d889710ba201c210824d065a236a015c01d0e2e0e9c3a5819f07ee0e44223802b128d111e69b843d981e111a015c055036600ec57f87070a56152c2a394f51272242c49189190ac618747b9860907820dcc44d889710ba16444038225084200ac12688da8723067c00e83a70e2e1d2c1fb8055036605ec2958391087a11a425490ad21f2254c8d48914895322343dc83090036015c47a81d511a62c844a9936b11c608bc015446980762bfc23488851d1a3b3c7b9952b14aa1b1c253c29b1f7d0e460cf801d074e1c5c3a583f700aa06cc01d8aff0a56152c2a384a70952246c7b988970ea60e42254c03b15fe11a44428e8d1ee63c344924469a15a217c23444a7833e015400e83a707ee06cc2a3854b09be1c5c3a584a702f600ec57f8039006a00dc4ac892912420dcc4c98db31a3a333472d8d51049e030c44e85b0894f01540d9817b0276146c21ec03b15fe14ac21e8483981e155a234c01b00ae0754953443d807600d47b394c50bfe0c0449c89470d7618747b98eb511f63c2447b43f780761c5c3a58aff0a56251c49c86bb07ee000ca4d8103022251a448043f7928e14ac01a8037028e2b5418b87350206142c27a90cb125d0f6639c874727b50e9e3a38461033d0db6129890b20ae24ba172c0192001007621e8941003a067a015c039006a18bc13e401d8e8a00ec293944b0e6a00747b3844729ea11ac6498b52803b1d1429387350daa512c183805700360754308870f05ca00ac2c187bf0b4a18f49ed80190a560074185848508fa0db42a8854716220f643598601044a0e9c47888f511ce239445f93c911d10e9ea7f88771d1a43fc1fb892086db0c2c234890905260cb41d3869f06da241ca0988e286db1ad41b644698616006400d86b3065a08dc30083bf08d20db634f86d505ae53fc43c88771d4e1f1c74689c5054a0a5448342e58daa512c18385270e6a1abc308870f007600e400e8035006e01641b68b2305ca18a42d18c1509ba0432172c01d00b20db402b86d505c21cd401c803705ca444c08682cc88d323c447a88e711ca282445f42e58616015c36a82e10a56006400e803700b2132426e84ad094e24042a8854705260f6419687c1074e1804172861b0d3e287c9b788d288c31ce49ed42a1852a0a82224cc0f0ab510f621e8940888f14947b3873529ea155a21ec749087a0d844aa443d8e8a1d244af8611033e14ac7b988971d4e3e544678a2d060e1784482441388fa2142206cf671151101697a88c4871f1a6c1c743f7a9fe21e443b8ea71d1a3b443968906874f23d447282a111a90e3e84f88cc833f00d401d843b12320e3c0cf8631007600d449789391ada248c1b98f71000614ec66780952752236a0cfc38f007600dc0cf852d07ee248a0cfc19f071e25048a58923074e242c82b83ff8e8e094a1fbc6cb0f210e9e3188939006a00ec01b8b3f078a0dcc66783a723ae20ac4268e8b0b4a0fdc7f8893687ef18c449c8e8b0ae21d1c60243a782060574001833123b50e3e0cf838d071e25041d389470e323c3448588970ea61d2c8d49017126d0e9e491819f181e1d2a1c7c38f125d0e4642f88c4871f146c94c81130e69067e0cf8745128d067e1c688ef0076149c311872b0e6a00dc1c7819f0d661af43c88922871f1cac39a94411201067e01c8035006e0c4414a88370e663c1c8dd8103112e1f740cf8ea7035217841a088bd05a634b21c6c035007610ec48c43898aba3c942ad4361807600e4314913086b300d401b8ad518fe2b743a391ca8633188c1c242e592a623749ce894885b30464a6042c390fa4f0a138d42d1c6509ae9c78f6d0a4a4812121c33f1e723a5a10ac2d70d361ae460c87df10f20b7419f834129fe3a5406583a927c107ee1e892b683c30e347de41d9a09a143444741c18faa226c89c4195873a162c4e5837881270b0c04940018a4e268c29581d908d61abc38786750aba18444f8918d0e46065425384ab0382))) (q (q (ReplayFast.packedGroup 6 0x4dbc91940a180320c4402a8103007600d44a094690a56232c18c80111232186c8358443078e34da02ac0550222044c0818019014224bc0bb89008143028402a819327b601664f881330bc5015606880a10a56040c00c872b00aa00e402b8059049a4a3c4578389116a3dcc44b8ed71e3622e427583070d5e0f0c85588a8849b14ac081801909ea0464453831128d222e41268f81113e43fc4ae424d90c22282068c055028e06cc0a380a10a56040c00c872b007600d401b80d109ea0464228830b066a3a0400c890112723ff444b8ea7033d03460a380a10206015402b8059251e0344126805700aa051c01b803500b20bec38a80190e5600742ae842315de300a126c1470a5600643958039071224bc49c86bb21963f5c4a083c30a52242a068c317003102860818019006a00dc12680d119b204cc13b8317006e006401d82b5097e248c050892e856b006415a8537125d0ad601b80351cbe336400e80190e56149c32c874b0df63382068c0d1049b04841264277803a015402c851f09f64ec4231424d80060444480811302064e34185824d003224bc7c0889f0fae1d5c01c8a572692248c48c8f251e4e24e2126d38d0616067e83888ee82ef2cd44a040a18d7a13a200cc019128d00ae01d80390ca6168200cc02b014200641ec9470803301543a38745003a00ec01a805900321524231846120b9006602a80190366047c1ac80028143007402a8059128e067c66f80a10c620074134805700b23b2c12684dd0b9a248c49c8c0502ed093622b803b006a15241348fb30a56248c4a0892f1216265c49b40a1803a09a40cf80a123e211fc7f040a1807600d42a4801d08ae3b2c134824d014214ac491836d1281028600e819f08ae183c13b865700261d8c31b871101421f4415a8f2d11950ad601a80370276397c00142778c1e02842c1424d8d8240d20cfc19f006a021402a803700ae016412682691ada1b2c48c8fed10d2000c04a88db065206cc13b424d8c6224e401a8085003a1114491824d12320ad426491511e9224bc2a68003012a0b9215ac03b124618c449c824d12320dcc01c8db500aa007402c8463006a021415a865700260924172c87511b50ad6318893902ee18c47f88c050d822122126c01d007600d42a4892f049a3d9c7e4424d807600d42a48637124618c449c8039003200dc6948e65049a36ec24e91f10dda39dca7d80030e7e108c32488810e76047a13bd28f18fd093601d80371975081e088902282ef00ec01c80371cd236e424c8ce480571b3419284a6803b00740158177049a09dc01d8035040e248418a88d9122e3e8c4bf831111f109de3668fec849b00ac00e8e45007638fc1cc8035010a030c01b8d1b02ee09dc1268e37090a391c24c80fb1c6109de061844f101620347dc8c3724de4b9c6a7812918c109361f183e51c9604fc6304207a98a245c5e3862d0cc2015402b829082ef00ac00e803b006a00dc0428177040e05a4a828d20840f081c1c78035010a00ec0bb824f04ee228c43a824c84ef50341c78035010a00ec0bb824f19ba102c02b8557022609dc471831111ae438c81182e084ef044c48b92b6849b015402b8059252e228c48b8fa312fe0c444534207a61e0e3c01a8085007605dc12788db122e3e8c4bf8947062224020bbce45082238fa077c50d160500ae00e802b007600d4295838c80570074077817700563b2c48f402b805605dc103801d056a50341d388b8840f0074765896082ef03bc015801d00aa015c02c824d02ee2484172929682ef093410380ef003a00d4042830b0c561b047ab8919071e0e441d388b30c061a8413b949d05a621d41858039006e228c166829302ed09de01c803504fe092413b88a2874f0154172c1b305c90e463158f57061600e401a8391065209dc4538903118209fc17286a1213e06a479d4391806a021443d92da849b0074a06820701de00ac490832d003a0e3c01a803b19ba061c6c28d650326021401b88e3049a0e4469092591aa50e4601d8aff12b2187c01a80850072104420b83a7105a3024738438f806a021401d80391b6a10446db42078056081c4a342e5806a00ec6c28085006e33540a884111a41081e00e805700b218c475e805700aa21d414840ef8056007401d80351e6218b47b394c5135e0efc1e8819f01de081c2a7836d1245081e7b38055006a00dc02b805912be245449a869b20ae14348c489d7125222142a88825252e299c27540ef803a00ac0cf8035007653141e882071ece16fc0778915126a254c60786a120aa24a2077cf67006a00ec00e82070b7e067c38b94c507a218b44d78f310a9e53ec69b80ef081a22b44578997116503be8c48717003a00d401b83591806433c172402b803a00ac0778ecb12820c2c7b38035007653141e8862d071e00d401d94c507a23d9c18590ff0d36081c2d286b51132210c36e8391112e1d4c97a88c287233c2416b88e8871f24cc4888f091ee61cc4359885a81df007476580ee856b007476540ef8056007401a80850616015c02c83911e7a226c44b884d01de0ad41fb894d06c217341c7895687ef1d4c34d9280874f10442c58db6871f169c43584111ce10ad6015840512b503be1858f3d1132210c015801d01de256c1c7803b006a02141d3895b236e255c307830b056a0fdc01b86e31e2613247918926871f) (ReplayFast.packedGroup 6 0x2dea05dc563073e0e8c1cb8be317ee2f7c0708b8925362e448958b7a810f1f9c014806f80122cac01785670aca04d40908ae31686019c072874c809f0cf45df404d843a01061d980e3163500260048bd9009a0ae41578ad11211002602682b317a600245c8804117ce159c2b285630ac20e84027820103fa2fdc5d0835b0fde1f9c3d887f303d2093c58490ef07622f7c1bc849509222fc40cb80f4809b01045f38bbf0ace158c0048b9103fe07943d98857009a2fdc3d58c3715a2013c5ec83b708fa12342638bd306722d74090813516862b8c012806f043e086c5d0930d16f501be2b3856300122e440ff81e50f6200c40208be7006a3eb405d806f17c5013e2b3856300122e440f287ab0fd201045f385650ac225ea004c04117ce2b442b285630ac20adc15f82c5177e24245ec83a106b61fbc3f387e910761fcc3cc804d17ee0024930869708d603d4043814717be0de424a8bf1208a065c5ae8b09017e2eb2004c04117ce0adc5df85610aca0afc1628ad112122f641d0835b0fde20ec0268bf705822f4c5bd820500120ce45ae4009807a04e409a8beb15c6002400380bb17122f8a026c5630ac21b6410683a90b5d011e108806080832b442b385650ac61584020804716ba04e45f585c1026a12145c88ae317b207941f587ab0fd20d72020c041177e2b440ff85c11721011e0208bbf15a20ce40498bd280832b44509403d95a200f45ae80ff01fa03dc5f38bbf14262caa01ec047009a159c2b1803d17ce03ec0808b2b177e048415782b705722d0c5c881e50f5630dc5688139026a2fac5718067250e24245ec403d809e2cac0238041007a159c2b28139024204d45f58b4315c60394033874d0ed24a1c318c48517b1178e03385d9826a2b8a2e2c06b02eb04845a1404f808e01342b38563009e051c0ba817f02fa2d0c5e98b0900d617145c881e50efa49d22e2cad10b830afc1628048881307945c8404f809e013456885650ac603d42048eed09222f7c1bc87fb0f6217045c882bf009117062b3856303c916e668c85b78b6e05940b08c748b6f320c0b58ce88b630c5c189830f141a440452d454b8a964bd22d6c1c521f5151e8438ef11e15130e23891c30986151c51f44c58c6a07d474084c504fa0e1c05482768b3f42e477990f68967019c06484b28b230c44114945a8237044408d423d866e08f22c7ca2510aa08bc3178321079a51e401145878a623f4a2c2c32508921a322c1c3c71469157629b80028a5b16fc34343ff87fe21d43a28a5887ff4ea42968a450e2e21d41ed852b0a9e15145208a4b1a2e0ffc34d8609239219ec50c82d71d7d14b62a682530aba292c2c190570a5a1d8c52045838d365384001455d8aba29642c0c51b0ce915764a585810aba29022c0cf71000515762ae946b148915761e0854d0c121c1c31c853b04a6286435c832f1d2e2234445884329fe16948b78a5505cf187c9dd822505cd153619790128a973bfc84e45498a563f7c8744533817229c208fc11f0289144e7c681448a2314cc52f4507841e3f0227dd22109d7088458d44e98a9a3dda273c0d715c9131607993c0897f19b433391b0895b1a8c304935c895303dc7da80f0894f0e941d48e5c890717d42f680d70dc1023e1b1802280330064047418d8032063208ec019023911a600c912c88c3006457b445180324522227c0190b89112600c8fda888f0064455444380321702055c019015510f600c8b3283e300640f844238032279a20bc0191e31103600c8e58880b006459643f78032482a1f2c01926510f6600c929e874f006485f439980322a721c8c019154d0e3e00c8966871b00645cb407b803201ea1c4c01925b90e0600c8c2a86db0064593436180324ae217ac01905e90d6600c919a865300649a7431980322742183c01915290bee00c838085cb00642c042cd803253c215ac019112909de00c931e849b00649b941d580324d420cfc01926e9064e00c8e8282ef006446f413b80323b4a068c019214d028600c9046810b006480f40618032307202bc01910c9015600c8e8480770064795403980323c5201bc0191e65008e00c8022806b0064030402b82d233b200ec1551921006e31586008033007401c8f8d0056006c00c872b006a00dc0018add0a4e00060008e5080730d8449c80190d7600aca20890111de00e4196883711b500e600d8035006e067401593db13e204ec2f1402b928223bc351802b0d8e015401c89010646129a01cc01900561b1c01d805512721aec30e801b00720c5ca1388ca8073006401c8037114e0a6c88082cd11460b4c74888a080ab00ac01d801911de1a8c14a89390d764d3201dc03b15fd00ae00c801b0e56015c3a582e127b60c2c01588ef006a021400c803718321f7c43c889700aa094a015d3db003a006c00c872b0e9600ac05083231201028600c88a5114e22dc19088a328ba228202cc6b5268d015635a82d721fe3a546a18d09246e0d02015c035006e051c7c68c7e803723bc01589011eb6015401580591ece0064395801d003600d401b805703aa028408c81111f1a1574a1584a501a223444a688b903963192068c6a325022214746800321722462050c02b1201016669b8119120100ae08180190622067c7c0889f01420164765801906223c9c00d805703aa1cac00e802b0ca623c44aa88cd1e0a)) (q (ReplayFast.packedGroup 6 0x38cc0018165247e32fa043c17f02fa32fc95780571c664cac0258f351c22051c09a81b118ba508c5d382451c4a1ddc1ed83eb1c320ecc01a8463084607aca24406f80de03cc02b8e331802024c0908e111a92059c001406f80ae38cc95780f5028e05f473a8cbf090a04e470c8e2f026a317499292b10816106c71294031c3e0ee4540405780ae414c02b818100de021c62e80c91f1a3892043c13500ad01be02b80e300ae060403792f11c3d01be05d806f00ae060407a849101b501be0678d4900ce02ec6f78209041a01bc6e78e35010e04ec71240db9c560e6c01980251bde04042cb40bb856e36c41598e11017632fc0678d4900ae06046008a3f01b6038e09a8c5c81b7093c0b18d830ef21eb471d8da123a23c0c2be81b51c6a08048cb40cf8242015a05dd23f00ad021e8ec8e1880af021c02b8c01176238445098c1e810f015c6bd8e2b01fe03d45d89263032e38446a48cbf167a093c6d882b7183d01be6f7820500de3682039c76d0fd64b8202bc4af1c5612dc70f839b097212446bd80731802021c02b80bb18ba03cc51f848d09163864717834707d607ca05dc4b91af601cc24884af1c5612dc70f839b010e015c15981291c2229846a44087980200a40128e1918ba24240948d491f6e053415e8e1080e7033406280bf1c4a31749008cbe80af37bc2578e2b096e387c1cd80331af603fc24880570b2e30040ff820d040a36c471a8da124c229da02bc199234500fe89f8c5d004a10ac70f842d1c661274217802f180203940b080ed0f0a015c6f7803f0c8a004c03980c71c22278c27386491c6900fe205842b1c3e10b4719849d01ca058407687850ff22b8470c87870f62060c0578e1100e6195c71a820d073a06541ba837b1b620d142c481b9007d01ce19b801280af11a402b8e350026082c128402781f200d46f78219004d01be6f781ff041a36c42bf8e3480a7300406480bd1c4a32fc027c18516d900fe2c991f4804f36841098db1044238d402f80570026009c0fc8121026a352462e912f018e49ac3b687a526763864246803f1a2a121482d8e2a807f300401f404b827238ba022c2b71b61010e1cd83a11c3e0d2470c403f88fa285a01ec41900e5003610b8060801300345ec848517ce010c01e800916560114571803f16ba013c06284a8807f01145718175008600fc0068bd9007a0ecc0048b2b005e2b442b3856501ca019c3a78781168e051c0b0815d17e22db458440458086002459581291686011409a8b5c808712440214045a576012c5a64043807a00345ec800900a62caa01fc03d001a2f640048b2b004a010c022803f15c604d45ae804f090a2f9c729849100a7125c24c8bf107562f7a01ec03d17ce0034318403d97c6014c5ae8087019e0e9401e806f10cd021e043805316ba002459580bb161205740ba408780a62d740048b2b010e03940ba408780a62d740438b090176036c09085e3168502ee0048b2b092e02ec5f840db80122cac01785670aca2d1c3c080cf0e9d021e5f1805316ba171404380cf804a1762043c0c3001a2f640048b2b005e00f42b385650e9e021c3c0840b082203b45ef849120cd021e2b3856520c9014e5f180091656014c0a4815102aa2d0c5848bf1025a2fac0948ae3010e02ee0068bd900122cac2488499248a2f7a043c0091656054c5e981491686054458482651742055406683a5007a19c42eb85dd0cd200941f381fd067a204c3fe8823089a0c0c04384d308421b74421880480a7014c5f140878aca158c24c837880a703341d28053000606a4264800d17b2002459584891f6e124424c81f117be15548334053819a0e940048b2b16aa2fc2006c00d17ce15842b2805312f501463b8844103d1013e004804f1655003602985650ac200345fb83a306b5003602985650ac20d6c2b3856100a20e7c1cb8be317be04ec5d0800d16ba02ec07087ab25361e8c5bd81cf04721762006c00916560034027c14902a205545a18b09266a2fc2006c13b174200345848eeb009d003609d8ba1077a0024595808706c2437c5df800d1721021e2b3856301ba2b8c0438b9104922ce40f1408781ba2b8c0048b2b007a11742ca93370dca00842488fa7048a3b0c078405380122cac3f787e70f623ee40438b5d00a60e54028839f07460e5c5f18bf717be033c5d080db01ae03745848ae302a2360c95682450492102c5c8933700423e9a06dc5670ac6437c20440cf80a60e8c5fb839f02762f8a029c08716ba1f9c3bf87f10052002459581fd00a6079406d405380521fc40718be700122cac017803d00a607e40678ba10412082c5df8bf70dfa0b82067c009165600bc01e87f10052014c0fc80e317ce021c5ae81fd0fce1dfc3f985650ac60e245f180cf1612035455d8bdf25420ddc5f8840b2666036e0a18b42819f038c5f387eb0eda1f9c3f98029057e2f7c06780db15b62b8a15fc5650ac610441bb41fd80122cac017803d029205440a98b4316122f4c1328ba10196014c10481fd177e0ac45c841e989322b7a0f2c0c502522b8a071c7e7010e2d740718b43010e2d743f588330fd2206c3cc8009165600f42ee85d10cee04b40948beb15c60fac2bd85150a1e3f34a8b926481c71dfc0048b2b007a052489b40cf8fe21fbc0048b2b005e00f42b183af157607e402980cf17422c2c10b8b91162e) (q (ReplayFast.packedGroup 6 0x35240358033000a34542428e19002a003c62e928722b2025a00ac00b008a32fc0218d49000a345426f80152332038a00ac00b0066011465f802d081610442ac85571c3e061c00a40458066001468a80431a920394222800b027238bc0228185026a121462e8e190806019c96287690f16013408484df0e4e4602026c00b000a34540af8a371c21011671780051a2a010c6a480e5001638cc0b084e1026a12cc62e4033801604e471583a500863524717800f18ba0f9c06492c30ee6204c22a402d801604840028d151a92039402280331c321244005804d028e00b2026ce2b074200147e88d14808b00cc70c800b0902135c71780450956387c09081351a92317403383eb00a601cc94340458016010471984811c5e00cc70c84910016001468a813518ba0fac03380e502c213843b74033890a002c0718005006638cc7158491001634540908d490096058421440339c5600cc248800b000a3454001817b0aa23524592839507520e6c1948e351c3e16f477840438242002a019c00b006601060908d488067051c00580051a2a00b60ae92b3197d003e09a800b9af600cc0028d1501ee002c01681af0f2e1dfc007812902863522019c00f1af6001468a8149008100b606680bf1c4a32fc21680ce801f003c0968c5d1af603140028d1524b23522007cd7b18ba0314005852b000a345407b8e2f005a38ac0a28033035e000c3cc8191186e32fc974800e806735ec00580051a2a30040a992391c224cd41328e2500260e9419e8def00663864246841280670f9c0629293101a1152016cc5d1c5e121470c83eb08f2121c6bd80c50016001468a80f7028a00b40d780030f32064461b92e7197d00b60028d151af630040a992391c220994009833d10a237ba007c0051a2a35ec07b8bff001232fc91c920700ca06bc3cb87991f7230dc04c92e701060f0431383ed044e1d9c40483e10839002e00584851c32120439384791c6635ec0028d15001e127424f849b1c3e00cc06680bf005900ce71780051a2a38cc0aa80f7035e1e5c3cc877f186e00cc0948c5d26064a1a019c79910621e5c3c58e2f000a345471981550012352428184e1244e289c554810b07d234ba007cd7b000a345401992bb001e01060948d488067033406280bf1c4a317465f913f019e0f6c205842b0fea387a016ce25197e10ac067400f9c5e001468a8d7b02aa03dc62e857b07d64582005c00525ca38ac6bd8e33000a34540aa80f7017600b47128b471702002c6a4812d025238bc62e857b018a1e648b08fb7186e0f6c1f583a90086020c70c8e3524f2195c89740059802015c0378005001e03d499580db03e23d04245847b025a131c70881a3015e508a007c005008a1374020806f1af630041ca83b5075e0ee41de8e191c3e389471a80290066033400792d501fa284c6f7404589b61b1c6008045055e0122022c6c700de35ec6f780fd067a373c355806f1af6015c719836d19d610147128cbf18ba019458a400f841a08040074041800a2dba007c0451bdd00160078e19000a389402b8e3300de35ec0438e2b01fe0334049849101120f8c7178041074204c47db814f1a9100160438e2b00de35ec07f849100ae38cc0078e190742133c40e879b000a387c026901b16ea32fa026c04100ae38cc0378d7b010e38ac07f8491001e38641d084cf103620c41ed83fb1c5e04a49138d48808301bc6bd80871c5603fc248800f1c320e8426788191f72206c0028e1f0126317406292931c5e395c71280410a4a406a020c09300de015c65f82712559003e0028e1f097601bc6bd80871c561244049800f07b60104712806d009a2d62036d51504a6519c09d9042808303fc0668088801f001470f8349096a01bc6bd80871c5603fc2488093180226a435880411c4a0334044800f013a01b418c409d98ba0f9c2448e2e8083001470f901b001f015c037827101e6000a002c06f1af6021c71580ff00ae1244049836f0736133c40c881b0fe630dc57083751c32003c04e8e25008200145b28252808335ec1ed83f926423172002c09d1c4a12440438e2b0736024c0378d7b01fe133c40c87f306ea0d145708e1906f6207c0208005018a02fc62e913f197d01060fc85ab008238d400992790406368204ec4910126021c715839b00de35ec07f84cf103e20440668452810f124404984b11c3e021c7128481090a38bc9608e18810f01bc6bd809d010e031405f80cf18ba32fc22b913e813b13640378d7b180203f46f792c916bd021e2588e1f0922021c0a3809300de35ec04e81af1c5e1e5c23f87f315c23862043c06f1af6015c7198003010e50b204ec147012601bc6bd80571c6606bc3cb879d1f7220e42a084e11a92062c0c48e11197e2dfc04e839d049638d409d8dce81b7015c99580da8127024c205805701e639d406dd17d2805033e60080cb018a02fc6e78c5d197e44fc91283f107fa097a05dc0cd074a3eda049c40b00de015c0498e25017609c400140bb80de35ec02b8e33163235240a78002812701bc6bd80571c66105465f8003010f056c0a78e111a920acc132904280df015c719808701263894090806f0816103c20a8e1f197e12d4069817d222240e42848875285501be0908d4900de38ac0498e25074a04e409a8e2f18ba0f9c0648fb12585024e7c680f3010f021c9578d4900ae) (ReplayFast.packedGroup 6 0x149c0c7814b05ae05940da8f690b1a072c3038883108a066411485a50f961ee412081b714c6012c2b441b79ec20fac30d859d23ca356c6ca81b12721064655c8abf05ae1a7c42788790f8e0a9201cc52905ae3d6c01c819113b61b540c7814b036a1b443698ac903322a6a0dac6b305ae220c42287cd06aa21fc580810c83230a5436889bf14ba210452a40399eb600e4036c29514b500e636a8f5b031e052c16b8165007226fc52e856112de21040cc89ef14aa012c524403993b600e436a818f02960b5c0b281b506aa0d7c4228191153618bc0cc8ac903ea18cc03641b58c320b5c9fa80390daa512c3578529031e052c0b292050aae3f0c0da921f24424b348e89113027a3b841f241b585ae2f340cc8a9b13fa072c196809b0666365a0ccc70b05ae1a7c35c84670cfa1f344418ab8807311ac30c8ea10d5e14a416b869f0e1e390401c8edd06aa0d7c18c94ad15de08c40c89311136906469fa88451421063e0b2869f0a4e3d6ca658e7b022653d4236879f0a6652d41df85ff0be60f5c1ea852b05ae06440c7942303321c3414a831113b62a649b3860d04522afc2b193b70c3e21043b287c509262ae4a6f91b883330c2c52d8a450e5a226c3ad936714a9063e16b81651eb6051c34f818f11fe296c47e89bd148a1ad4311872d02c61b7c44f8289050e133426587e325aa0d020c7c6af0e1e1c340c789db04ee183411493590d2e1f5436893bb157d064654581b7148105960b2944b29fa04ac00041659eb653f40c88aab149605940c74191a9fa000c0c8819914b60a54187810505d64db43e981c510863c143df85a5157e1adca7f419983220b5c001869f0d6a4dfc44c87c9108653fc2d281979e0a06560e282a883230b5c00181910d6a209c18b937f14a6446c44c8a5510862c3c4de85a528ba45bc4f74191a9fa000c55c8a5b061e4dbc4ed417f861e41620a5c14b1eb6293c526817f29fa29420bfc2d70d6a26eca2e88410aee291c4f7414b939e2a8c2ed858d029628042d2916f2a222ab20a5c9cf154616342d28f690bb6072c30393b50b4e3d9413f8847155e280a087c5630d6e218a084c3112861039e6268c511be902fe188817e80d71ad478388971d4e0ba414b886101ce178444d8ef522aa413c43b84bf05ba1ed42ef828104aa3a449eb806b05b602fc0a581af0f2e1e647dc878b0f4644d40848591186a1dac30381d10475023608780a90119062e18887d883034884a49417f862e25da0bdc04b0a3905d67af812b237d059618b856e82c73e743984161813628cc118802282bf1ae4233882f0b0d057635c869f052a0bc20a8c695053a09320a4cde90822379a0a1c1431a02363a0a1c16d02b633fa09dc6d30cdd04be1ff89ee82171824a3740ef820a14c45a2888524ca175407740fda7561a2a077c5d31dc503b61878b4508ce4ffc44294ce805707342dc802b190d03ae6b58de5067636f2072cb1b05a1038e65380e302de056c64540e39956055c6b340db8df2485a067c0f5053a00ec9b840938256024a066c3d70045011631d804481930c1409782fc818718f4323860080af1c5481f80d712fe015a05ec557133a404a05dc3590cc502de22b8f168097012c740822d04624e4a000c51900024a6204ec415081e330204dc29d28f502662db816d02de059c6344097859e4fb44c3403f9c9e26a401f4093825a07c2044c6ab0d2e11e4382401b8e22006a043c6bd08ce426c442871f0b9e174c8424083a3523fba039c3cb089d01be184800480db168c9b2859c80cb1d042aa947c80af02dc31686e080a718241e180ee80a31c4c261404f8a9250aa026c6b10a4500b621b802c802b1ac400a404b865a1312022c07d04d9010e0c5809a80830c5c4b6403f8736129a019c70d10d900b606a8ad880530bec1c7402789b600d200ac36908863b12007c4d90e222d443a3901305560d5a005c42f159a120c212400580160104005800f1c4a038495580051a2a039400a8029004e3862014c00f1c4a00b40028d15090a38ac5a3877125ca0eac70f4027801604d462e8067027238bc00a80051a2a03940078e2501c200a43b4878b0212138471980331c560ee401380ea8067003c712800b026a317409c8e2f07d6038401680051a2a00bc07d87710742387c1d68427006a014c1c54029800a34545679286802b003c712800b0f0230dc3c680151c560ee424284811c3238bc09a8c5d00ce00fc94340158016012c3c0878d000a345407d8015197e00cc70c83a10f12208c3f480e5001e389401483bb075a38d470f849900a22ddc2d384d080531e043c680051a2a03ec00a8cbf006638641d080290f0a002c0078e2501c200bc01a804303f23d62021c78d0016038c01fc0051a2a03940338053021213847194033800a3454072800f1c4a002c60083b3026a317403380331c5e0424270804f1c6500ce0078e250766002c07080051a2a0fd401f8462802b002c00a80bd01c5005603580051a2a03ec3c2877b0f020394005800f1c4a03840179243048a00546e7813b1c6a44146d08217006a0ecc1d68e191c3e00a41a3805123be1d3c2c48db1036a07da00ac0051a2a03ec3bd800b001e389407092711b622e2471a83a904161e4c071400f801604e40228cbf0186010c6a480051a2a38bc0078e3309c210546ae400f9c5e011465f80c30086))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c11282f70576088c0e280bb1be6433435282a70f8a1f24767888b05d2405c0b140bb98b638b470b9325197901fe0d98139026a05e40c1848508f209242f885f50be61794314807f29aa1b9405d835303ee1ba437d863d0499092624281b3030e04e409a824108f2121c7e1824923e20ee4925928506b217ec1e683c929ae1ba437d824d84ee0222124c0bb03ee1ba47f083590cbe17a492e8d9e848305e40c394c0836f1b1c0db40bb8176461a11dc3e318a905ae35586b10b3100760b5801c836b08bc854419b8ad6066c6a34001800206d211bc00128c908860008d16842f00046c44213800227aa106c0010f5d082600089dc840b000481741ff800240a20fec0011d7107de000874a83e7000455b41e9800227920f2c00115510756000893e839f000449e41a5800228ba0c9c001157905ce0008ac482c7000452c415580022a5a09dc00114dd035e0008a88819b000450540ab80020c2203dc00112d101de00089d880a300044f04035800229ca00fc01f02560662010c29f01560f54066401f8e261bd437d874701ae00d4321864f00a251b403b8475142e2144394871307aa180423a8021003e01ec09d81f102aa13cc923837d2a5d055688781a4827704e497b40778df6014401a87470dea05cca36864f0c861c4c1eb81630c0208c403b932f234e07c42788a1710a20672028c051000501ee211823680a300d432786430e8e1c4c37a86fb028e3e140c981550dea1bec3a386430c9e051c0c9807b1f0a1c4c375816302760abc13b805107aa277a028c1471f0a41cc9cd82cf09ea108c0f8837f00a104ee38986f50df62bac09d84f903e101ee14d87291d560bfc23a807a83273e1438982ab10a204ec0f884f709f213c4300819315e905569638a3f029d00d60cc811301ae045c09086eb0dea1d1c37d803503e21b140288f8f04ed00d637a87470df2389c9b0871309f213d450b8aeb10a20ab47a88003006a35bc68581551c19035e0e786590e8e1c4c37586f50df61be416f808501ba035c22e81d50d8a51b4028847112a20ab4155901504e63bc401a8fe11bfa170a0eac1cf010a03843a386fb0a3607c20e7c6f50dd61d1c37d83ad00a2073c22d81750abd073e37583b31fc2073c8a286be839f1d1c37d86f50dd601741d68051039e075428d850503e2044c0d941d587aa0f5c0b941cf80021c4c37a83090722046414d872903260ac457781c3039d059e2ab8fc31b3d053e0ea814f02b6059c699414f9ade053c6a241d583aa38320f1c06300da03d20eacd47029a35da0e8c45b087d073e1a880cc838303d4837809e8373145c82e80191fdd059677a81df1fc9058e321864f00f9046e311951f26f9025e9028041009501be3638359036d012e000806e8083046c2c740179b32370411c8c52800300047c1825302ca26e2000c00129fa3e0c0208a308003005c293800113e23d6c0dc40018a4e08a418880010006025c29386af0e1e288c4f882530d6a01b41499437229a3e044f4889f00963c9c51540018a4e000404b8827144d05868f291b51fd5041e1148f74802f149c4f88016817308ac90740178a4e094c0b28675137228c47ad81b904520c4400b89e90c4a01aa00bc1650002289c4dc85270cea28c418886b90922433439888971d4e2184083822905d20a5c14c866d11322054233889f0fc6338ca1b81c1109a1ee47ee8827000623b4475832d01d228ac9e4861d0172132453a8017094502e60b285270cea28c405c8001219a1cc444c88430bf218bc08180030c2226e4357846f02c20a240b18a290c0e21ac2d38c2d20fd058e3088f950a4e19d4000907b06d60d9c8f08557026e07520b0c003065a1cc444f87e31132210c0b289b90e1e058c1a182d30ed6058411f86890c0e1e520e6cdc7067635ca005c00b1651004e7268d8f0676004a075cd6b01d60ce419e8dc0825f04bc51e41b79dee3fec042417582260662000c1750b0214844f88001056a06da0dcc041143100062908000817f28c429e8a228003252c4f88000812f27c4020c16504a500d60208096800339ec15a8253000241ac01a81030a5628c450c89b9017e4fc20dbc253006a28845188a19143616444dc41b58e961b2ca2b409d9c860274661841b1c7101ce28b80728333146c4f6829d082d065e924935c8323044c95b418f8c66012c2ab417384ee27b20b2d4fd006b1a7c01a86b505ae059414a831123761f14152416582ca3d6c4de4165806a517435a8165288227bc0b980390aed05ce0b2818f006a5104a2e89ef02960b5c34f8173176a18743118a550c6645bc2da8a4282e700d416b8165288251744f785a522de29540c7814b1ee622643e4869f032e294a0a5c6ef05f634c2087c0f300960bec2a340398b4a169c2b640358322052c01c86ad0c2a0b5c0c781650d3e0dc45558a5b13b61c2c11493f5141a05ec1968abf0d6e53fc2d28f051fe200d40b98a7108ce2a2c1e1860d021d00d601c8f05038a1ab416b81650d3e1c3c1518035136a273419680f300da141c849403584521c3436a8039031e05947828ff1260a07148f2836923721f147679359061650e401a80f3151e27f45318aa102e60f0c30693b714f900d68f28507058e488401a419190f21f1c12c814b852a3d6c52d406d8da62d3a01ccf5b00da3d6c52d89db03222ae42b086d50072) (ReplayFast.packedGroup 6 0x162c11c808300a100c600780eb067600140188147029a056c0ab8153019634fc6e58ca51a0a1bd403a9263244202cc2a781f6806303ac07882b9055e003c19d800501b6373415b8da9040200c462380c5004a2e940248bcb039903c6007833b000a03ac68280db1b9a03dc007833b188e03140d7879d0f36009400280eb01e2073482d910501fd03c607b81af0f2e1dfc3cd802f0df60b840fc81ed25aa45cc07883a31b8a12447b68dc281ff364410091e51b51032e19d8ba5028e056c0a98dcb147e3412007c00501d6032c70486fb275a4b3410e921f03ee383c770859b00021b2c25580e50c564fec6d78e05002e003c2c58050819703ac6b78dc104da314c0128005019603fc12a86d50df2383c10583a904c2005c89282718ae24742130c025075203fc130426d806200bc6d782b71a15098603b88c90106051c9f142559ade37046298025000a032c075921f244207dc36680e5002e3664101826104a601dc4dc81450106040c08882551379098636694570a5603fc28582530a4a146c4e788c9138201dc34d9103111a1ffc82a83ee81cb479410c909301c9037e06f80d31b45097e30486792a81024e09080928033149400c425982320082126c2952161050e0a1898a849309244e042438a361d520cad4ff05ae16940ca859281df224444f8ea48107003c00180ef0105060629581fc81df276c18b89b901de26f4025882703fa07dc4e7852b0d56146c0a886c481df1a8c18b86932102094c5e189d30d6a0b5c808949d26ba275413f862515f626ca041c00f13b6000c4e49383112e1d4c80b89d301062704304871b0d4626e2041c9c91fe2020c86185a5139e275483d8817138d003e1268003001e27240ec89c10a4a03bc4de86130c561b340c0871123aa0a6c2ac845712123d8a077c24d08ce0c3c5a280ef110a094c80b82e513a5003e00182591372003c12982d70d46093412f89c10c12143412189b321ba418c4e3852b239219ec75f4243849a26e446488c70922090c4e3854f27f1090e28690f911221f8c16b8313068206ac12182850506222c421888d100e182435185352392431433993e51d29097e00182591372003c12982d70c561c4430991d521020c942a789d30b1e28ec4d989d5062607b417089c7136601e46584259800609344de810504b2003c1294259861e26e412ac69b052a4db484581c50c122f0c75789c0849b273c126818084a3040c0cc424f8206142c84441818302046428d8325004106061278181136626f418589b900964d6c39c860920ba2702127c1811366000c4de862b2026471412789c10c1251bc4dc4181a8d61534001824f13820cbc0c0424f84a61a6c23691a11fde42cc4de8bc302060c3c8458295137106064e480031296271c29d82530a3618e438386091d2e0f0444682e713aa3e1c8c2916f03ea3a04218865504e60604926424d9ee2273a124c50d139d090650d850d144d08f623d82228477116ca7742238d561ca210ec6fb2441083e7479528810f14bc04341bd8c4a06f475a88850cce1c7204ecead111a222c44287b90f923b3c04e935883fb306444b91391ef23a920dec22b0636189439741b58dea28fa0c3cb1f1a7906166e88f2f0cb5060e3058cd282f3037c148821f0cb621620b3c1b520de0c120a4c5ed0bd617a48b7863f2329045684f82811ffd039e358831881b31c1400f86fe819f425c1b1817681771aa42df94f8813b08a4305823d1ccd02261178f3713f501fe08a8460808f15447e54007800e011c13d8481011201fc24280d901c21bdc37980d301be016c09b93311d8a3d4c0ee81668113011c003848104f61d1c0d881211ca101fe0909298808f001c02e84dd08f2121c394804a801b07dc0024007890a04dc00684dd075e4b5c23c8487026a04e469d908d23e206cc762804703ee51c40fb871105c2051c82281850e6e37f4003807f0112027411d8c56813b0f9c1f58e128113286c16b825280ff039c6578c4b02924572023c00d211a01fc09b91f10242196c180804a800f369c6888e151c4231646f580f9000d009e0fe8172801b02243a380890dee1bec01384db026a048409c813700fe0034822809d008e0b1a04ec4850a0e3f8411185c31b9207ac0cc8557278605e2006c48501123f8437b86fb004e136c23c8135024204e409b81b300fe003404e862f03d64b4a04ec07f036604dc09c8121026a121c23c84db004e022400684851fc21bdc374809d17ae49742e1409d827211e40908503090a3f8409a809d041e06f45b5409d9fc2059c6cf93c31be6319c86681791d81003628184851fc21bec374800d008e108c25e86590c8612142018147058e450c53d80cf01761b948bb809d02f3084c18a82168113009c243901c80ff04dc044807f026a04e40d981790306061c9cc848504c231b41208c450492093402f81f9043a4a6412740bb817637cc63390cd039632746ce8c43264a366a127c261202a01bc32c84030bde1b947e18c631bda32f470e8e2314360b54325424d836601fc044802704934b5c0fb8291064e012a120c381090a4c148104089866206ca03fc1b3066206cc09c8241026a05e40c1818700fe0b3424281470816092496b8cc5000a193437486fb011109265738bef17ba4c9458640899fc2172c316840b028e02241248601204e0f3c13b42498526)) (q (ReplayFast.packedGroup 6 0x1b34129862b0e223fb4a2b855908d6286407c8245029204bc52a80191476294a07cc25300da286416b80030d3627bc189809f822a020a036c2530c56000c8ea80830ab24bd4840888d1dea3bf4036808f13d243dc510408fa5ea222c3e4869b05ae5232036ca8321ee2812033c003008618ac38880d703ca058c129887b064a47542ac8145210211ac0d281f305ae1584303884119a6064c0a480cc80bf072c01a405b84a2423a021c84b0e8e012a016c00503ed007600e81cc800b1b34002871108da1ac434b802d1ee20b94021851b0d6211b4183829d022e13fc0bb808f204a1372021c51b000a1c4423686b102a21a5a016c51b0e2211b400286b10d2e15140a8400580ce252c28d8f71000600b4094812b0086067c2a292630009010e016851b08da016c021846d0e222b4c2438e4080874bec2ff85450c564714388804305820af49f981c303ba058402f903c80b711b428d8067005a04ac7b880f500b6140409480031296001600281b910e60092002c46d0a36019c016812b1ee203d402d80050a01016e7b88003129618ac27f87431ea64e6c8308265163209bc02e805b1dd20d342e6402d9ee2146c4a58067256e53042a2806d0e7200b2036c003004202ac07e402d81ea000c3888c7f0bd600b40ac40678c5604847af851b1ee24adca608f850bd60f542a28ab101ea001c1f991131f0a3e345d78d570e720b2a015c02b000500060008139013d0006000809f026e3832028c1f71c99000604f820b021a124400081a703ee353c68d8e4b09c201b40fb80511be203e43c78067026a3182036c1f7180e130488e806c834f3ef40864001800650547de8000821b027c0d38219000e4614a2b810d026e3db459742198416000c0d384e9013e2a3410c84e1026e35120d3c09f0416000c0d3823925323f0c05781a9043a3f0c05781a90486091c67442439f8602bc0d48497000e352c27081e51556090c4ff424789c22aac106910d04870d2c4e742398432027a10eca9902aa27e41a589c8843304dc705420b828e00ae04f92b3005508067b68439271e4a0a0fcc6830d2a1a24235834e83eb193402b415b9a7a000a0acd03f1aad026629590e9294e325200ec15b003a31d40ac8cf68057026401541e3800643a42ad81cd839a33ea059cefb0165061e0a38c950abe061c0e6cbe127dd061e0a3855f192a33ea005c00b030e000c191804a834312242284187828e002c7c681870642012a005c1cd0c8219340fb871128e247547c6800b01564e6c001409f813e068400141cd88b6117404241b9a0e631cc0dc41c1a02a094a0dcd1cd19e905be324800a82b700740ad816f18d5001639c8004809f013c552411f8156047a0dac55d15d1015608c87130a3e1f8402a888680b30a54351831100b106be758824f1d6505260fa81491d0245bc61983870caa1a1456b83188313094439940cb8d8e032a020c6130b0601020c2c5251fed023e01b808f091d05e638a888710fa2ee406893bd0dce07da0b6d12723ca3d4206fc0df063d05a634d90e082af081c0594101a5ea0972059c111019a02cc49d832b1cf24e2414f852b0201054e1128f368203094c4f489b30d36053416b92f5094a222ca488a04816704440fb8153020202cc7888dd1030a015455a8216820305047a040b383ee054c0888d5505360c8c79b84731ba206140598179244209ec66d8d8d1bfe39cc0808b3c82a7283408880cd1366094c97a8f3708e622142ff89f91d1a4adc786910d13ee115c0a6414f8d4640420a6c0cd13fe27e482b89f2828b020c03b4125834a289c50d90bd1451014e1878052824718b44c8411d8d62107a07fc241034900760b6801c807f132401f407380e606e207dced905da175412b40f78d7612b2078c51b0239038608c824280eb01d40a240dfa222070206ac0df01aa32f40ab8e0c81bf35bc647816f1aed036e8de8b5281ab056ca4240cb85361afa063c163062205ca062c2f319c102ce0c280d51ba10286366832b1fd900b6016857280a3031405080b300a2031c959812501ea33bc00140c781420012062c0b309b22eba059c0a1000e11cc02540a180a21bec0fb821d0c5606cc9fd800680f70a0410b4063849201da028c05109b2001a028d22103660cc4191804983ee012a017c0e101bd009603186d5009200c400780eb0d8e31046b08cf5004a031c01780050df21bec00f8d79039a082c07d83a920b601fc87e876d092e35dc02884d500f64794168405180a249ac64792131a6501fe8f1807f088d01ee14e8f0309a9018e01880eb18823584050800f0062358462080c701d6487c91082e11dc207e410c8d5f1ab2091c5bc87c3051501460b48a148093003c0188d6100a203ac0248c4100c601ec050c23924b6356203dca15191e0624041807a80c72d8403180b280a303ac00780311ac201240028c4116c21b5437c86fb0dea35e40e683a900a2028464781890167051423d8a168143082c50a824b1b0608e43bc8d590fee09c42d940518062003c6b0800501d61be46bc8b610dea007c375804901ea0adc1578d5f024602840f182471ae216848fe858b04e625ca024c00516c2051c02486eb003e1bd40da80f51aee053c157816f014247f46474049828e0014024800101e901260028c4116c228fc15b867f1abe036c1708d7925e24be410c8d711ab2) (ReplayFast.packedGroup 6 0x221441291d70206223436683310d620fdc51e802113e64fa417a875b14d50086007876314be001453285530c162702008c0210276020c0018071062e00444f9859f0122297c29e853714c65154532407180e20084001813b2016020c3058a1b029e29aa038c0110042000c39581f722020c8486c8089023201c44428e8d062e3c9c11b8e4a813f05a484f8082812303bc3ac87bb0c1618948728281044e4d8c85d8fe51efa225c11f92e70ea61db480b87a524a100860088323004101c609d81690121008601080111df6055c038944c804304ec00881111df6055c44d88970f721d4c01086a30bce05a44db85ad16410086008813b01221c742858020812304ec84f80630e3901f618b800280eb0c540ab40718d7a11cc5314011947a0c4400840678d5211c43898e4109b2146c0678198802328f409d801103fa286a008c06714c628f4295801114d63f7c52f85110a7e29949b48002802304ec30e801080cf019c038852b0a5e297c8358a6480e328f409d86bd0e62225c22c89c080cf28f409d8623002300444e040658c3a1aec0c4405f96ce0c942ad403d8e520cd200bc017000500ee1028172806b2bfc2dd86c306de128406c402d801a0d5c32a93d080330c3c8474017a64e0072007c0430032003c01e86cd005a005c934852b000600d404180b102d204044468fdd04a600ec0a68313022a0b5c5138a2303b2286a01dc6cd005a019493480b10a5618dc3888003220201140e3810301da07bc0c6803b206e049421a83d906aa15e45488a6903b22a8a01ac6cd005a005c93480830a56000c129869b25ea2214767803500be091409783c708ae41ec29286130802294c1aa80391fa900d603389ef006a4ebc22b85250c264e9a033c8851d9e017e18793590c2e289a01ec043003200f40074035806a292a01ec32f064a005c366802d01060c2c001803d00ce1ce40c2403d807a085c12992f5110a017c1108ecf21e5017e11382810c1622343dc823f04a6292c7f38a26807b00f4525860b04521394513403d8c16171c01aca3d03b2291200bc54f0d9a00b495f832504d2000c06980710156122c23583250e22131c03a400f8032010c04f80c105c6000c187807d0e7202e438880170cb220a40558f8d001d005e02f87110c6e01f439c80b5008a03041718003061e02e42a780170bfe0bd411680ab03b6024432a8af3274606fc996803d1d92401401a40918e7208b42ff87110c6e0114713809104e616649964091886a068200bc04500060c3c17180ad04f209d421980a723ca030c04880ab001e005c8608baf27ce07a2056c0450c9e2bcc300827d079e07bc011405f8e2218dc03e8739016a011406082e300060c3c05c86cd005a039c02f4045815a0114118864f04f1039e39c871115f2196441482f5045a02ac0ed8e0b002e018a02fc0c105c6000c187807d0e7202d405c86cd005a18dc07c82f5045a039c05581db1c06382c7038d9901fe018c1f1805e81f3000c18782e30156382c07f806301f244fc9d1827881f3000c1878c531fce094a073c7390e2217fc17a80ab037626a470594c500c644fc57980168173102c1ed84570a4a02ac7058e07089620d428a40b580fa153c06086cd005a02e4001407d80060304366802d2752061403e850b016a02e612981e502aa03340ae81a4816b4ea4366802d1fbe094c0f280cd027606940c9810507860a5434f8b3124461adc3e288770c0a06540f9407d8182000c18782e300e24ea4366802d030a000c0f28155019a04ec29880b880e31b34934802d0e22000c23580d300e2131c0558075a73648d40cd407181a61c449d486cd005a061431b80750c9a02d403e80710156144a05ac829023d01d69d481850d9a49a431b80750c9e1c0c21f83d32746047a03ac0e7016a02ac03a811e81cf1ac43428fdf087610fc998823b02d6173410d840c81a73f7c235871125d63e347c281b307060174069843f26620f4c07385cc818318dc06091d502c503060b187390a9e0304076c29b0d9a3adc10880f505c2441a060c73905360304182812b26a9030639c829b0a9e1b3431b85ed046608bc07680c10cbe109c97c80f525fd030632980c081db488407a9106818308bc3668d1f0762030458284eb141d02c62a786cd0c6e1c441e38457110e184c5128525240a50041b280b1298a3a1c0f680ed0cbe030458284fb141d03b655a91fe813f006431b90f102c6010c00c86cd005a09a443a806506163ea4295800303ca055423380cd0456462c09d80678a4a54b2016c02d282d006604f800300ce0c3c386804304a600640f281a501ae07540e78105235a0a5416b869f0a6a0f149b687d30fae3b3c42187570fba057c277867302fe0cfc2d494ff05ba06b410194c88033019c0218253013e000c187816900320a5416b80f901f6041407640fb94fe27fc9ad825f0546180c7c58a6481f3000c021825300ce0c3c04f8169003230643ef82d7068206ac0d6833f10f218ac38880f9020a24ac4968875065e4ea42ac849108d6052455286b715d903e6021800300ce027c0b48019052a03b6177808280330c3c5138a2111d6041429a80ed01f6185c511817101fe22144f4901727520064514409f80ce0b8c021806c80cf0014033406d805a012a033c0670086094c03680f9065e27bc185869b14320b5c04f40f980da))) (q (q (ReplayFast.packedGroup 6 0x1dc0d48efd041e0332007c003001e005c0f2815502c60c5c0828a57020e051200bc005001e43a40018017151a292c9c18317112e11640a2401793ea29149c18087112e08843a991a92365003e00290e9000605cc5558a9914b60c3c0298b45002222148d491ce8013001400182530d561a9c349800914b605cc5558a31052a46b435187d50fa63e047ee87c91122275c0088525023a421c55c83550c0615d434882a48013000c349800f0012004e03881e4801f289c4138a188013001400186930d46002400791a900220884304850d063a07f4808804e801f000c349800f062e209c529811b0025002635180030d260024008811d001e0c5c413888914a6004e5208c131ef62952007c00514962a8c1888c13009e07f2004c0050006182439088851d1a3b3c0048a4b2022013ca954009800a182439088851d1a20940018537036a40b408186730b621cc2002c0050086094a002c00f0c564ff4295802100261b34019869b0daa002400290550022017c31593fd0a5600cc34d86d500420024002905500221ae49408017111600b405988431432294c01c94fe802f2f0c940888d0036294c00b89d280371ee401e85610036005c9b58a188037271c4de8153186900160028a4b144e02cc0888f37139e161411282810d62270c0e58aa2801300cc0a38021000a0024495892d144e085418689ff00362a8c80b87b7139d006e01e800514fe18ac9fe852b0042124400986cd0066183c358802b05ea00bc552801b00220efc74b875b1119002631593fd0a56008400986cd00661a6c36a90550022002402fc6b1094a0d9c75781d305924884072400980be00cc010846705c61ae451480ab17860024697405f8042119c31593fd0a56004c01e80330d361c1c35c85610c06405c697888d11162884426881510de154ca9c829313d203a4515403380ee00cc14082270ec6035c313800503ca0f1438581a505ae20fc0f986b126a601ec0b1403380ee008400281e508ce1c2c35c86d50166058c0d280ab0d3e0b5c14a8009107a00cc3e285a52372220c0e2859303e500860108a230042017c0378a451392023c54886b1001e01ee088858480df00840028a8d00be1a7c16b800f0ec629e403789f9139208a4305909f011e223454893b30c1e1ac40bd8a9280df001454682a3061a435412f81c50c0600447578a9080bf00840aa40178a4a010c73c80b30656028408893af053e020400b81d7046a0e9a02bd0f91df240b201ec763001d00be5cc86130a4a079c04683a6805716d43f6906725f1007652290571495005e22f8b3680270cc4007400b80261aac00580bd1ea6001c29c87291ea61aac00187150d1211ec0f882f301ea2b7423e813d002e07d40b786fe802f007420180108027088c00580bd1ea6000c34a8efd02ce03d40c3400b800e212c005822301261122005c0070016212c874855b0d561c540098017007a0614363829b08f600440f88909003b04f46314017814e0a3c6624013800e002c425855b002618b43558715064201bca7c86550c8e1b8466240138016212c874855b0d560a6c1908729010a05e4891847b0b9200440588cc48017212c22e800b0cb2195c0db400b802643a42ad845708ba000c0038017003a2b7400580c4803b0af415986ab0e2a1b1c26380bb058201bca7c804101a210340614017a1d2156c00184fd01c63e6403d807f0266358a009c45d03ea015c32481b6800f001c00e9013040e136c07a855b21d200ac05a81e3002e00bc0fa8012802f108c00b402f8e2a0b0c89f80110c5a14b40178c630266009200ec323000e1c5400e87470dd21bcc37b80f50ab60b0c02f80b59f1a3e149598cc480bf43a42ad80030e2a017c17c82f30d2e11ec9cd801103ea0994058d13f274a2fec631405f802243a42ad800315ba07d489f8481090a318a00ec05f003901ee03d8062803b001c0588f5321d2007435580f5016a002c70040b1800e18b47ab805f1ea62ee4091801121d200bc058823d18c502c6316913f2976368a017c62d13522bfc100401d80be001c01781b2800f001c10380b1017a007405c80f502b502e605c8321261102e617980f50006001c9cd40b5a03a0e2200ec0bd040e03d400180b5000e007205ac20701ea02f401580b100064bf40a140b18de61ba423c873c815b2f0c0cb4091946206945118087144d02261e8854304cd01d683580d680e3209c0b14061834a3b440b14019820628c452d86a3003101068e891b50e0900fe03a8108805b055c4f7401f803e1bd4805803f0d46182c75688851d1a3b3c2f0804114aa00b480880028083402c77d80410e524404001801108ca040c8088fe3154900fe80581930e8e402c169801f0df601847c085e10fc60b7c37c86d50c5e18740b1822f1df6010414d832100060814064831715fa0d0413f8289050e06ac81b816d18be073c0ea81f5164200fc7d54061913e064c7b9803b1df600b60c5814b1ee5008e317914304e609f434a802d051a17fc1188061204a008a010d0af001d004609d8021002229c202dc6a300b5008602182530d36008484f89c08043010c129800f215e298c35c800514ca119c34d876314be0f14383888d111622144268843104a401c0108a690ac254e441e8a6b05264dec10b8e61138100860028a65001e1d8c52f83c5215e298c31593fd0a56) (ReplayFast.packedGroup 6 0x4430985251d0e02da013c007065a0554317851b0226525c0c8843101ae0efc2ff875b0325007600281550a5608348358026802f094c00b80111d2e22147468029003a000c85b909c803b00140148253002e00440038efb003a1bbc02c90cc803b3a5c4428ecf1d1a54ac00e402984a6005c0088e97110a3b3c74680070a3611b4014802b1df645ec295872d2a562902015c0050006026484e4029800a53cc0018099001d005e00b801b800a012200bc00504a6001c77d8055000642dc007c54b0105001e003800f01e2001400380170052003c00d802d284600ac4ed8a5b000a182c9ad8a3080571c1c312802b150e089ca7a8011005e199c33886bd213e17dc019402f8c4a509c12d869b03be0702015c113137a0f7c0de86091786142c008946128be1b44a918683005500b60028abf005a295454389d4805b051c01689d5000a2afc18a8625284e1a8c515402d800a01a455f400f800a00a400d8017000e000c0078abf005a295408c80830b3e07ec542402d800a2afc1ef86090c0600440398ab2801f1b4434e8005000e005c014802d005e296c041800f157100be002802d0232015404180111462089c017869d15720f7431381fb151500b600183130c4a00b4041859f006200cc017869d015a492435a909f04a622340b29014805f1b3c0174033948207245224031a70614f435e88990a96509c40a82530d3219ac01a402d950e020a014c0050036005c0038a070052508c4f7802d000626cc0028a0d070a1164a17889703924e0c4fc402d800a001c00b802913de283408989b3070a3fcca174029800a006c5038017141a001c0ab808300060c5c4f48ead110a3a349c1950713f207244fb401b800a005c00d8a0d0052000c18b8f27112e1d4c0418ead13d100a6002801b141a005c01683931365006e003801b26d2006c3108563002e001c0018313005200c48cf80830022089c140803921920f0478087bc8063001400380170036000c18980290c421c4c19a8031233a004495b85eb0be600e403c8095006500e60028a8b01ee2882019c199000a07dc6644031800a0cd4003801700060c4c014810320de00c42958033012a04ac65b4033800a2a2ca348a40806311c482f812b000a07840064029800a000ca2a81271d66150c0448eb1066a35bc06a8131264e00c200dc005000e006c014830b28460c4c1cc80028053006c00394f7000a001c07080050036188400b80070052296c002800304560f4495b8103280e3e044488a31000a473c83d810b002100a600283d10d76304c28d846d256e0264081946914a6286483d84ad0021006e00d8029000a000c2af8017000e00bc19a80df148229e460b8a20805f00140704029800a006c00183130abe32542c4800715322a2c04a83730052038419a40299c7a4954663401b800a005c003814701e2508c00d89451286296c54c8a31042a05d4129401b81e2044c31085630d763c1c44d8f5f256e00441df8609095a52f450c4017800a03340b980170052094a00bc007002e032c0b14017800a03341158173062a1894003851b00ee01ac129819913da040c7638150800f00140038049000a001c129802f002e00cc00d8aab1dca27fa019c0050d3600cc50689db14620c4c1138281213e000c4e1888b08e607140e5884315322ae435c90750b2500ce01f807c805f0014003825302e60334014c07728ba069200dc00505c6001c129869b002e006c50689db14620b5c08a401ba1fe3b94016855c802f001434d8899112e210c3a99103213e4a0403189db137241dc7f84007800a005c1719423000e1b54004801b019a00a400281730326033411582e328463c9c44b8ea700c100a600281731ef607fc00281730542069200dc01b0043101c7e5401b800a006c0238e6b03fa27a200dc3df0c12004430186d5009a3f2c0c08a28802f001c36a8009005a005c525800502c6296c36a8fcb0a5654a4784889700221d4c02691b2802f001c36a84730011001e36a8009001600fc00b802d0c4a001c03b89c9139e1af40438063235202b200bc0050daa002400582e32846005c00d89f913fe44340438f4d042e225c8d48753202e281200dc3df0c1200448d48bc2802f055410680cd0d7a21c40d24007801600b4312803f000e0794546860b0d7a4d743518a26800f00b414082270016005c0aa820d02c6069435e80071126226c3dc903303e62c842df86a929f23cdc1198f02802f002c016803f0c4a425400891a9015a081c754400b800a2aac54c846702e6276c005852b1f8e005c00882130786006c057832d10be221441284ed0206068c0d88359005206dc1e7843f03a2196469183288037001400b8213000a05cc4ed8a0d0c16006c1038a5a803700140b98b071461005e316943f04d6029480a85bb28424ef2005c00502e6276c1038a5b001646a455c91291461003e2ed8a30801700145558a9908ce05cc008821300ad0026002825300060024874855b001e002c0b98aab1532276c51886a320aa00448d48ab90ac20a6c77e8179141a060c545400b8012094c001801700162a3436b89ce801700141298009002e003c00581a921d2000c00d89c9062e0d2c30580ef13f21f8c1a1827f14461a8c8088afb1525006e1298009002e000c0a280872706143444b80110ea646a4924909e802f0014007800b21d2)) (q (ReplayFast.packedGroup 5 0x28c400380010daa002c004900d14b6180c001830f00b5003600280070016000436a8009001e225c3a9800d0006403405f8a1904a251a2007c00b00060c5c000800720164e0ca1d400d9d5a020a005c005000e3bec00080170b92136c00991a50d560cb4363805d087a005423d868f001a002c0ba862f008202ac9bc8037008a02348bb8011001e03fa00bc001000e004c196869508461a3c80581f90d8e1aac77d862f002e012c05584770df603ac8f792d08027001400380010d8e0cb477d80130032108c02580ab0dee1bec075809b03620ca45e881eb02fa008a00cc6ab002f0cb477d804b0156005ca7c85cb0caa0ca40754017865a0b7c37c80850652108c051802501ba4292009c005000e00040068175065a1aac77d85c909b653e400980932216138c15b85fd26ae02ac7e2855717e9004e00280070002172426d86ab29f20174363843d002a0034005817525520d94008800f034a0904048400f8002001c00f820900ee27244e790d320a90036002817520161b1c19686ab09b211ac07982fb021e036c7788d4d028204b409f819d004a02a4211826306fe0e32005c005000205d40038efb14b600840054001800a00040038efb00910006002800100262aac006817304a61a6c00780831462027c0088213011e222c02b8ab90f92210c33981948027001c806806c801f0014292800102e6094c0fb8007012e020c518836b011e2ae2006c005000600040b9852b001a3254a15851b05b2474ca6080110c120062006c0050a56000c000817304a607dc83590e915563f7c0068011042618242e38a5b010628c40479081157100362928f552032481410f8bc48003094c35a8017001e14ac009869b0002000c2ae8317001a41ac7ef8aa50c3a509c041400d800a000c29f852b28560b64520805914410006002800d001e14ac00b80071df64da40a5832d01e60c4409580008027003c00b800700264da417d81fe802700142958003007614fc03a400f802e094c003800f0036000c84e889b1fba004c03b825313f642040c981a528ea07ca009c017001e006c001801d0025006e0028253000e3bec0b180c701160cb4028400f800e003c77d801a801f094c0078002803b005c12993690006003c129801726d2000c84e88990f92146c003801d0642096200ec25302c6069434f824c802f00141298017003a009c0018317213a225c78d8ea70052146c23680e10cca058c081886100ed00a6002815503ee07942ad805100520f141e180d717720042014c003000e161c1908162804f001400b801d04a6001c77d8163018e0cb487f80511136009c0f28557031e02bc0c980772792) (q (ReplayFast.packedGroup 2 0x2954515829503fa06bc29f8a84801f00140078011800a001c00086d5001600248068083002228c452d8ab91642071404e40118016000436a8009001a019c00580830c160004003900b000649248088ab2801b001400086d500160024003800d201a28c452d801115722c840e2809d01050046002800d001f) (ReplayFast.packedGroup 1 0xa000c0d2800700021b540058009201a058c0b9900b00ca064a001c001000e402c36a800b0012000c006900d00221a8400783171826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31094 : (runProg 6 (evenMask 217) (s31094,get4 s31094 0) p31094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h86 h91 h96 h106 h112 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s31094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z5289,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,(R (R Z6568 u30 30) u64 64),Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z7731 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z3866,Z228,Z228⟩,⟨(R u32 Z1184 32),Z5731,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6921,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z4396 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z6046,Z1497,Z1497⟩,⟨Z2342,Z7212,Z2342,Z2342⟩,Z3100⟩,⟨⟨Z738,(R (R Z4972 u48 48) u112 112),Z738,Z738⟩,⟨Z1796,Z6374,Z1796,Z1796⟩,⟨Z2607,(R Z7460 u64 64),Z2607,Z2607⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2003,Z6658,Z2003,Z2003⟩,⟨(R u53 Z2819 53),(R Z7755 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z310,(R Z4052 u86 86),Z310,Z310⟩,⟨Z1290,Z5810,Z1290,Z1290⟩,⟨Z2210,(R Z6958 u64 64),Z2210,Z2210⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4552,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u91 Z1590 91),Z6174,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u78 Z2384 78),(R Z7277 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3183 u30 30)⟩,⟨⟨Z754,(R (R Z5037 u48 48) u112 112),Z754,Z754⟩,⟨(R u4 Z1833 4),(R Z6453 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,(R (R Z7530 u30 30) u64 64),Z2663,Z2663⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3776,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1101 u30 30),(R (R Z5535 u48 48) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2028,(R Z6783 u30 30),Z2028,Z2028⟩,⟨(R u120 Z2893 120),Z7783,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4136 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1384 91),(R (R Z5850 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2238,Z7002,Z2238,Z2238⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R (R Z4668 u48 48) u112 112),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6250,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2423 u48 48),(R Z7342 u64 64),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3260⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),(R Z6494 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2704 120),(R Z7643 u30 30),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3543⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3806,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1160,Z5660,Z1160,Z1160⟩,⟨(R u120 Z2072 120),(R Z6855 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2909 120),(R Z7826 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4244,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5986,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2299,Z7173,Z2299,Z2299⟩,Z3076⟩,⟨⟨Z718,Z4732,Z718,Z718⟩,⟨Z1744,(R Z6312 u30 30),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7424 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩,⟨⟨(R Z938 u27 27),(R Z5185 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1933,(R Z6542 u30 30),Z1933,Z1933⟩,⟨(R u53 Z2735 53),(R Z7686 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z5295 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,Z6602,Z1976,Z1976⟩,⟨(R u53 Z2761 53),(R Z7736 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3875,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1196 32),(R (R Z5736 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6931 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z621 u14 14),Z4472,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6061 u30 30),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2347,(R Z7247 u64 64),Z2347,Z2347⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z742,(R (R Z4995 u48 48) u112 112),Z742,Z742⟩,⟨Z1808,Z6394,Z1808,Z1808⟩,⟨Z2613,(R Z7478 u64 64),Z2613,Z2613⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2009,Z6682,Z2009,Z2009⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7760 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z321,Z4076,Z321,Z321⟩,⟨(R (R Z1314 u10 10) u30 30),(R (R Z5821 u48 48) u112 112),(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨Z2219,Z6976,Z2219,Z2219⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4620,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1594,Z6190,Z1594,Z1594⟩,⟨(R u78 Z2394 78),(R Z7289 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3209⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R u4 Z1838 4),Z6462,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2674,(R Z7568 u30 30),Z2674,Z2674⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3786,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z5558,Z1135,Z1135⟩,⟨Z2034,(R Z6828 u64 64),Z2034,Z2034⟩,⟨(R u120 Z2897 120),Z7791,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1389 91),Z5856,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,(R Z7008 u64 64),Z2242,Z2242⟩,(R u121 Z3036 121)⟩,⟨⟨Z706,Z4676,Z706,Z706⟩,⟨(R u65 Z1689 65),Z6266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R (R Z7361 u30 30) u64 64),Z2441,Z2441⟩,(R u120 Z3301 120)⟩,⟨⟨Z875,(R (R (R Z5158 u48 48) u86 86) u112 112),Z875,Z875⟩,⟨(R u117 Z1903 117),Z6514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2709 120),(R Z7648 u30 30),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3830,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1165,(R (R Z5687 u48 48) u112 112),Z1165,Z1165⟩,⟨(R u57 Z2102 57),Z6901,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),(R Z7832 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R Z4284 u90 90),Z493,Z493⟩,⟨(R Z1469 u30 30),Z5994,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z7179,Z2318,Z2318⟩,Z3084⟩,⟨⟨Z722,(R Z4919 u86 86),Z722,Z722⟩,⟨(R u106 Z1752 106),Z6326,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3372⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1941,(R Z6550 u30 30),Z1941,Z1941⟩,⟨(R u117 Z2739 117),(R Z7691 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z5302,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6622,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7740 u30 30) u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z3879,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5796 u48 48) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2189,Z6937,Z2189,Z2189⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z628 78),Z4504,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1557 32),Z6070,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z7253 u30 30),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z746,Z5011,Z746,Z746⟩,⟨Z1816,(R Z6409 u30 30),Z1816,Z1816⟩,⟨Z2639,(R Z7502 u30 30),Z2639,Z2639⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3743,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2014,(R Z6698 u64 64),Z2014,Z2014⟩,⟨(R u117 Z2843 117),(R Z7766 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z328,(R (R Z4096 u48 48) u112 112),Z328,Z328⟩,⟨(R u91 Z1372 91),Z5837,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2224,Z6983,Z2224,Z2224⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u78 Z687 78),Z4628,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 Z1598 91),Z6206,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2414,Z7296,Z2414,Z2414⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z786 78),Z5055,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1854 68),Z6478,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2691 u56 56),(R (R Z7596 u30 30) u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3793,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1150,Z5565,Z1150,Z1150⟩,⟨(R (R Z2054 u48 48) u56 56),Z6835,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 Z2901 120),Z7805,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4184 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1393 91),(R Z5914 u30 30),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2266 u42 42),(R Z7021 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z710,Z4691,Z710,Z710⟩,⟨(R u65 Z1703 65),Z6282,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2445,Z7379,Z2445,Z2445⟩,Z3323⟩,⟨⟨Z888,(R Z5167 u86 86),Z888,Z888⟩,⟨(R u117 Z1911 117),(R Z6530 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2722 53),Z7655,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3839,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,(R (R Z5692 u48 48) u112 112),Z1175,Z1175⟩,⟨(R u121 Z2121 121),Z6906,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),(R Z7842 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4296 u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1473,Z6010,Z1473,Z1473⟩,⟨Z2322,Z7190,Z2322,Z2322⟩,Z3089⟩,⟨⟨Z729,(R (R Z4930 u48 48) u112 112),Z729,Z729⟩,⟨Z1779,Z6342,Z1779,Z1779⟩,⟨Z2560,(R Z7446 u30 30),Z2560,Z2560⟩,Z3378⟩,⟨⟨Z956,Z5234,Z956,Z956⟩,⟨Z1954,(R Z6557 u30 30),Z1954,Z1954⟩,⟨(R u117 Z2743 117),(R Z7704 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1992,Z6642,Z1992,Z1992⟩,⟨(R u117 Z2787 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z303,Z3883,Z303,Z303⟩,⟨(R u57 Z1254 57),(R (R Z5801 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z6944,Z2198,Z2198⟩,Z2946⟩,⟨⟨(R u78 Z635 78),(R (R Z4528 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1567,Z6094,Z1567,Z1567⟩,⟨(R u106 Z2380 106),Z7262,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z750,Z5028,Z750,Z750⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,(R Z7522 u30 30),Z2659,Z2659⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3750,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5416 u90 90),Z1088,Z1088⟩,⟨Z2024,Z6728,Z2024,Z2024⟩,⟨(R u117 Z2847 117),Z7776,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,⟨(R u91 Z1377 91),(R (R Z5842 u48 48) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2234,(R Z6995 u30 30),Z2234,Z2234⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R (R Z4656 u48 48) u112 112),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u32 Z1612 32),Z6226,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2418,Z7304,Z2418,Z2418⟩,Z3247⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R Z6490 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2696,(R Z7626 u64 64),Z2696,Z2696⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R (R Z5570 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2060,(R Z6844 u30 30),Z2060,Z2060⟩,⟨(R u120 Z2905 120),Z7812,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4212,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1410,Z5970,Z1410,Z1410⟩,⟨(R u106 Z2271 106),Z7031,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3072⟩,⟨⟨Z714,Z4708,Z714,Z714⟩,⟨Z1735,Z6302,Z1735,Z1735⟩,⟨(R Z2449 u112 112),(R Z7401 u30 30),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3339⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R (R Z5176 u48 48) u86 86) u112 112),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1919,(R Z6537 u30 30),Z1919,Z1919⟩,⟨(R u53 Z2728 53),(R Z7672 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3859,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,(R (R Z5718 u48 48) u112 112),Z1179,Z1179⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6914,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2927 57),(R Z7851 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4380,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,(R Z6026 u64 64),Z1485,Z1485⟩,⟨Z2328,Z7198,Z2328,Z2328⟩,Z3096⟩,⟨⟨Z734,(R (R (R Z4945 u48 48) u90 90) u112 112),Z734,Z734⟩,⟨Z1789,Z6358,Z1789,Z1789⟩,⟨Z2585,(R Z7451 u30 30),Z2585,Z2585⟩,Z3385⟩,⟨⟨Z970,(R (R Z5278 u48 48) u112 112),Z970,Z970⟩,⟨Z1963,(R Z6562 u30 30),Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z7719,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),Z5291,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z6582,Z1972,Z1972⟩,⟨(R u53 Z2758 53),(R Z7733 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3868,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1187 32),(R (R Z5732 u48 48) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2176 106),Z6923,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2933 121)⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨Z1498,Z6050,Z1498,Z1498⟩,⟨Z2344,(R Z7226 u64 64),Z2344,Z2344⟩,Z3101⟩,⟨⟨Z739,Z4973,Z739,Z739⟩,⟨Z1802,Z6378,Z1802,Z1802⟩,⟨Z2608,Z7471,Z2608,Z2608⟩,Z3425⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3732,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1018,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1018,Z1018⟩,⟨Z2005,Z6662,Z2005,Z2005⟩,⟨(R u53 Z2820 53),(R Z7756 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,⟨(R Z1310 u30 30),(R (R Z5817 u48 48) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2212,(R Z6970 u64 64),Z2212,Z2212⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z680 78),(R (R Z4596 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1591 91),Z6178,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u106 Z2391 106),Z7280,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3205⟩,⟨⟨Z755,(R (R Z5039 u48 48) u112 112),Z755,Z755⟩,⟨(R u4 Z1834 4),(R Z6454 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z7534,Z2665,Z2665⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3778,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1102 u30 30),Z5536,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2029,(R Z6796 u30 30),Z2029,Z2029⟩,⟨(R u120 Z2894 120),Z7784,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4144 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1386 91),(R (R Z5851 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,Z7003,Z2239,Z2239⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z698 78),(R (R Z4669 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6253 u30 30),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2438,(R Z7352 u64 64),Z2438,Z2438⟩,Z3263⟩,⟨⟨Z859,(R Z5135 u86 86),Z859,Z859⟩,⟨(R u53 Z1879 53),Z6502,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2705 120),(R Z7644 u30 30),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3547⟩⟩,⟨⟨⟨Z175,Z3808,Z175,Z175⟩,⟨Z1161,(R (R Z5673 u48 48) u112 112),Z1161,Z1161⟩,⟨(R Z2078 u112 112),Z6860,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2910 120),Z7827,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4252,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,(R Z5989 u30 30),Z1447,Z1447⟩,⟨Z2302,Z7176,Z2302,Z2302⟩,(R Z3077 u64 64)⟩,⟨⟨Z719,(R Z4907 u86 86),Z719,Z719⟩,⟨(R u106 Z1746 106),Z6314,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7425,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩,⟨⟨Z940,(R Z5186 u86 86),Z940,Z940⟩,⟨Z1935,(R Z6545 u30 30),Z1935,Z1935⟩,⟨(R u53 Z2736 53),(R Z7687 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z5296 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,Z6606,Z1977,Z1977⟩,⟨(R u53 Z2762 53),(R Z7737 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3876,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1205 u56 56),(R (R Z5737 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6934,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z622 u14 14),(R (R Z4488 u48 48) u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1553,(R Z6062 u30 30),Z1553,Z1553⟩,⟨Z2348,(R Z7248 u30 30),Z2348,Z2348⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z743,Z5003,Z743,Z743⟩,⟨Z1813,(R Z6398 u64 64),Z1813,Z1813⟩,⟨Z2623,Z7483,Z2623,Z2623⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R u53 Z1038 53),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2010,(R Z6686 u64 64),Z2010,Z2010⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7762 u30 30) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z322,Z4080,Z322,Z322⟩,⟨(R u91 Z1368 91),(R (R Z5822 u48 48) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2220,Z6979,Z2220,Z2220⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4621 u48 48) u112 112),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1595,(R Z6193 u30 30),Z1595,Z1595⟩,⟨Z2401,(R Z7291 u64 64),Z2401,Z2401⟩,Z3211⟩,⟨⟨(R u32 Z764 32),Z5046,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u68 Z1848 68),Z6466,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,(R Z7577 u64 64),Z2675,Z2675⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3787,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R (R Z5559 u48 48) u112 112),Z1137,Z1137⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6829 u30 30),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 Z2898 120),(R Z7793 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1390 91),Z5861,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2250,(R Z7015 u64 64),Z2250,Z2250⟩,(R u121 Z3037 121)⟩,⟨⟨Z707,Z4683,Z707,Z707⟩,⟨(R u65 Z1692 65),Z6270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2442,Z7365,Z2442,Z2442⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z882,(R Z5160 u86 86),Z882,Z882⟩,⟨(R u117 Z1905 117),Z6518,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2710 120),(R Z7649 u30 30),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1167,(R (R Z5688 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6902,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),Z7835,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4285 u48 48) u90 90) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1470 u30 30),Z5998,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z7184,Z2319,Z2319⟩,Z3085⟩,⟨⟨Z723,(R Z4920 u86 86),Z723,Z723⟩,⟨(R u106 Z1755 106),Z6330,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7434 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3373⟩,⟨⟨(R u91 Z948 91),(R Z5207 u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1942,(R Z6553 u30 30),Z1942,Z1942⟩,⟨(R u117 Z2740 117),(R Z7693 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z5306,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1985,(R Z6626 u64 64),Z1985,Z1985⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7742 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z281,Z3880,Z281,Z281⟩,⟨Z1235,(R (R Z5797 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2191,Z6940,Z2191,Z2191⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z629 78),Z4508,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1561 32),Z6074,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7254 u30 30),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z747,Z5021,Z747,Z747⟩,⟨Z1817,(R Z6410 u30 30),Z1817,Z1817⟩,⟨Z2645,(R Z7511 u64 64),Z2645,Z2645⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3745,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5407 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2018,(R Z6706 u64 64),Z2018,Z2018⟩,⟨(R u117 Z2844 117),(R (R Z7767 u30 30) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z329,Z4100,Z329,Z329⟩,⟨(R u91 Z1373 91),(R (R Z5838 u48 48) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2228,Z6988,Z2228,Z2228⟩,Z2999⟩,⟨⟨(R u78 Z688 78),Z4640,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1599,Z6210,Z1599,Z1599⟩,⟨Z2415,(R Z7297 u30 30),Z2415,Z2415⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z5066 u48 48) u86 86) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u68 Z1857 68),Z6482,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2692 u56 56),Z7614,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3794,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R (R Z5566 u48 48) u112 112),Z1151,Z1151⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6839 u30 30),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 Z2902 120),Z7806,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4188 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R Z2267 u48 48),Z7024,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z711,Z4692,Z711,Z711⟩,⟨Z1706,Z6286,Z1706,Z1706⟩,⟨Z2446,(R Z7382 u64 64),Z2446,Z2446⟩,Z3331⟩,⟨⟨Z894,(R (R (R Z5172 u48 48) u86 86) u112 112),Z894,Z894⟩,⟨(R u117 Z1913 117),(R Z6533 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z7657,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3841,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,Z5696,Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R Z6907 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z7845 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4308 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1476,Z6014,Z1476,Z1476⟩,⟨Z2323,Z7191,Z2323,Z2323⟩,Z3090⟩,⟨⟨Z731,Z4932,Z731,Z731⟩,⟨Z1782,(R Z6346 u64 64),Z1782,Z1782⟩,⟨Z2576,(R Z7448 u30 30),Z2576,Z2576⟩,Z3380⟩,⟨⟨(R u91 Z958 91),(R (R Z5251 u48 48) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1957,(R Z6558 u30 30),Z1957,Z1957⟩,⟨(R u117 Z2744 117),Z7706,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,Z6646,Z1995,Z1995⟩,⟨Z2806,(R Z7749 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z304,Z3884,Z304,Z304⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5806,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2202,(R Z6945 u64 64),Z2202,Z2202⟩,(R u57 Z2947 57)⟩,⟨⟨Z639,Z4536,Z639,Z639⟩,⟨Z1568,(R Z6098 u64 64),Z1568,Z1568⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7264 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z751,(R (R Z5029 u48 48) u112 112),Z751,Z751⟩,⟨(R u4 Z1827 4),Z6442,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z7523 u30 30),Z2660,Z2660⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5417 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2025,(R Z6730 u64 64),Z2025,Z2025⟩,⟨(R u117 Z2848 117),Z7778,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,⟨(R u91 Z1378 91),(R (R Z5844 u48 48) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2235,(R Z6997 u30 30),Z2235,Z2235⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z694 78),(R (R Z4664 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1614 32),(R Z6230 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2419,Z7305,Z2419,Z2419⟩,Z3257⟩,⟨⟨(R u65 Z843 65),(R Z5107 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),(R Z6491 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2697 120),(R Z7629 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R (R Z5571 u48 48) u112 112),Z1156,Z1156⟩,⟨(R u120 Z2062 120),(R Z6845 u30 30),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2906 120),Z7819,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4228 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1412 32),Z5974,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u106 Z2282 106),(R Z7033 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3073 u64 64)⟩,⟨⟨Z715,Z4724,Z715,Z715⟩,⟨(R Z1736 u42 42),Z6306,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2450 u112 112),Z7407,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3341⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z5177 u48 48) u86 86) u112 112),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1924,(R Z6538 u30 30),Z1924,Z1924⟩,⟨(R u53 Z2729 53),(R Z7677 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3860,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1180,Z5722,Z1180,Z1180⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6916 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z555 4),Z4392,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,Z6034,Z1487,Z1487⟩,⟨Z2330,Z7199,Z2330,Z2330⟩,Z3097⟩,⟨⟨Z735,(R Z4947 u90 90),Z735,Z735⟩,⟨Z1790,(R Z6361 u30 30),Z1790,Z1790⟩,⟨Z2598,(R (R Z7452 u30 30) u64 64),Z2598,Z2598⟩,Z3386⟩,⟨⟨(R u4 Z973 4),Z5280,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,(R (R Z6565 u30 30) u64 64),Z1965,Z1965⟩,⟨(R u117 Z2749 117),(R Z7722 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R Z5292 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,(R Z6597 u64 64),Z1974,Z1974⟩,⟨(R u53 Z2759 53),(R Z7734 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3873,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1190 32),(R (R Z5733 u48 48) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6928,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u121 Z2934 121)⟩,⟨⟨Z615,Z4412,Z615,Z615⟩,⟨Z1499,Z6054,Z1499,Z1499⟩,⟨Z2345,(R Z7228 u30 30),Z2345,Z2345⟩,Z3102⟩,⟨⟨Z740,Z4976,Z740,Z740⟩,⟨Z1803,Z6382,Z1803,Z1803⟩,⟨Z2610,(R Z7473 u64 64),Z2610,Z2610⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5385 u90 90),Z1023,Z1023⟩,⟨Z2007,Z6666,Z2007,Z2007⟩,⟨(R u53 Z2821 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z316,(R Z4060 u90 90),Z316,Z316⟩,⟨(R (R Z1311 u10 10) u30 30),(R (R Z5818 u48 48) u112 112),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2215,(R Z6972 u30 30),Z2215,Z2215⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z681 78),Z4604,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1592 91),Z6182,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7282 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3206⟩,⟨⟨Z756,(R (R Z5040 u48 48) u112 112),Z756,Z756⟩,⟨(R u4 Z1836 4),(R Z6456 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z7556 u64 64),Z2666,Z2666⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3780,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1129,(R (R Z5552 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2030,Z6798,Z2030,Z2030⟩,⟨(R u120 Z2895 120),(R Z7786 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4148 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1387 91),(R (R Z5852 u48 48) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,Z7005,Z2240,Z2240⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z702 78),(R (R Z4671 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1659,(R Z6254 u30 30),Z1659,Z1659⟩,⟨Z2439,(R Z7353 u30 30),Z2439,Z2439⟩,(R u120 Z3292 120)⟩,⟨⟨Z864,(R Z5137 u86 86),Z864,Z864⟩,⟨(R u53 Z1885 53),Z6506,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,(R Z7645 u30 30),Z2706,Z2706⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R Z5680 u48 48) u112 112),Z1163,Z1163⟩,⟨Z2083,Z6871,Z2083,Z2083⟩,⟨(R u120 Z2911 120),(R Z7829 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4260 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5990 u30 30),Z1461,Z1461⟩,⟨Z2310,Z7177,Z2310,Z2310⟩,(R Z3078 u64 64)⟩,⟨⟨Z720,(R (R (R Z4914 u48 48) u86 86) u112 112),Z720,Z720⟩,⟨(R u106 Z1749 106),Z6318,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7428,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3357⟩,⟨⟨(R Z941 u27 27),(R Z5190 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1937,(R Z6546 u30 30),Z1937,Z1937⟩,⟨(R u117 Z2737 117),(R Z7688 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z5297 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1979,Z6614,Z1979,Z1979⟩,⟨(R u53 Z2763 53),(R Z7738 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3877,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u120 Z1215 120),(R (R Z5789 u48 48) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6935,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z623 u14 14),Z4492,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1555 32),(R Z6064 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2356,(R Z7250 u30 30),Z2356,Z2356⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z744,Z5004,Z744,Z744⟩,⟨Z1814,Z6402,Z1814,Z1814⟩,⟨Z2634,(R Z7485 u64 64),Z2634,Z2634⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2012,Z6690,Z2012,Z2012⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7763 u30 30),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z323,Z4088,Z323,Z323⟩,⟨(R u91 Z1369 91),Z5829,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2221,(R Z6981 u64 64),Z2221,Z2221⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R (R Z4623 u48 48) u112 112),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u91 Z1596 91),(R Z6194 u30 30),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2412,(R Z7292 u64 64),Z2412,Z2412⟩,(R Z3232 u64 64)⟩,⟨⟨(R u32 Z766 32),Z5048,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u68 Z1851 68),Z6470,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2689 u56 56),(R Z7587 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3789,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1141,Z5560,Z1141,Z1141⟩,⟨(R Z2052 u48 48),Z6831,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 Z2899 120),(R Z7795 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4172 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1391 91),Z5862,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2252,Z7018,Z2252,Z2252⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z708,Z4688,Z708,Z708⟩,⟨(R u65 Z1698 65),Z6274,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z7367,Z2443,Z2443⟩,Z3317⟩,⟨⟨Z885,(R Z5164 u86 86),Z885,Z885⟩,⟨(R u117 Z1907 117),Z6521,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2716,(R Z7650 u30 30),Z2716,Z2716⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1169,(R (R Z5690 u48 48) u112 112),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6904,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),Z7837,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z515,(R (R (R Z4287 u48 48) u90 90) u112 112),Z515,Z515⟩,⟨(R Z1471 u30 30),Z6002,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z7185,Z2320,Z2320⟩,Z3086⟩,⟨⟨Z724,Z4923,Z724,Z724⟩,⟨(R Z1761 u66 66),Z6334,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3375⟩,⟨⟨(R u91 Z952 91),Z5223,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1944,(R Z6554 u30 30),Z1944,Z1944⟩,⟨(R u117 Z2741 117),(R Z7694 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z5311,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1986,Z6630,Z1986,Z1986⟩,⟨(R u117 Z2784 117),(R Z7744 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z301,Z3881,Z301,Z301⟩,⟨(R u57 Z1242 57),(R (R Z5799 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6942,Z2194,Z2194⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z633 78),Z4512,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1562 32),Z6078,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R Z7256 u30 30) u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z748,(R (R Z5022 u48 48) u112 112),Z748,Z748⟩,⟨Z1818,Z6418,Z1818,Z1818⟩,⟨Z2649,Z7518,Z2649,Z2649⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3746,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5409 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2021,(R Z6710 u64 64),Z2021,Z2021⟩,⟨(R u117 Z2845 117),(R (R Z7768 u30 30) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z330,Z4104,Z330,Z330⟩,⟨(R u91 Z1374 91),(R (R Z5840 u48 48) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2230,(R Z6991 u64 64),Z2230,Z2230⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4648,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R Z1603 u96 96),Z6214,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2416,Z7298,Z2416,Z2416⟩,Z3237⟩,⟨⟨Z811,(R Z5072 u86 86),Z811,Z811⟩,⟨(R u68 Z1859 68),Z6486,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2693 120),(R Z7617 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3795,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R (R Z5567 u48 48) u112 112),Z1153,Z1153⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6840 u30 30),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 Z2903 120),(R Z7807 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4192 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1406 32),Z5962,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7026 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3052⟩,⟨⟨Z712,Z4700,Z712,Z712⟩,⟨Z1712,Z6294,Z1712,Z1712⟩,⟨Z2447,(R Z7394 u64 64),Z2447,Z2447⟩,Z3335⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z5173 u48 48) u86 86) u112 112),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u117 Z1914 117),(R Z6534 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R Z7659 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,Z5697,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6908,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7848 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z4312 u90 90),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1481,Z6018,Z1481,Z1481⟩,⟨Z2325,(R Z7192 u30 30),Z2325,Z2325⟩,Z3091⟩,⟨⟨Z732,Z4936,Z732,Z732⟩,⟨Z1787,Z6350,Z1787,Z1787⟩,⟨Z2581,(R Z7449 u30 30),Z2581,Z2581⟩,Z3382⟩,⟨⟨(R u91 Z961 91),Z5257,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1961,(R Z6560 u30 30),Z1961,Z1961⟩,⟨(R u117 Z2745 117),Z7708,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R Z5357 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1998,(R Z6652 u64 64),Z1998,Z1998⟩,⟨(R u53 Z2817 53),(R Z7751 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z306,Z3885,Z306,Z306⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5808,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2207,(R Z6949 u30 30),Z2207,Z2207⟩,(R u57 Z2948 57)⟩,⟨⟨Z641,Z4544,Z641,Z641⟩,⟨Z1569,(R Z6100 u64 64),Z1569,Z1569⟩,⟨Z2382,Z7274,Z2382,Z2382⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z752,Z5035,Z752,Z752⟩,⟨(R u4 Z1828 4),(R Z6448 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R Z7527 u30 30),Z2661,Z2661⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1098 u30 30),(R (R Z5525 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2026,Z6767,Z2026,Z2026⟩,⟨(R u120 Z2890 120),Z7779,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4124 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1379 91),(R (R Z5845 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2236,(R Z6998 u30 30),Z2236,Z2236⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z4665 u48 48) u112 112),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u32 Z1623 32),Z6234,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2420,(R Z7306 u64 64),Z2420,Z2420⟩,Z3258⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R Z6492 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2699 120),(R Z7633 u30 30),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1157,Z5576,Z1157,Z1157⟩,⟨(R u120 Z2066 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2907 120),Z7821,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4232,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1413 32),Z5978,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7035 u64 64),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R Z3074 u64 64)⟩,⟨⟨Z716,Z4727,Z716,Z716⟩,⟨(R Z1737 u42 42),(R Z6309 u30 30),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2451 u112 112),Z7408,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3351⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R Z5181 u86 86),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨Z1929,(R Z6540 u30 30),Z1929,Z1929⟩,⟨(R u53 Z2731 53),(R Z7681 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3861,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,Z5724,Z1181,Z1181⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6917,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4393 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z6038,Z1495,Z1495⟩,⟨Z2334,Z7200,Z2334,Z2334⟩,Z3098⟩,⟨⟨Z736,(R Z4951 u90 90),Z736,Z736⟩,⟨Z1792,(R Z6362 u30 30),Z1792,Z1792⟩,⟨Z2601,Z7457,Z2601,Z2601⟩,Z3388⟩,⟨⟨(R u4 Z976 4),Z5284,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,(R (R Z6566 u30 30) u64 64),Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z7728,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R Z5293 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,(R Z6600 u64 64),Z1975,Z1975⟩,⟨(R u53 Z2760 53),(R Z7735 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,Z3874,Z251,Z251⟩,⟨(R u32 Z1193 32),(R (R Z5735 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6929,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u121 Z2936 121)⟩,⟨⟨Z619,Z4420,Z619,Z619⟩,⟨(R u78 Z1536 78),Z6058,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2346,(R Z7237 u64 64),Z2346,Z2346⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z741,Z4978,Z741,Z741⟩,⟨Z1805,Z6386,Z1805,Z1805⟩,⟨Z2611,Z7476,Z2611,Z2611⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2008,Z6678,Z2008,Z2008⟩,⟨(R u53 Z2822 53),(R Z7759 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z317,Z4068,Z317,Z317⟩,⟨(R (R Z1313 u10 10) u30 30),(R (R Z5820 u48 48) u112 112),(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨Z2216,Z6973,Z2216,Z2216⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z682 78),Z4616,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1593,Z6186,Z1593,Z1593⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7287,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3207⟩,⟨⟨Z757,(R (R Z5041 u48 48) u112 112),Z757,Z757⟩,⟨(R u4 Z1837 4),Z6457,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z7562,Z2668,Z2668⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,Z5556,Z1134,Z1134⟩,⟨Z2031,(R Z6819 u30 30),Z2031,Z2031⟩,⟨(R u120 Z2896 120),(R Z7790 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,Z7006,Z2241,Z2241⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z705,(R (R Z4672 u48 48) u112 112),Z705,Z705⟩,⟨(R u1 Z1663 1),Z6262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,(R Z7359 u30 30),Z2440,Z2440⟩,(R u120 Z3295 120)⟩,⟨⟨Z869,(R (R (R Z5141 u48 48) u86 86) u112 112),Z869,Z869⟩,⟨(R u117 Z1900 117),Z6510,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,(R Z7647 u30 30),Z2707,Z2707⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,Z5684,Z1164,Z1164⟩,⟨(R u57 Z2095 57),Z6878,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R Z7831 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4268 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1464,(R Z5992 u30 30),Z1464,Z1464⟩,⟨Z2316,(R Z7178 u30 30),Z2316,Z2316⟩,Z3083⟩,⟨⟨Z721,(R Z4916 u86 86),Z721,Z721⟩,⟨Z1750,Z6322,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7431,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3359⟩,⟨⟨(R Z942 u27 27),(R Z5191 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1939,(R Z6549 u30 30),Z1939,Z1939⟩,⟨(R u117 Z2738 117),(R Z7690 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z5298,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z6618,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7739 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z269 78),Z3878,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u120 Z1218 120),Z5795,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2183 106),(R Z6936 u30 30),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z627 78),Z4496,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1556 32),Z6065,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7252 u30 30),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z745,(R (R Z5005 u48 48) u112 112),Z745,Z745⟩,⟨Z1815,Z6406,Z1815,Z1815⟩,⟨Z2635,(R Z7487 u64 64),Z2635,Z2635⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,Z6694,Z2013,Z2013⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7765 u30 30) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z327,Z4092,Z327,Z327⟩,⟨(R u91 Z1370 91),Z5831,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2222,(R Z6982 u30 30),Z2222,Z2222⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u78 Z686 78),(R (R Z4624 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1597 91),Z6202,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2413,Z7295,Z2413,Z2413⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5049,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u68 Z1853 68),Z6474,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,(R Z7588 u30 30),Z2690,Z2690⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3791,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1146,Z5563,Z1146,Z1146⟩,⟨(R Z2053 u56 56),Z6833,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2900 120),Z7803,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4180 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1392 91),Z5867,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7019,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 Z3039 121)⟩,⟨⟨Z709,Z4689,Z709,Z709⟩,⟨(R u65 Z1700 65),Z6278,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,(R Z7369 u64 64),Z2444,Z2444⟩,Z3319⟩,⟨⟨Z887,(R (R (R Z5165 u48 48) u86 86) u112 112),Z887,Z887⟩,⟨(R u117 Z1909 117),Z6526,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3837,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1172,(R (R Z5691 u48 48) u112 112),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6905,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2919 57),(R Z7841 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4288 u48 48) u90 90) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1472 u30 30),Z6006,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R Z7187 u64 64),Z2321,Z2321⟩,Z3088⟩,⟨⟨Z725,Z4925,Z725,Z725⟩,⟨Z1765,Z6338,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7444 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3376⟩,⟨⟨(R u91 Z954 91),(R (R Z5228 u48 48) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1945,(R Z6556 u30 30),Z1945,Z1945⟩,⟨(R u117 Z2742 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z5312,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,Z6634,Z1990,Z1990⟩,⟨(R u117 Z2785 117),(R Z7745 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z302,Z3882,Z302,Z302⟩,⟨(R u57 Z1253 57),(R (R Z5800 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,Z6943,Z2196,Z2196⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z634 78),Z4524,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1563 32),Z6082,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 Z2379 106),Z7261,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3158⟩,⟨⟨Z749,Z5024,Z749,Z749⟩,⟨(R u4 Z1822 4),Z6422,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z7519,Z2658,Z2658⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3749,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5411 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2023,(R Z6712 u64 64),Z2023,Z2023⟩,⟨(R u117 Z2846 117),(R Z7775 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z332,Z4112,Z332,Z332⟩,⟨(R u91 Z1375 91),(R (R Z5841 u48 48) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2233,(R Z6992 u30 30),Z2233,Z2233⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4652 u48 48) u112 112),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u32 Z1611 32),Z6222,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2417,Z7303,Z2417,Z2417⟩,Z3243⟩,⟨⟨(R u1 Z814 1),(R (R Z5076 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z6489 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R Z7622 u64 64),Z2694,Z2694⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1154,(R (R Z5569 u48 48) u112 112),Z1154,Z1154⟩,⟨(R u120 Z2059 120),(R Z6842 u30 30),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2904 120),Z7810,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4200,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1407 32),Z5966,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2270 106),(R Z7030 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3060⟩,⟨⟨Z713,Z4704,Z713,Z713⟩,⟨(R Z1734 u42 42),Z6298,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2448 u112 112),(R Z7396 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3337⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R (R Z5175 u48 48) u86 86) u112 112),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u117 Z1917 117),(R Z6536 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),(R Z7666 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3858,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,Z5717,Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z6913,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2926 57),(R Z7850 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4376,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1484,Z6022,Z1484,Z1484⟩,⟨Z2326,Z7193,Z2326,Z2326⟩,Z3095⟩,⟨⟨Z733,(R Z4938 u90 90),Z733,Z733⟩,⟨Z1788,Z6354,Z1788,Z1788⟩,⟨Z2582,(R Z7450 u30 30),Z2582,Z2582⟩,Z3384⟩,⟨⟨Z966,(R (R Z5261 u48 48) u112 112),Z966,Z966⟩,⟨Z1962,(R Z6561 u30 30),Z1962,Z1962⟩,⟨(R u117 Z2747 117),(R Z7717 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z5362 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2001,Z6654,Z2001,Z2001⟩,⟨(R u53 Z2818 53),(R (R Z7753 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z307,Z3886,Z307,Z307⟩,⟨(R u121 Z1279 121),Z5809,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2208,Z6956,Z2208,Z2208⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z651 u73 73),Z4548,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1573,Z6170,Z1573,Z1573⟩,⟨(R u78 Z2383 78),Z7275,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z753,(R (R Z5036 u48 48) u112 112),Z753,Z753⟩,⟨(R u4 Z1831 4),Z6450,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,(R Z7528 u30 30),Z2662,Z2662⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3775,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1100 u30 30),Z5531,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2027,Z6770,Z2027,Z2027⟩,⟨(R u120 Z2892 120),(R Z7781 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4128 u86 86) u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1381 91),(R (R Z5846 u48 48) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,(R (R Z7000 u30 30) u64 64),Z2237,Z2237⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R (R Z4667 u48 48) u112 112),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6238,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2421,(R Z7333 u30 30),Z2421,Z2421⟩,Z3259⟩,⟨⟨(R u65 Z849 65),(R Z5114 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6493 u30 30),Z1871,Z1871⟩,⟨(R u120 Z2703 120),(R Z7642 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3805,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R Z5656 u48 48) u112 112),Z1158,Z1158⟩,⟨(R u120 Z2068 120),Z6851,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2908 120),(R Z7822 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4243,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1429 91),Z5982,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2295,(R Z7036 u64 64),Z2295,Z2295⟩,(R Z3075 u64 64)⟩,⟨⟨Z717,Z4728,Z717,Z717⟩,⟨(R u106 Z1743 106),(R Z6310 u30 30),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2452 u112 112),(R Z7413 u30 30),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3352⟩,⟨⟨Z917,(R Z5182 u86 86),Z917,Z917⟩,⟨Z1931,(R Z6541 u30 30),Z1931,Z1931⟩,⟨(R u53 Z2732 53),(R Z7684 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3615⟩⟩,⟨⟨⟨Z225,Z3864,Z225,Z225⟩,⟨Z1182,(R (R Z5725 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u106 Z2173 106),Z6920,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z4395 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z6042,Z1496,Z1496⟩,⟨Z2336,(R Z7201 u64 64),Z2336,Z2336⟩,Z3099⟩,⟨⟨Z737,Z4971,Z737,Z737⟩,⟨Z1793,Z6370,Z1793,Z1793⟩,⟨Z2602,Z7458,Z2602,Z2602⟩,Z3422⟩,⟨⟨(R u4 Z978 4),(R (R Z5285 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,(R (R Z6567 u30 30) u64 64),Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z7729 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31094 ok31094)
