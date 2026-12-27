import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s31418 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 12550758563) (lf 1080983766396960858) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 9371909871923351961676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 1153040261929697302) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 9297942734051098345516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832787653) (lf 9372063005305799114848) (lf 14832787653) (lf 14832787653)) (node (lf 132507191877809) (lf 1153018272636338212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1252013892092182534) (lf 1144008871808172039) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16711622825) (lf 8264979110216524578862) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 1130525564609478712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 8191345264005464424508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11208532131) (lf 981886982274367546) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 9371909858729212428340) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025212121) (lf 7305649321597894688782) (lf 123710025212121) (lf 123710025212121)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1117015861950873696) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845455) (lf 9298239989218691383372) (lf 16040845455) (lf 16040845455)) (node (lf 2056363) (lf 1153040262198132762) (lf 2056363) (lf 2056363))) (node (node (lf 11610988683) (lf 3449251) (lf 11610988683) (lf 11610988683)) (node (lf 12550840499) (lf 9297996777246626889772) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1130525561656688652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958515) (lf 1153018272770555942) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 1035923578652311557) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 8486466139891008454702) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1130525565414785092) (lf 14832853197) (lf 14832853197)) (node (lf 68727329366109) (lf 140753058463806) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12148121765) (lf 1144016568389681157) (lf 12148121765) (lf 12148121765)) (node (lf 5973286981) (lf 9150666023434607001652) (lf 5973286981) (lf 5973286981)) (node (lf 15906709701) (lf 1153035863346249742) (lf 15906709701) (lf 15906709701)) (lf 3260687))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 1135033558995271782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206733) (lf 8855473100950141190230) (lf 15101206733) (lf 15101206733)) (node (lf 1941677) (lf 101159230963744) (lf 1941677) (lf 1941677))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 8265123224305089069100) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130517866014703642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 140749300023344) (lf 8121131061) (lf 8121131061))) (node (node (lf 1794203) (lf 918833285130780679) (lf 1794203) (lf 1794203)) (node (lf 16980091061) (lf 8855473078959908634670) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701911) (lf 1152999579327774732) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902398014) (lf 1153043564893814872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782949) (lf 1135019264605519877) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 8486466146488078221370) (lf 6107537483) (lf 6107537483)) (node (lf 135805189808295) (lf 990895278289027092) (lf 135805189808295) (lf 135805189808295)) (lf 3211553))) (node (node (node (lf 1187975) (lf 3375457) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 1144050653250650117) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 1044942872669356064) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 918828887084204039) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 9372026947921477763116) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 120952923586592) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 7969930289725995352120) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966546583) (lf 1116991672695062580) (lf 14966546583) (lf 14966546583)) (node (lf 945866985711370435) (lf 9297996781644673400884) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17114587351) (lf 140746884104204) (lf 17114587351) (lf 17114587351)) (lf 141304224751841)) (node (node (lf 15637749925) (lf 1117010363385823237) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 8855473085556978401338) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803303) (lf 8191102048734865047574) (lf 136905372803303) (lf 136905372803303)) (lf 3506477)))) (node (node (node (node (lf 286727) (lf 3506491) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 1135026961187028997) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 9150566957436944203852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 1153043560464629782) (lf 811083) (lf 811083))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 8264952087519248678956) (lf 11879702673) (lf 11879702673)) (node (lf 14497235140) (lf 9372026979807314968678) (lf 14497235140) (lf 14497235140)) (node (lf 141303419314353) (lf 8191237164420267802660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429659287) (lf 837765197262700590) (lf 14429659287) (lf 14429659287)) (node (lf 34638710399003) (lf 9297996778346138517550) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 936852083230507068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315055288) (lf 140750776483902) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 801734203301724323) (lf 1008908580038639674) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 127008023060679) (lf 9150566944242804670516) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345490641) (lf 1153012773601722382) (lf 141302345490641) (lf 141302345490641)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1144037459110920197) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159822) (lf 9372081008709192351820) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389533805) (lf 846766893925957664) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 3375485) (lf 13758505101) (lf 13758505101)) (node (lf 1466531) (lf 8265060173910305767468) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 16844587028) (lf 135804653084887) (lf 135804653084887)) (node (lf 811091) (lf 999890383050096678) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 1080959577141149742) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 9371909855430677545006) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 1130525566220091472) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050138345532) (lf 1153042464039993412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 56628003266595) (lf 963882479369502796) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047159881) (lf 9372062981116543303732) (lf 7047159881) (lf 7047159881)) (node (lf 15839592644) (lf 999881586956746772) (lf 15839592644) (lf 15839592644)) (lf 3277077))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 1117024657909678192) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948553) (lf 9150666042126304673878) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 140749836845088) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 102263507337223) (lf 2214731791) (lf 2214731791)) (node (lf 103366241173668) (lf 9298140892434703007788) (lf 103366241173668) (lf 103366241173668)) (node (lf 53332287348761) (lf 140754333941786) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147495) (lf 8117504237917893689392) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 981883683739484212) (lf 12550627475) (lf 12550627475)) (node (lf 12685090993) (lf 9150666020136072118318) (lf 12685090993) (lf 12685090993)) (node (lf 15101321435) (lf 792710503452639244) (lf 15101321435) (lf 15101321435)) (node (lf 9445881521099734106334) (lf 1153049062854688862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288670245) (lf 1144026463994478597) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 9371909862027747311674) (lf 13758980235) (lf 13758980235)) (node (lf 1108016365720617126) (lf 990899676335603732) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195173))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1144052852273938437) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 9372026973210245202010) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 999913472794427424) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 1035922479140667397) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 6862999539014284247086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885001) (lf 17180680224) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 8560280143281303289912) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122056126677134) (lf 1135006071204577332) (lf 122056126677134) (lf 122056126677134)) (node (lf 1459208065340948484) (lf 8265060178308352278580) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 53332690051153) (lf 1153040261258608652) (lf 53332690051153) (lf 53332690051153)) (lf 141303956250849)) (node (node (lf 8560118009301034123428) (lf 1135024762768031830) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 9150666026733141884986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 8191183113528157863958) (lf 136904835915945) (lf 136904835915945)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 1144034161046044762) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027382927) (lf 8855446073854818779212) (lf 14027382927) (lf 14027382927)) (node (lf 1958125) (lf 8191093043734633545754) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3391859) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9371756731943835041836) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 9298276037806919712880) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445818464107210014896) (lf 1153035864822644772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429642899) (lf 963865986695086126) (lf 14429642899) (lf 14429642899)) (node (lf 94905178115550791936065562) (lf 8265060175009817395246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 999902478013808700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 1044949469739221054) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 1035930177937129530) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503909063) (lf 8855446060660679245876) (lf 15503909063) (lf 15503909063)) (node (lf 141302345441489) (lf 1153018271159943182) (lf 141302345441489) (lf 141302345441489)) (lf 3178765))) (node (node (node (lf 303109) (lf 3440973) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 1080990361923141637) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 9150566962934502342742) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 999890383049900064) (lf 8389500973) (lf 8389500973))) (node (node (lf 1215980696489771014) (lf 3473789) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 17181925396) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 8560226090190170095654) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1135002771930857479) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9150566940944269787182) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 140754334449752) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606910140) (lf 8191327260602071187536) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11342766243) (lf 1008918475643289676) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 8265060181606887161914) (lf 15638012103) (lf 15638012103)) (node (lf 15839297700) (lf 101158828113940) (lf 15839297700) (lf 15839297700)) (lf 3211543))) (node (node (node (lf 204807) (lf 3342681) (lf 204807) (lf 204807)) (node (lf 61027123585063) (lf 1135039056553410672) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085556937) (lf 9372062999808240975958) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 999902477677985824) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 139646903238663) (lf 3288473613) (lf 3288473613)) (node (lf 16577405079) (lf 9150593961442522431532) (lf 16577405079) (lf 16577405079)) (node (lf 12691792317210438467608) (lf 138001057775648) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 8191327243009885143088) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607387) (lf 1008905279020367879) (lf 14832607387) (lf 14832607387)) (node (lf 12617973936) (lf 9372080992216517935150) (lf 12617973936) (lf 12617973936)) (node (lf 1843423) (lf 140746883858444) (lf 1843423) (lf 1843423)) (lf 141304359002361)) (node (node (lf 7046832169) (lf 981902375437156438) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 9150566947541339553850) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 999917870841004052) (lf 66528037642281) (lf 66528037642281)) (lf 3162407))) (node (node (node (lf 1253521) (lf 3211625) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 6641611587432091074604) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8855473106447699329120) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 999917870841004064) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5570256915) (lf 1080958477495304236) (lf 5570256915) (lf 5570256915)) (node (lf 1515689) (lf 8264952088618760306734) (lf 1515689) (lf 1515689)) (node (lf 9150593986187843141784) (lf 140754334040102) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543862660726840) (lf 1153030368875036732) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122056126677134) (lf 1144013270459334708) (lf 122056126677134) (lf 122056126677134)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 53332689952801) (lf 140747017977870) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171700960)) (node (node (lf 3959808043) (lf 1144031962022789206) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 9372062984415078187066) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712016073) (lf 999881586957074454) (lf 16712016073) (lf 16712016073)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 1080987064797626464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 8855473095452583051340) (lf 13624729743) (lf 13624729743)) (node (lf 2056431) (lf 1153024869035114522) (lf 2056431) (lf 2056431))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 8264979109117012951084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 138001326563388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818463007429755056) (lf 8560289139485441769508) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410071) (lf 981880382318559239) (lf 3825410071) (lf 3825410071)) (node (lf 1126003273486385306) (lf 9298077843139431333934) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718605901) (lf 140754334220348) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 140751984590910) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499043) (lf 1116994970222804999) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 8855473082258443518004) (lf 5436416071) (lf 5436416071)) (node (lf 1153045214430691536) (lf 140747018321934) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3326221))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 1117019159478976517) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 8855446079352376918102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177933) (lf 990888681219162144) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187983) (lf 3383707) (lf 1187983) (lf 1187983)) (node (lf 33538661720085) (lf 8855401020266358947884) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 1153022671488221232) (lf 2056371) (lf 2056371))) (node (node (lf 1270064574753816586) (lf 1144009971924451374) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548461) (lf 8855446057362144362542) (lf 1548461) (lf 1548461)) (node (lf 16980353229) (lf 140754334498910) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1153043564356943952) (lf 2089087) (lf 2089087))) (node (node (lf 15503515811) (lf 1080976068271767559) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 9298077849736501100602) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 17180131348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195163))) (node (node (node (lf 335889) (lf 3473755) (lf 335889) (lf 335889)) (node (lf 91277957880799342247591950) (lf 1144046255808168048) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132506252353737) (lf 9298167939321234718810) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 120952453578784) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 837764092583575557) (lf 5436219409) (lf 5436219409)) (node (lf 135252279705766) (lf 9298194935630231552044) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564384969) (lf 107758783856672) (lf 14564384969) (lf 14564384969)) (node (lf 2040055) (lf 1153043562209460272) (lf 2040055) (lf 2040055))) (node (node (lf 14765490330) (lf 1080962875541815348) (lf 14765490330) (lf 14765490330)) (node (lf 140750106329264) (lf 8264979113515059462196) (lf 140750106329264) (lf 140750106329264)) (node (lf 17114587355) (lf 8191147079233580695564) (lf 17114587355) (lf 17114587355)) (lf 17249067257)) (node (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 8855446063959214129210) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 1153006177068728342) (lf 16175145191) (lf 16175145191)) (lf 3326247))) (node (node (node (lf 1646745) (lf 3359083) (lf 1646745) (lf 1646745)) (node (lf 62125695688721) (lf 8043564137036567134252) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569923) (lf 9150666047623862812768) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363561) (lf 1044957166320730144) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243006692703223812) (lf 1135001673023848492) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 9371756733043346669614) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 140749300326448) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956299961) (lf 1153035866433257532) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 158336117121040) (lf 963872583764852794) (lf 158336117121040) (lf 158336117121040)) (node (lf 1679557) (lf 8486466143189543338036) (lf 1679557) (lf 1679557)) (node (lf 53332287299617) (lf 792711602964267022) (lf 53332287299617) (lf 53332287299617)) (lf 3260675)) (node (node (lf 11611234443) (lf 1008926172358901850) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 8486466156383682871372) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 8191246163922941165590) (lf 909421) (lf 909421)) (lf 3227961))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 12550758539) (lf 1117012562409111557) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 8265123241897275113548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 8191345243114743496726) (lf 1007727) (lf 1007727))) (node (node (lf 1812062219) (lf 3375473) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 7527082324569524437036) (lf 11879702701) (lf 11879702701)) (node (lf 14832836805) (lf 9372081019704308629600) (lf 14832836805) (lf 14832836805)) (node (lf 141303419347177) (lf 6936804524210208047140) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777027746147745798) (lf 810743599498428462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 8486340039101441851438) (lf 16711622809) (lf 16711622809)) (node (lf 104576584816600607743361050) (lf 103360737296444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136904835801273) (lf 1153042463503122492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 981886979388424199) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 8265123228703135580212) (lf 13490512067) (lf 13490512067)) (node (lf 141302345490653) (lf 7969732108252646506510) (lf 141302345490653) (lf 141302345490653)) (lf 3383707))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1135030259721961477) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159878) (lf 9372026965513663807564) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1663147) (lf 1153043560733065242) (lf 1663147) (lf 1663147))) (node (node (lf 13758472331) (lf 3473785) (lf 13758472331) (lf 13758472331)) (node (lf 12148170915) (lf 9371783753541599313964) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 140754333827084) (lf 122610110882003) (lf 122610110882003)) (node (lf 974947) (lf 8560118003799113007142) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 1035923578652311559) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 8855401021365870575662) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 140754334302278) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 8191291225207982391364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 1144016568860000314) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 9298239976024551850036) (lf 7047028805) (lf 7047028805)) (node (lf 15906709669) (lf 1153040261392826382) (lf 15906709669) (lf 15906709669)) (lf 3178773))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1144040757645852677) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 9150621006130030886998) (lf 16174948557) (lf 16174948557)) (node (lf 16980484301) (lf 936849882931986464) (lf 16980484301) (lf 16980484301))) (node (node (lf 1433743) (lf 3539327) (lf 1433743) (lf 1433743)) (node (lf 846777897163571364) (lf 8486484153190006341676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1777753) (lf 990876587061379098) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 1153029268558086192) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 918833289090400308) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 9150620984139798331438) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 140746883760140) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544365527102) (lf 8560289170271767347292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670247) (lf 1135019265209892940) (lf 3288670247) (lf 3288670247)) (node (lf 1679563) (lf 8855401027962940342330) (lf 1679563) (lf 1679563)) (node (lf 1108016365787996358) (lf 140750105313300) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3244321))) (node (node (node (lf 1253511) (lf 3408225) (lf 1253511) (lf 1253511)) (node (lf 131403384938639) (lf 1144050653720461432) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151171) (lf 9371981937213971415130) (lf 5839151171) (lf 5839151171)) (node (lf 16040911023) (lf 140750642249760) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 963864887183458348) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119913) (lf 9298276000423524368428) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272265) (lf 138003473989664) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 8191291218610912624696) (lf 2023655) (lf 2023655))) (node (node (lf 14966546575) (lf 1135006070465789957) (lf 14966546575) (lf 14966546575)) (node (lf 1613893) (lf 9371783757939645825076) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 8191237151226128269324) (lf 2089183) (lf 2089183)) (lf 17249050873)) (node (node (lf 12416589993) (lf 1117010364258517078) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 9150620990736868098106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 1153012774138593302) (lf 132506789404873) (lf 132506789404873)) (lf 3522861)))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 1135026961187028999) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989003) (lf 9298140910026889052236) (lf 14966989003) (lf 14966989003)) (node (lf 811051) (lf 1153049058022850582) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 8855247897879028072492) (lf 16174686383) (lf 16174686383)) (node (lf 14765670596) (lf 9298276032309361573990) (lf 14765670596) (lf 14765670596)) (node (lf 132506789224625) (lf 8191246171619522560036) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429659287) (lf 918829990421299246) (lf 14429659287) (lf 14429659287)) (node (lf 33539064422427) (lf 9371783754641110941742) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675162) (lf 1130517868296405052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531562716496056) (lf 972891874627551294) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 1035930175722176517) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 9298140896832749518900) (lf 14430036163) (lf 14430036163)) (node (lf 123709890961617) (lf 6789194530728616263694) (lf 123709890961617) (lf 123709890961617)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1144037459580928096) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065127054) (lf 8265123247394833252438) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584194637) (lf 990882084149297184) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 1466515) (lf 8855355984270085161004) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 103360737280020) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 140748628934694) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 1116988373152940039) (lf 14563877015) (lf 14563877015)) (node (lf 1548475) (lf 8265123225404600696878) (lf 1548475) (lf 1548475)) (node (lf 15101305037) (lf 140751447810128) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 8191345269503022563398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10846892702916925472774) (lf 963882479503720524) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 15839592612) (lf 140747554865172) (lf 15839592612) (lf 15839592612)) (lf 3293461))) (node (node (node (lf 1630343) (lf 3211609) (lf 1630343) (lf 1630343)) (node (lf 61027123601455) (lf 1117024658043895920) (lf 61027123601455) (lf 61027123601455)) (node (lf 16175079633) (lf 9298239994716249522262) (lf 16175079633) (lf 16175079633)) (node (lf 7584211047) (lf 936852081955274784) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 126452897726469) (lf 3288473615) (lf 3288473615)) (node (lf 103366442524836) (lf 9371927868729675431980) (lf 103366442524836) (lf 103366442524836)) (node (lf 66526426882073) (lf 137999849668640) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 8191291214212866113584) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 981883683873701940) (lf 12550627467) (lf 12550627467)) (node (lf 17248526521) (lf 9298239972726016966702) (lf 17248526521) (lf 17248526521)) (node (lf 15101321431) (lf 76969974956044) (lf 15101321431) (lf 15101321431)) (lf 1153061709118619886)) (node (node (lf 3825541157) (lf 1144026464464650316) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 999906875724562452) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 1253509) (lf 3408231) (lf 1253509) (lf 1253509)) (node (lf 1071953480082866318) (lf 1144052852743716988) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1761491) (lf 9298276025712291807322) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 1044949469739221024) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262794264) (lf 7527082325669036064814) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711884953) (lf 17181925408) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 8560289150480558047288) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14899429526) (lf 1144013269854748677) (lf 14899429526) (lf 14899429526)) (node (lf 13490495683) (lf 8486421107193269551156) (lf 13490495683) (lf 13490495683)) (node (lf 53332690051105) (lf 8191345237617185357836) (lf 53332690051105) (lf 53332690051105)) (lf 17249018097)) (node (node (lf 1400875) (lf 1135024762163740679) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9298239979323086733370) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712081641) (lf 8117414151631694954518) (lf 16712081641) (lf 16712081641)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 1144034160575987719) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845521) (lf 9150593979034708475980) (lf 16040845521) (lf 16040845521)) (node (lf 2056429) (lf 8191102050933888303130) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3424627) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 7527109346167288709164) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 9372063014101892137072) (lf 52232775721031) (lf 52232775721031)) (node (lf 8892402629997261095088) (lf 8117540260117842952228) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1761431) (lf 963865983540641799) (lf 1761431) (lf 1761431)) (node (lf 94905178124557991190806554) (lf 8486421103894734667822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 1130525564877914172) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 140751447654462) (lf 1007707) (lf 1007707))) (node (node (lf 10773096719422698307588) (lf 1080966172666970119) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466154191170060422) (lf 9150593965840568942644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 1153022669206519822) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195149))) (node (node (node (lf 565253) (lf 3457357) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 1080990363332509798) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 9298140915524447191126) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 96761184387104) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 8043744281021662281772) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 137998775877654) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 1153040263003439142) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707987) (lf 1135002772669693998) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 9298140893534214635566) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 1130525567025397852) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606779068) (lf 1153040265822011472) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11745435815) (lf 1008918475777507404) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 8486421110491804434490) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 103358119804948) (lf 1892455) (lf 1892455)) (lf 3227927))) (node (node (node (lf 335879) (lf 3359067) (lf 335879) (lf 335879)) (node (lf 61026049777679) (lf 1144046255204073477) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 9372081014206750490710) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 140750105313312) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 810742494416699397) (lf 5435957261) (lf 5435957261)) (node (lf 12013854871) (lf 9298167914032467279916) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 103360737280032) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 1153040263674527792) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832607373) (lf 1008905281637974068) (lf 14832607373) (lf 14832607373)) (node (lf 17181409464) (lf 7527109350565335220276) (lf 17181409464) (lf 17181409464)) (node (lf 17114603743) (lf 1153012773467504652) (lf 17114603743) (lf 17114603743)) (lf 141304359002353)) (node (node (lf 7046897705) (lf 981902375571374166) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 9298140900131284402234) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960348811304) (lf 140752253059092) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3211559))) (node (node (node (lf 1384593) (lf 3228009) (lf 1384593) (lf 1384593)) (node (lf 26941189365801) (lf 6862972516317008347180) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 9150621011627589025888) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 140751984590880) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 1080958476085460999) (lf 10403111059) (lf 10403111059)) (node (lf 1515673) (lf 8855247898978539700270) (lf 1515673) (lf 1515673)) (node (lf 1794139) (lf 846773493613166640) (lf 1794139) (lf 1794139)) (node (lf 13872496542763149099064) (lf 7969930291925018607676) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 158331889188880) (lf 918836583665713157) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758963909) (lf 9371864822732938641460) (lf 13758963909) (lf 13758963909)) (node (lf 53332555800657) (lf 6051207674188580175886) (lf 53332555800657) (lf 53332555800657)) (lf 3162371)) (node (node (lf 11745468587) (lf 1144031961552699399) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 9372080998813587701818) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016041) (lf 140747555192854) (lf 16712016041) (lf 16712016041)) (lf 3522869)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 1080987063388209159) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966939791) (lf 9298194953222417596492) (lf 14966939791) (lf 14966939791)) (node (lf 1958091) (lf 140747823628314) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 8486340038001930223660) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 137998104789004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 6789194543922755797030) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 981880385338818606) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 9371864819434403758126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057741) (lf 120952923586622) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056411) (lf 999920069864292414) (lf 2056411) (lf 2056411))) (node (node (lf 11611185315) (lf 1135009369000722437) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 9150620987438333214772) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 1153029266276384782) (lf 843875) (lf 843875)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1117019160485757030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 9150593984532266614870) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177901) (lf 999895880608120864) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 9150548925446248644652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 140754333909014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 7231970450385677025328) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 837768490630152197) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 9150593962542034059310) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 140754334580840) (lf 1826911) (lf 1826911)) (node (lf 69826438225983) (lf 1153049061915164752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15503581351) (lf 1117004865827602437) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 9371864826031473524794) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 140749299908628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244315))) (node (node (node (lf 598033) (lf 3490139) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 1135043453861691397) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353681) (lf 9371954915616207143002) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 122052099424288) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 9731956877) (lf 9731956877)) (node (lf 135252279705750) (lf 9371981911925203976236) (lf 135252279705750) (lf 135252279705750)) (node (lf 16711885015) (lf 138001863180320) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 1153049059767681072) (lf 17114783975) (lf 17114783975))) (node (node (lf 120958896783500) (lf 1080962875676033076) (lf 120958896783500) (lf 120958896783500)) (node (lf 4765294659) (lf 8486340042399976734772) (lf 4765294659) (lf 4765294659)) (node (lf 1827035) (lf 1153018271025725452) (lf 1827035) (lf 1827035)) (lf 17249067249)) (node (node (lf 15637749927) (lf 1080981567239487574) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 9150593969139103825978) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712016103) (lf 999881586956828694) (lf 16712016103) (lf 16712016103)) (lf 3375405))) (node (node (node (lf 1646761) (lf 3391851) (lf 1646761) (lf 1646761)) (node (lf 62125695672337) (lf 8264925065921484406828) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 9298240000213807661152) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 140752387293216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182836929063844724740) (lf 1135001673158066220) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 7527109347266800336942) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 140754334122032) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775325369) (lf 8117540273311982485564) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1297089471455625232) (lf 963872580610506759) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 8855401024664405458996) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 936826793187606542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 11745452195) (lf 1035947767908483077) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 8855401037858544992332) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 8191291199919214952470) (lf 893027) (lf 893027)) (lf 3277113))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 90119) (lf 90119)) (node (lf 6862972516324592599178) (lf 1117012563281772634) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 8486484170782192386124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 1153042460952985622) (lf 909387) (lf 909387))) (node (node (lf 5033385995) (lf 3408241) (lf 5033385995) (lf 5033385995)) (node (lf 132503030849709) (lf 7896017206044386557996) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960776290500) (lf 9150666050922397696102) (lf 120960776290500) (lf 120960776290500)) (node (lf 141303419347121) (lf 8117396144929766834212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1252047977019793414) (lf 837765192095219717) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1531963) (lf 8855274920576303972398) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 882808887701962812) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315186392) (lf 1153043563014766652) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013838499) (lf 981886982408585274) (lf 12013838499) (lf 12013838499)) (node (lf 14430052551) (lf 8486484157588052852788) (lf 14430052551) (lf 14430052551)) (node (lf 123710025179345) (lf 1153011674090078222) (lf 123710025179345) (lf 123710025179345)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 1135030260326170720) (lf 103915460059277) (lf 103915460059277)) (node (lf 999913480043151502) (lf 9298276018015710412876) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1126030764565676202) (lf 1153049058291286042) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 846754801915494414) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 8191201136722760400934) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 1080959577006932014) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 9150548926545760272430) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810651) (lf 1130522267685158992) (lf 1810651) (lf 1810651)) (node (lf 14020088513050675347516) (lf 1153035866970128452) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 1144016568389681159) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 9372026952319524274228) (lf 5973352521) (lf 5973352521)) (node (lf 15637979301) (lf 1153043559927758862) (lf 15637979301) (lf 15637979301)) (lf 3195157))) (node (node (node (lf 1171591) (lf 3424599) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 1144040757645852679) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 9298194958719975735382) (lf 14027432081) (lf 14027432081)) (node (lf 16980484269) (lf 972878680487821344) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 95666437472263) (lf 1187857) (lf 1187857)) (node (lf 103366442524850) (lf 8855419034664868462636) (lf 103366442524850) (lf 103366442524850)) (node (lf 53332287348809) (lf 1130525562596212762) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 1153030368069730352) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 963869285229969460) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 9298194936729743179822) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 8191029985643268849676) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 1153043565162250332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541159) (lf 1135019264605519879) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 9150548933142830039098) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365787996326) (lf 17180377108) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3277089))) (node (node (node (lf 1384583) (lf 3490145) (lf 1384583) (lf 1384583)) (node (lf 792729753094504590) (lf 1144050653250650119) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5839151123) (lf 9150666044325327929434) (lf 5839151123) (lf 5839151123)) (node (lf 2089199) (lf 972891874627551264) (lf 2089199) (lf 2089199))) (node (node (lf 14027202705) (lf 1008900880973791237) (lf 14027202705) (lf 14027202705)) (node (lf 66524279119897) (lf 9372062976718496792620) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711950553) (lf 138003608223776) (lf 16711950553) (lf 16711950553)) (node (lf 2023639) (lf 8191327247407931654200) (lf 2023639) (lf 2023639))) (node (node (lf 14966513807) (lf 1135006071070359604) (lf 14966513807) (lf 14966513807)) (node (lf 11953832472922519257092) (lf 7896125296833490157620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 8191291194421656813580) (lf 1843297) (lf 1843297)) (lf 17249050865)) (node (node (lf 15637815465) (lf 1117010364392734806) (lf 15637815465) (lf 15637815465)) (node (lf 100344237589254090412032012) (lf 9298194943326812946490) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 8191147084731138834454) (lf 132506789404841) (lf 132506789404841)) (lf 3359023)))) (node (node (node (node (lf 155659) (lf 3162431) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 1135026961925505114) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415695) (lf 9371927886321861476428) (lf 14027415695) (lf 14027415695)) (node (lf 614443) (lf 999883785980084250) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 9150395803058917769260) (lf 11879686313) (lf 11879686313)) (node (lf 14765719748) (lf 9372063008604333998182) (lf 14765719748) (lf 14765719748)) (node (lf 141303419117745) (lf 8117504231320823922724) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237139) (lf 918829990555516974) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 7896125293534955274286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 972880880249536572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058409375531192) (lf 990906273405468734) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 29140078338083) (lf 1035930177802911802) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 9371927873127721943092) (lf 15503777987) (lf 15503777987)) (node (lf 141302345474265) (lf 6936768483318561112078) (lf 141302345474265) (lf 141302345474265)) (lf 3293449))) (node (node (node (lf 106501) (lf 3375437) (lf 106501) (lf 106501)) (node (lf 130304812916909) (lf 1144037459110920199) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978770662473870) (lf 8486484176279750525014) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194605) (lf 999889283538255904) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 9150503889449974857772) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 138002668584980) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 1116988374160179246) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 8486484154289517969454) (lf 16980091067) (lf 16980091067)) (node (lf 16980386013) (lf 140754334384208) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 1153042464174211142) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10847144904496058220550) (lf 981896877879017548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 7896125300132025040954) (lf 14027399367) (lf 14027399367)) (node (lf 129757942939812) (lf 999883785980035092) (lf 129757942939812) (lf 129757942939812)) (lf 3326229))) (node (node (node (lf 57349) (lf 3227993) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 1135039055815114757) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 9372026971011221946454) (lf 15101206673) (lf 15101206673)) (node (lf 8523751535) (lf 972880879511109664) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 131950321729543) (lf 5435957263) (lf 5435957263)) (node (lf 12416606359) (lf 8486511174787770613804) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769417) (lf 96763667415072) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800679) (lf 1153035865627951152) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845197) (lf 1008905279020367877) (lf 12684845197) (lf 12684845197)) (node (lf 17248526513) (lf 9298276001523035996206) (lf 17248526513) (lf 17248526513)) (node (lf 15101321431) (lf 936825693675978764) (lf 15101321431) (lf 15101321431)) (lf 1153061709118554334)) (node (node (lf 7046766629) (lf 1144026463994478599) (lf 7046766629) (lf 7046766629)) (node (lf 1794251) (lf 8486484160886587736122) (lf 1794251) (lf 1794251)) (node (lf 66528037642343) (lf 999907975236206612) (lf 66528037642343) (lf 66528037642343)) (lf 3260709))) (node (node (node (lf 1384581) (lf 3424615) (lf 1384581) (lf 1384581)) (node (lf 1071953480082833550) (lf 1144052852273938439) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794259) (lf 9372063002007264231514) (lf 1794259) (lf 1794259)) (node (lf 62129454063665) (lf 140751447654432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 1035922479140667399) (lf 1812127763) (lf 1812127763)) (node (lf 1515701) (lf 7896017207143898185774) (lf 1515701) (lf 1515701)) (node (lf 136904298930377) (lf 846766896543399972) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 8117450201319434911804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14899429518) (lf 1144013270325116980) (lf 14899429518) (lf 14899429518)) (node (lf 13758931139) (lf 8855355988668131672116) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 1153049057351761932) (lf 53332690018385) (lf 53332690018385)) (lf 17249018081)) (node (node (lf 3154485291) (lf 1135024762902249558) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 9372026955618059157562) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145161) (lf 8191201127926667378710) (lf 16175145161) (lf 16175145161)) (lf 3260721)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 1144034161180262490) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966988943) (lf 9298167931624653324364) (lf 14966988943) (lf 14966988943)) (node (lf 1941707) (lf 1153018271965249562) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3473779) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 7896044227642150830124) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 9372081028500401651824) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107209818288) (lf 8191327236412815376420) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 963865986829303854) (lf 1677910037) (lf 1677910037)) (node (lf 1126003273486450858) (lf 8855355985369596788782) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817037) (lf 1044938474623098940) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007675) (lf 990910671452045374) (lf 1007675) (lf 1007675))) (node (node (lf 10773132748219717271556) (lf 1080966174210916410) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 8191201123528620867598) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244301))) (node (node (node (lf 1155205) (lf 3490125) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 1080990361923141639) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 9371927891819419615318) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974509) (lf 936845484885409824) (lf 1974509) (lf 1974509))) (node (node (lf 1215997189231337478) (lf 3539325) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 33538930286613) (lf 8265105209906579554348) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 846759199962005526) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 8191183127821809025072) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707979) (lf 1144009971790233646) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 9371927869829187059758) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 140754334482524) (lf 1810637) (lf 1810637)) (node (lf 9445872513899808129212) (lf 8191345275000580702288) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503532199) (lf 1035940071326973957) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 8855355991966666555450) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 118753161642004) (lf 57731273252903) (lf 57731273252903)) (lf 3277079))) (node (node (node (lf 598023) (lf 3391835) (lf 598023) (lf 598023)) (node (lf 61027123585039) (lf 1144046255673950320) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085556881) (lf 8486511200076538052698) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 114354578505760) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 810742499852582956) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 9371954890327439704108) (lf 16577257623) (lf 16577257623)) (node (lf 12691900407449987383320) (lf 138001326243872) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 8191345257408394657840) (lf 16712130791) (lf 16712130791))) (node (node (lf 12617728140) (lf 1035926877187244037) (lf 12617728140) (lf 12617728140)) (node (lf 17181409456) (lf 7896044232040197341236) (lf 17181409456) (lf 17181409456)) (node (lf 14967070935) (lf 6936768482219049484300) (lf 14967070935) (lf 14967070935)) (lf 17249067261)) (node (node (lf 11342766245) (lf 1008923973201428566) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 13282196222757367775272) (lf 1044957166320730132) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3227943))) (node (node (node (lf 1646737) (lf 3309929) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 7527055302971760164908) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 9298194964217533874272) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488242360368) (lf 999920069864292384) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 1116987274514333740) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 9150395804158429397038) (lf 2039993) (lf 2039993)) (node (lf 52233044189211) (lf 96763667529776) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956300009) (lf 8117504244514963456060) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1297089471455625232) (lf 918836587491065914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758963909) (lf 8043744285419708792884) (lf 13758963909) (lf 13758963909)) (node (lf 53332555800609) (lf 8191029986742780477454) (lf 53332555800609) (lf 53332555800609)) (lf 3195139)) (node (node (lf 11611234467) (lf 1144031962157006934) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 8043744298613848326220) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 8191237156723686408214) (lf 136905372803273) (lf 136905372803273)) (lf 3178809)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 1080987064931844192) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966907023) (lf 9371981929517390020684) (lf 14966907023) (lf 14966907023)) (node (lf 1958059) (lf 8191246166121964421146) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 8855274919476792344620) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 846753702403866636) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958563) (lf 8191147093527231856678) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 1008901982968873006) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 8043744282121173909550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305051) (lf 122052435230782) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 140752253059134) (lf 2056379) (lf 2056379))) (node (node (lf 12148056227) (lf 1135009369605242938) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 9298194940028278063156) (lf 7047028807) (lf 7047028807)) (node (lf 811075) (lf 1153030365788028942) (lf 811075) (lf 811075)) (lf 3211535))) (node (node (node (lf 122887) (lf 3260753) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 1135033558256893957) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078722576) (lf 9298167937122211463254) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2072813) (lf 140749299908640) (lf 2072813) (lf 2072813))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 9298122878036193493036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 137999044313114) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 137455463973042) (lf 8191201142220318539824) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 1269899) (lf 918833285130780677) (lf 1269899) (lf 1269899)) (node (lf 2072765) (lf 9298167915131978907694) (lf 2072765) (lf 2072765)) (node (lf 53332690034775) (lf 639588115048153100) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 8191345279398627213400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486285992611741450374) (lf 1117004866700378188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8043744288718243676218) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 972878680487821332) (lf 128108608413863) (lf 128108608413863)) (lf 3293467))) (node (node (node (lf 598057) (lf 3539291) (lf 598057) (lf 598057)) (node (lf 91277957943849737030778894) (lf 1135043454465704056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609772716176) (lf 8855473103149164445786) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194287) (lf 17180377120) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 918828887084204037) (lf 11879456911) (lf 11879456911)) (node (lf 135252279607446) (lf 9150666019036560490540) (lf 135252279607446) (lf 135252279607446)) (node (lf 14564384921) (lf 138002668584992) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 1153024871048380472) (lf 17114783959) (lf 17114783959))) (node (node (lf 14765490316) (lf 1116991671687872517) (lf 14765490316) (lf 14765490316)) (node (lf 13356277955) (lf 8855274923874838855732) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 1153022669072302092) (lf 17114587351) (lf 17114587351)) (lf 17249067233)) (node (node (lf 11879653541) (lf 1080981565829988359) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 140747554947094) (lf 15638257865) (lf 15638257865)) (lf 3391789))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 8855220876281263800364) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836819) (lf 9372026976508780085344) (lf 14832836819) (lf 14832836819)) (node (lf 132507192074417) (lf 140753058463776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243022086067363844) (lf 1144008871808172037) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416622745) (lf 7896044228741662457902) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961290) (lf 846777891659677752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185305) (lf 8191327249606954909756) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1297089471455625232) (lf 963872583899070522) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687899719) (lf 9150548929844295155764) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517664) (lf 140747018076174) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326211)) (node (node (lf 12550791339) (lf 1035947770123173978) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 9150548943038434689100) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 1153035863883120662) (lf 893003) (lf 893003)) (lf 3309881))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 1117012563415990362) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8855419052257054507084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 8560289131788860375062) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 8043591158634331406380) (lf 11879702697) (lf 11879702697)) (node (lf 14765719762) (lf 9298240003512342544486) (lf 14765719762) (lf 14765719762)) (node (lf 141303419314385) (lf 140748494716964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253527) (lf 837765192095219719) (lf 1253527) (lf 1253527)) (node (lf 34638710399019) (lf 9150422825756193669166) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610379350171) (lf 891816086956720188) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153058410315186360) (lf 1153049060572987452) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11476983971) (lf 1008908577555300357) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 8855419039062914973748) (lf 15503794375) (lf 15503794375)) (node (lf 141302345490649) (lf 6494001589552452780046) (lf 141302345490649) (lf 141302345490649)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 1135030260460388448) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074081079438) (lf 9372062994310682837068) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941613) (lf 828752495148040224) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 3219847) (lf 11611021453) (lf 11611021453)) (node (lf 1532083) (lf 8043699245025388494892) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 140754333843470) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 1153024869840420902) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 1080959575597105159) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 9298122879135705120814) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 1130524466708447312) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675216444) (lf 8191345268403510935620) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 56628003282983) (lf 1144016568994218042) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 9298276004821570879540) (lf 7047094345) (lf 7047094345)) (node (lf 15906414757) (lf 1153049057485979662) (lf 15906414757) (lf 15906414757)) (lf 3227925))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1144040758250029158) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 9371981935014948159574) (lf 15101206729) (lf 15101206729)) (node (lf 15906480301) (lf 999900278654697504) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 98964972404743) (lf 1140973581) (lf 1140973581)) (node (lf 101167217918116) (lf 9150566939844758159404) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526963769431) (lf 140747823931418) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 7969930285327948841008) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698373275) (lf 981883680853491717) (lf 14698373275) (lf 14698373275)) (node (lf 174830805049390) (lf 9371981913024715604014) (lf 174830805049390) (lf 174830805049390)) (node (lf 15101321435) (lf 1153003977374351372) (lf 15101321435) (lf 15101321435)) (node (lf 141304358887647) (lf 1153049062720471132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7046766631) (lf 1135019265344110668) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 9298122885732774887482) (lf 14698520779) (lf 14698520779)) (node (lf 1108013067185733798) (lf 972885277557686292) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3326241))) (node (node (node (lf 1646727) (lf 3514795) (lf 1646727) (lf 1646727)) (node (lf 1071953480082866342) (lf 1144050653854679160) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 990906273405468704) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845489248256140) (lf 1008900883457245228) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1405154423310975000) (lf 9372080991117006307372) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272217) (lf 138004279394336) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 8191345261806441168952) (lf 2039929) (lf 2039929))) (node (node (lf 10335993998) (lf 1135006070465789959) (lf 10335993998) (lf 10335993998)) (node (lf 1459205866317692932) (lf 8043699249423435006004) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 53332690051161) (lf 1153035863212032012) (lf 53332690051161) (lf 53332690051161)) (lf 17249050849)) (node (node (lf 15637881001) (lf 1135024762163740677) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 9371981919621785370682) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915977) (lf 1153018271696814102) (lf 136904835915977) (lf 136904835915977)) (lf 3457327)))) (node (node (node (node (lf 548875) (lf 3211583) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 1144034160575987717) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988999) (lf 8486511192379956658252) (lf 14966988999) (lf 14966988999)) (node (lf 109412288176133264657432618) (lf 140747823382554) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833321) (lf 9297969755648862617644) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 8191291207615796346916) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642899) (lf 963865983540641797) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8043699246124900122670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224362949183415074970) (lf 990895278759051324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 999913472794427454) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 1035930175722176519) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 8486511179185817124916) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345474257) (lf 7674638246268285353998) (lf 141302345474257) (lf 141302345474257)) (lf 3326217))) (node (node (node (lf 172037) (lf 3391821) (lf 172037) (lf 172037)) (node (lf 130304007577741) (lf 1144037459715145824) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8855419057754612645974) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 792724797103849504) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9298077842039919706156) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 138003608223764) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 1153030367398641702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118759605084310) (lf 1135002772535476270) (lf 118759605084310) (lf 118759605084310)) (node (lf 12685107381) (lf 8855419035764380090414) (lf 12685107381) (lf 12685107381)) (node (lf 1843421) (lf 1130525566756962392) (lf 1843421) (lf 1843421)) (node (lf 1153060609606910172) (lf 8117540284307098763344) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10847144907794593103878) (lf 981896878013235276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 8043699252721969889338) (lf 14564270279) (lf 14564270279)) (node (lf 15570862244) (lf 90162369658900) (lf 15570862244) (lf 15570862244)) (lf 3162391))) (node (node (node (lf 139271) (lf 3277145) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 1135039056419192944) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 9298276023513268551766) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 990895278289027104) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 136348368306183) (lf 2214731789) (lf 2214731789)) (node (lf 12416508055) (lf 8855446056262632734764) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769369) (lf 138000520839200) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 8117540266714912718896) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832328845) (lf 1008905281503756340) (lf 14832328845) (lf 14832328845)) (node (lf 17248493745) (lf 9372062977818008420398) (lf 17248493745) (lf 17248493745)) (node (lf 17114603743) (lf 999876089398689804) (lf 17114603743) (lf 17114603743)) (lf 1148555360443678942)) (node (node (lf 3825606697) (lf 1144026464598868044) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 8855419042361449857082) (lf 1663115) (lf 1663115)) (node (lf 66528037642313) (lf 140751447654420) (lf 66528037642313) (lf 66528037642313)) (lf 3309861))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 1071952929991475342) (lf 1144052852877934716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728707) (lf 9372081016405773746266) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 990910671452045344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422740499) (lf 1080958476085460997) (lf 3422740499) (lf 3422740499)) (node (lf 12416622745) (lf 8043591159733843034158) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 846767996055027750) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466033208) (lf 1153029269363392572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14899396750) (lf 1144013269854748679) (lf 14899396750) (lf 14899396750)) (node (lf 13758931139) (lf 9150503893848021368884) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 792711602964168718) (lf 53332690018337) (lf 53332690018337)) (lf 17248952545)) (node (node (lf 3959791659) (lf 1144031961552699397) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145129) (lf 1153024868766679062) (lf 16175145129) (lf 16175145129)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 1035951066443415557) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040730767) (lf 9371954907919625748556) (lf 16040730767) (lf 16040730767)) (node (lf 1941675) (lf 8191183115727181119514) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 8043618180232095678508) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 9372081032898448162936) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464106941382832) (lf 8560280132286187012132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797335) (lf 981880385204600878) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450842) (lf 9150503890549486485550) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057755) (lf 140750105632828) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072827) (lf 999917870841004094) (lf 2072827) (lf 2072827))) (node (node (lf 11342749859) (lf 1116994970222804997) (lf 11342749859) (lf 11342749859)) (node (lf 4899528773) (lf 9371954894725486215220) (lf 4899528773) (lf 4899528773)) (node (lf 1153045214564942032) (lf 1153024868229808142) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3539277) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 1080990363466727526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 8486511197877514797142) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 972874282441244704) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 8486466138791496826924) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1130517865746268182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 8560118009296671146032) (lf 2056403) (lf 2056403))) (node (node (lf 1270046982567772170) (lf 1144009971319816199) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548469) (lf 8486511175887282241582) (lf 1548469) (lf 1548469)) (node (lf 2072797) (lf 1130531064717836382) (lf 2072797) (lf 2072797)) (node (lf 1139548160517701820) (lf 1153042464845299792) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11745419427) (lf 1080976069681348684) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 9150503897146556252218) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 122052099178516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162395))) (node (node (node (lf 204817) (lf 3440987) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1144046255204073479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579089) (lf 8855446081551400173658) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 118753161887776) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 810742499986800684) (lf 5436088337) (lf 5436088337)) (node (lf 101167016493206) (lf 8855473077860397006892) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272279) (lf 6644285472) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 1153042462697816112) (lf 16712130775) (lf 16712130775))) (node (node (lf 14765211788) (lf 1035926879268028468) (lf 14765211788) (lf 14765211788)) (node (lf 17181376688) (lf 8043618184630142189620) (lf 17181376688) (lf 17181376688)) (node (lf 14967070935) (lf 7674638245168773726220) (lf 14967070935) (lf 14967070935)) (lf 141304358969585)) (node (node (lf 11879653543) (lf 1008923973335646294) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 8486511182484352008250) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605859799080) (lf 140753058463764) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3309863))) (node (node (node (lf 1384601) (lf 3342697) (lf 1384601) (lf 1384601)) (node (lf 62125695688745) (lf 7895990184446622285868) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 140752253059104) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 945853788618670227) (lf 1135001672419213317) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622825) (lf 9297969756748374245422) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 990888681689284656) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956299993) (lf 8191291220809935880252) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 158336117121048) (lf 918836587625283642) (lf 158336117121048) (lf 158336117121048)) (node (lf 1646789) (lf 8265105214304626065460) (lf 1646789) (lf 1646789)) (node (lf 53332555735073) (lf 1153003977508569102) (lf 53332555735073) (lf 53332555735073)) (lf 3227907)) (node (node (lf 12550774955) (lf 1008926172224684122) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 8265105227498765598796) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579047833768) (lf 1153029266813255702) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211577)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 1117015861816655968) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040648847) (lf 9150666036628746534988) (lf 16040648847) (lf 16040648847)) (node (lf 2056395) (lf 1153035864151556122) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482931) (lf 9150422824656682041388) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 1130517865075179532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958547) (lf 8560081975002093977638) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 1008901983103090734) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 17180680254) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 140752387293246) (lf 2072701) (lf 2072701))) (node (node (lf 11611218085) (lf 1135009369739460666) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 9371981916323250487348) (lf 5436416069) (lf 5436416069)) (node (lf 811043) (lf 8560226076996030562318) (lf 811043) (lf 811043)) (lf 3244303))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 1135033558861054054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 9371954913417183887446) (lf 14027432137) (lf 14027432137)) (node (lf 1941709) (lf 846777889042399264) (lf 1941709) (lf 1941709))) (node (node (lf 1171595) (lf 3473791) (lf 1171595) (lf 1171595)) (node (lf 93091568025196665124454420) (lf 9371909854331165917228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 846761398985261082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599349) (lf 1153024870511509552) (lf 8389599349) (lf 8389599349))) (node (node (lf 1532059) (lf 918833288956182580) (lf 1532059) (lf 1532059)) (node (lf 12685058221) (lf 9371954891426951331886) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 7674485122781442850828) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 1153042465382170712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 1117004866834595916) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 999900278654697492) (lf 131407143297191) (lf 131407143297191)) (lf 3178785))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 1135043454599921784) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 936856480001851424) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 918828890909671468) (lf 14026940559) (lf 14026940559)) (node (lf 135251876954262) (lf 9298239971626505338924) (lf 135251876954262) (lf 135251876954262)) (node (lf 136904298930391) (lf 138003205521440) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089207) (lf 8191246182614638837816) (lf 2089207) (lf 2089207))) (node (node (lf 10403111055) (lf 1116991672560844852) (lf 10403111055) (lf 10403111055)) (node (lf 14161600707) (lf 9150422829054728552500) (lf 14161600707) (lf 14161600707)) (node (lf 1827031) (lf 1153024868095590412) (lf 1827031) (lf 1827031)) (lf 141304224751857)) (node (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 9371954898024021098554) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257833) (lf 8191093041535610290198) (lf 15638257833) (lf 15638257833)) (lf 3457325))) (node (node (node (lf 1006739467) (lf 3506539) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795126800) (lf 9150368781461153497132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564352197) (lf 9298276029010826690656) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363505) (lf 8560081973902582349860) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 1144008872278605868) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8043618181331607306286) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 1130517868027969592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1153040264479834172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2617548835) (lf 981886979388424197) (lf 2617548835) (lf 2617548835)) (node (lf 12027664485213765386246) (lf 9298122882434240004148) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600452128) (lf 6493992582353198022670) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3416479)) (node (node (lf 11745452171) (lf 1080983766262743130) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 8191327228716233981974) (lf 892971) (lf 892971)) (lf 3326265))))))
set_option maxRecDepth 524288 in
private def p31418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22643fc504783c217da3fec85f0ff94116230849aa087135c2ca5041820e01f281fc6390d1d40f6326902aa077193439e50398cba1a5243ec87d0c1d40de32e82668eff1dfc4554fe98e260f043178fe88f071e0c454872486331c740fe8318a06b030c214503386f20ffa815c71310aa40ac81350318d76121a816c647205940be0fb8331205b02ac11e502b90a61cf43c1869b11521c8a814c8b910a5409e389850109fe18147fb47438e221d0a812cb7d20470e447a650218cb61a3a432c65b1f71215638788b711761e0c3bf88a910aa40823c0c78110c9408628084ff0bfa1a7c3914ff58e3a3fd280fc13f203b0cac7ce501b85c2406613883509f3b1c747ce50098c62402439e501788de11c401544bf8dca044c16f44b9897e1acc25c50158cb61892809c3cf079600aa808c7110e463f7c807c7110d9a194439f45bb8b3616ea806c66107221b842e4500b89ae164a804cfdf0e51401e7af873ca00b0bcc1a950038f0621e43075001906a219c3f0485b8f02216a7ffc4e700f93ff645688549ff70f4c1e8802a878b0f241e2802a9f273e4c42a4ff990da22f27fbc6a50e793fd619583189fe722c4419c88b10653fc62a8816c9fdf19c47f6c8ab115a22127eccf5911051f963168fd90ce21f9445c88829fd70f043888fe991761dfc42a88b70f0622a428c87230d3e13f27f3c64d1fcb1c4439f4fe38c2a16aa7f0c6e502260b6a7efcfcb116d3f7635d84c090db22844364fdb83e2095a7ecc1ed04ea095a43dc87b0c1d3f5e21786729fab0cac5af4fc78e8a3f1c12b4fd3815608fa39ec7110e793f46217866e8a5b14b43974fcf89fa0fa442988b910593f364298fcb917222a23f3c88b0fcd3f2638881f1068a09743a28fc78fce222c45f4fc58db20bd438547fb85d6017c3fd8fc391021e2a07ac2ab0d7a03d416d4fc18f4a229c3e04fbf819e05ca09bc005000e04da7dec29f05b53d363718f4c8947128c25486bc9cd701240f981f5037939860eb81d50471397e72f8e61073e39aa7ddc1870409397e1d383a31cbd3ee638e81f70c493ede33083c30c493ed602481d900f93ece02583b100f93ec673e866d1cd938ce1a78e328f93229c3e44823914a208a7d7c7190da63eb2228c45100f93eb6333874a86030c04181807c9f570bd41a94fa9877601f27c0c4e50b29151e236851d0e36151c7c04fa78cd210b27d2c8b910013e8e15482f103620b627d0c1b3050e09b27cfc10702dd3e6e7c5857a9f2f22e44304f938efe22ea7a7cf4f0a213e261c5802a9f0f07dc19483189913030c1354ad78e220d1432a81f10e863dc41874a37822612ea39dcc890e223e5c7cf8c8715ae22a43c1880110a622dc7ba8c5d0e761a9451b4f758e3614947cd4a379f2628da7b2c71b0a4e3e6a56bcad71f3e321c64487111eca2e647ba8f89067e19040d085b10b560b24165837703ce0a847c34f89867e1afc6428f8903422f8415082c89eeb19040d085b106f23064317851b0e513d963618f650e4e3dd428b8c5c9f0f2f847c385f69ecb0c7c1918be10e3a04fc7b24f9f95ae0d0c3228f6a9f2f14ec7cb4c418a52050438b8c409f370504620c55b079a143256bcad71882321c29b8f9a9f3b0a9c18b4f9b95ae31047c68c869f3304c40ac4f8f8dca1af27c6c33d1ec71c5c31e87369eaf0d440c58271042931066208783115232243888f570a26145c28d8c5d18321c6c0a0855b078e14327abcf77173218c4394831f064a3d5c1508be0988332244008853116e3e346438f8f1f2e3d8a5a0c71d054e04fc18b4a379f1e3e5c3888a371f323104367873d0e76192432a8c5d16821c6c1e680c30a2210a42168479075a0e4a7cccf8f1f293e5e29f854118ba31047b0c71b02823d827b1cc891ec6321a7cac11302d53d8e7c787111ec61a943678c41022605ac7c9c1310282317428b84fe9ec73e3c388873d0caa2d04061873b18ba05040b6473b8e221cf4302851709fa3d8c2308be10e7631027c7c7110a76156c62e85170abe310436784611f1d3e46061816c9f1b0cf429b87171f1a31740a087370e2e18542ad850c9f1b1c5c6448f8d1832190c39b4f8f8e7a181427e4f8d8a7e22dc42987110a2a0f0427e85010d4a118462087411ec62f842af83091e011cce29b87329f173d644304f89864a3e2456b4f879f0e1c9c192832315ae2e647c4c2ff03420b2a7c3c5130a2e146c62e8c191eea0c9456b8f85815605727c1c71b08e615547c0c3cd0a113dfe38d84730aaa0f342884f7d83423dee1bc85b09ef314d40ad4f778d8618c419387249eeb1c9c39285130a36189c3188c1915ae02ac1bc83c7080d3dce38887410e861a6c2fc87249ee322ec401c8ad10053dbe14e830c9edb14dc3974f6b8e2e14dc39b4f69876e17da7b3c71110a621543c1877f115222ec39185f90e793d960fb83189ec71c74388873d054e181432a8501168204c40fe831c9ec30f3423985109ebf183c45d887b915a21ea7aec6bf0c5e1c927adc7190eba1d3239dc6ad0abe19545a080c30c0e180c39d8313026205b239dc45f0abe19545a080c30c0a180c39d81130dca12ec0b884d7026231c428b85009eb322e445b4f578c621c8c36186bf173232147aac2ff05893d4e28786bb06353d462878f4f88f211ec0154f4d8cc606ec2e44f4b8dbe1d3a291c5230a11) (ReplayFast.packedGroup 6 0x27e016809e820700fc0814105807e0412080c03f020103ee01780fa816700f405940b1807a02c205ac03d016906b602081ac835701040d541af808206ba07ec02f01f903e601780f88703010c1c0437f80860dfa3a0c7110e8116e62cd85b88fbb22b43ee482f915a20ba3c6c8b90f19219e45c8868908322e4420477991021de240ec88110391f3644087cc8f2f22043cb47ed91021fb23d0c8810f4120f6440883c90532204414477791321dda413c89910e5206e44c881a8fab22643ea47b391321eca3d3c8990f4d205644c88268fe720543f947e3902a1f8a424c867109120d6433883490fb222c43e487791162222410c8a1113d1fc645087f09027204c4104875902621da428c81310a120fe409883e9057204c415485f90be21d2408c85f10211f5e42f87d68f9f217c3e74775914e1dd240cc8a710311ee645387b88ee722943b9480d914a20323e8c8a50fa11abe44b86ae8f1f2254357478d911e1aba307c87f0c1d017e3c7805e8f0f1e3402f47858f0e017a3bec78500bd00563be80148ef31de400a477b8ef600523bbc77700291dd63ba80149017202c40a88c30e890c3638a830c86271c5418943118e2a0c42391c70f0e451cae387872a8e531c3c3944f5d8e1e3d723a2c7110e89140638985008a0b1c4c28244fd8e2613f227fc71309fd140e38985028cb31c6432c50c78c72431a817c647205d3e1e38e8f86a0af1c5c82b47338e2e1cca7d6c7191f5906f602481bc8727012c1c9474b8e321d2a3a6c7190e991d2638c87488e9f1c643a74f4b8e323d2a286c71b0a19142e38d850a863b1c7418e45118e361442284c71b0a11143e38d850e8a471c6c29140ad806a02b20d1c03703450c5638e8314862f1c7418b431b8e3a0c6a7bbc70f1eed1cde38b87368e6b1c5c39a47318e2e1cc2397c7170e5d437e38790dea1b71c3c86d50a58c6a429285cc63b21713ebe3ac8faea1d71ff417547738ee60052048c0910c4943a61c9835f0d79439e23a84770055212e0908033109543960ae8159011202b2871c6510b7143860dd90bea1bf1c4c38a8bd2a1bb17ac38250db8e261c4463750d98dae196c2f09070a1af1b343678c44848f36641238eaaa1ab1b5c26d8708a1a719543288b44a1a311ac24450cf879e02fc04b50cd825604a438450cb88da1af2864ce2d1b6e0adc72350c78cb6110c34a50c389d21c127e1c65b1f850be636c82f9020e0b6a3c1c70f0f0541760f8905ca16b1b6485a505d868a430a455d05d115543161498240a18719547e5c70f1f95430601c90c08e4b1c3c392423b852607dc11d47df91161f7a860c4e509191c9e38787269edf07c47b750bf8bc21b5485850bba17606941388256a17b196c2258694a177178432b8690a0df11842a184fe9f971c947e5906e9003150c39e47838f06200285cc035006e0a140f9823aa16f00e4852509f806e0a7c84f46598cb21d2a85ac2f505b142ce17a8356a163195c2e250af8072122424584c30a2615ea856c46d0a4a122a429c853117221842bd50ab8cba0a2c34850a985ea429e36c8706a14b17ac2d450a389b612da850c5170a7e402284fc2f5058d427627284888f3700f4452879b0161426e32885b6a1331f1c21e478991321e2402f47c7907e05d440987c6a0cf419c02f5097825201f283ec4a7095e05ba3d7c8a50f5d224645688910d5d235e191832511ad1e2e3c5805e9a4741f43d94cf19a6233ec35b86b10c42186402380450092012c65d8ca719e209a469184bd048e125448a484ba11e03e442587a5914e1e9284ac519182d424e1918a98a1232a441918aa2a11f0e8426a508d8f8605f2845c5190a2e26ca844c0e90205421e641908598b2150c61e508388b601f2449c8a111261aba426c899109942063df907f914a1e6a83ec8990f8541ee3668651097a12ec29d837b0e8a3fe42db507985ea1c223c9c8a70f2541de192832311a934ee69d8cf10b6a348a83ac793114e1ec2839c4eb0e113f0e22786948f171e2c07c88810f51213e02f8fc3109d419e3c4889910751f2e44c87caa0cb037c03e5063825a01f2830c297052a01f282ac65d04d5414e08c812709353e1e09f8f86a04b1c6436d865f0e953e5e2bf8f9710a514b638b852c9edb1c5c7b645498a92407c5af484591422112291c46d0a4515262a490729eb719342a186cf200d22de072807c90f3205440545498a924182437c88b10dd154e2a98f5a8a9321e445c88a920c618fc5b7851b0a322e4c5c4854920cd21e643c8b890ab621e45c481410c2a184c236851090f321e45d4856320c921e60f787150c2e22dc1a28af510f2030c82a487990f241d431386170c220f04307859b0186414a45bc1ef064a200438a830d0d4e22dc807906f0e822e6c32a8543204a2bd283ac63f16dd41ce31e8ba6a0e30e442e1506f916e200439fc7110e7e1a9c186506d9f4a22a2835c67120d309c413350678c2a184c28981410a19419630986111e95418e38a86270e520c94830c6411519417e230853d09f941764568862a0b71b34328873ca04f215481350598cd2189282bc6370eca1cc282ac6490ca2414e13781bb173541461bc8406a09f110c213504d87860ffa7fdc3b700f93d4638e8f5106363d4c15682af1ff51ede45287b6a0971f14824cfc300bd3d4638e86230402080c7a847f98f86)) (q (ReplayFast.packedGroup 6 0x193429f88a10e7922363f1888ca49b18fc1ff84070b52038c2f985f100f9492e2368525090d492643b8670a48f1acc385515b83ee456a922cf590e79490e36183230e4949067ec873ca47f10c428d857aa47b1cec638523b88ba037c21641ab849e06aa8cdc3c30cd2466a204c66304cd100607480fa87fb102430a840087e30ff41f886248f8f035c3e3843884030ab4100831aa47303ec17392378ffa1eaa910c39706b603e49108364a46b066c919c6410b5548c63d781008857033c016803f01d21e2a202c6170c461012212c425085537e6021803f1bf148be2bc8f408f330d944098798a45b039422e522b80e213c2914c3f908b9489e0808011035543de1e390f6a44b1acc24352238c22186c202519b8c8e466a910c8130f593d263368f48a43f020c3cd51fd8c5247f27eec6e502263f7425f521d8dc6198c0dd85c487df1854311823885bb0fbc1fd862485af0b7435a82d685d31ba4174521b88fe1af290cc0db23f1485e07480f885a303a490642cd85a20b3435e521585a61af2909c7cb0f2a026a908c79701f1483e07580f8a41b222c3d8c7b10f4a03e2905c00d01391e7603f879ca3ab03ec8ea8102a4130a94015520780fe02ca3cec0b10f3a1e4c04e47b782721edc3c8473f9eb23e9439f52058e2a480c43e8807117e1cfa901c6a30d5648067f291ff9ee20c328f2c3cd0ab614427c4d0e723ca12dc0878f88a3fb3fbc39151d3a026474a8fdc6d905b13fee01c8ffa8027412402f87b51056040c009837ea3f3021c0564531878614c489e51f790421bb28fac543228d47ce29f8b1ca3e31b2c263853d093147be353830ca3db032c0648e34a3d7020c0584d7981ae03346bc51e98bf21c8a8f3ce391d9e15e476451e5a1ce12ea8f1c6b523c31aec25d4fcf87563f3a8efc821117947760bf819086eb16a41ba8fce9f173e2c2bf51db8c621ca28eccfdf0e51475e33081b90b9147563d287b0a3a7198431251d18caa1d128e7c7f10579473635f87268f2f1e5c3d451cb8d8e1d028e4c2a70639471e3678740a38b06ec16f51c38c5e1ca28e0c6a50c0a13f218ec1fd063a44428dfc8c1116646f63a187410bf246ee34d8722a3730d8c2618488a36f0a9c35e518f8d8e463a7a7c6551e9d46d61538314a0e319843709070a367183418951b185ea0cac1a951af85da46a28d6c323111d46ae32a8742a3530a7c16250798db241e28a4c3292291469e3648892a34b0aa40de51a385da0a7c8d0c337058945f68be8310a33f07cc11e519d83e609aa8cdc1f30c49459e36f9166955718bc555519989ca1c128cbc1a1059145fe197917e863b054418e51959f2614028c9d0130c49464636190f0a31f1c8c7ef8740a31b182427e51818d8618c48c0518b8c5e30428c4c6310e45461e36a85c8a30b0a0c1aa510f8c5e443a8c1c2ff0e113d9e7b39026955718c45555181864e1caa8bfc2a1062d45f63068500a2271184263911321f545ee2e585c4a227444c24d51798d861c9a8bbc8210ddd45d6055864722e707cc141823ca2e31e34454502f84e240ba8b7c6a910f945b606b904ba09605ca8b5c33706a545a62639044a2cf19943a551658d7e43c28b1c6010e7945862358486a2bf0db4242515d88da454a8adc1a110d14566332874ea2af0e34015515580e211728a9c3cd0a1144561989114a2a306848a7c6410b6145360a38f50a29707bc14e8310a29307dc18a5067a0ce10ea8a3c6c70d7e44ea8a2c5390e6d450e10082038406405a8a0c6e1072211ac26b84b6a27f176c82f513d8c8e02ac202513b9ece13f42fe86050e463f7c39e513990c621843bf8f59226f1c8c89ac5f90e7944ce7ac84fd2263181439e512f86f6170a896c4c30dd544ae7ef8724830b06140d1512986f2122a850d0a11165449e2358484a24b209440c8364a2473ff427e512186ca204c02f511f8a6a0ffa1bac63f06ea16a288ec89111751abe42d86aea23718f42d4511989d21c2288bc77f113944560fb831aa227211442b511183fa0c5273ed10f0a01392673e8e730dd23922887cfcd0e5544361e6846d0a4a1422885c1d3038a225a399c33d0e6544262368521220f0de424251058eea1e72881c52b06f2440623584d7090940ce22083c30c7e14ac81950ff8c7e40ca87ec289050e01f2291c3cd0a4543ee28a83c110e543e628d85251e8943de290846d0a1143d628a87488e9b199c3a650f3853a0c4a878c51b21df18bc391505f8c7e417a876c6bf21c718bc28c909b21973f3439150c5898e3d02253c4a709e142863c0857a8e5f190c29c872ea137118428c8749878213f22a7c6650a9e1d22844c51f0a1141ee36e855d1f9141be148828d00f9417e1bc85a8a02318bc28d9010a013131c3754feb83e20c4a7e9c8450931109630d84249f9f0d741c94fc98cca1d227e3c85b09f93dbe126887c9eb71c4483d4f538e223d6a7a7c7111f8d22e63898fce915b1c3c80448a78e1e42823f2c2750fc9229638d8f4e914318a47f5489f8caa3f2244cc71d1ea5225e2cd90e2912b1c6c865488f8e2a3dba445c03f211122262cd909a910318ec862423b8c7608ea43fc71120dd21ce389905e90d3191c7e9430f8e2a0c3a2dbc59b0b6d064e0188192832b00c40ca4191806206421b4c03306d10d96019836486cf00cc1b3409b805a026a04ec02d0139) (ReplayFast.packedGroup 6 0x48e608f9238a1d3012c87448b9878222e2434c33f10d14bae36392eaa58315ac96045bf8ffe16fa215c11708550dd631f8374a407180490147e58c9e1f92983c11f260d4c5606680b08b6b0e8c2da51dd83824772147c63b051d4c4e08e80f8a2b70cbc8ad43fb81b60fea932c63524c9475e37191d6a40f031c90351ed819a47b26bcc0d91af1442e366910a955718a45555175867245d244bc6cd112d222e08a888a91131b3444440f5807a03d28a2c64322893d7e33480c304dd0a962cd8f5f201d0a8e15282a2a33f0a148cf528990f222d439352699f4a0c32434c1a110d24a240fc81f524d200aa831c5f90bfe4802161c29f05da0b0a3ccc5eb0ed642a23bec6e30b91078e0f19062802707740d14003874a03643be400180861254009800300024a4a0c9c17f032512e62af84b8813f017402c8799013d098e0ff826301214c4630a8428a61f19a4213530d81d6048407c530b8c761a4a40dc03310361e240058364a6131874311842ca60f0adc07e479b82ea4a743df800d0f354c16289815aa607184430e8238a6030a04972c7ed0f893ea607192e4812b07947d44093812a024c31252ff81ca0794345829885470a8c01552bfa57e05d297ec62f078214641f1522b9fda19ca136c07524550996136861d04c94bee327825aa5f3166c3259002a5ef176c90e52f591861d0a979c19b03114bbe15392eea5e30a9c8884fbd85da3ef2977c2f505b54bb63149242a5d71afc93e523181d248c2974c115242d4b9e31a85aaa5cb0fd4056485f90be1752971d2b507254b8603f92e09ef718fc7bd52e1818e027290fc63f0b55088e1118624907f05d490f87be8f8f15dc3e34439875e01f2120c83f087108de11b861704814b7e01281bd1ea70aac7a952dd87620e4a948d29102e54b6e96380faa5b3020404e52c1823a4b0296bc6dd0aba456296ac1e700f94b4e29292d188da143a918c11524611e76063879ca59f01fc06380b0a59b17ac965c6350d211fe60b987f905d54b2607c92c78f4a4b163e08172a58703a4918c0f924621e8a960c0e925394afe3cd87bea57b11b42854017802e006c03e52bba46e03f295cc89110d616ea95bcfcf256b19842e252b3823a483a046c08b011a1892958c02f02fa1f043e187a50f12001c07c40b3849e02ca947c1d5251d4abe3e181728f1700bc3c545b586b616d41c051f988d613021fdc3fb23f1105e20684170c494ab61cb835b224a0dfa955c419083e1892954c029071a06f2953c07700f216f42fb52a58f0e1ff417352a3838205fc0ca52a188d6136c24442d1822a0b42001c8292092000c1bf529f81aa423294ec1751f8203e27d4c0e51f514a6e0199048a5330ad408f80faa52f045407481008e6321dc42c4645868619143b28730a3bb0ae48ee52958f5203e2949c7b50205212e075884aa52348c43df5229822e040a812c0b90851329e29e846109fd217e42f8786851f0a3c0f3869094cb0ecc07183f508b926660719228925705140a1802a919f19942b18f4a909f19343638fe48fff150c29f8bbe8b7f2ef42a08bca81eb00fc07a8d7689a7213c26844b38c22185c13540f5994e01046c480431b3a12cc2e085bd01ea16fc6d182d3036a486c26945bf808236241678d930086367425985bd1b4e16cc028805500a61ba42ea88750ffe0baa259c0f5008236240218d9d008e329c16a82d30966010c6ce8fcf0082362465390e900f60ec4269c5af251e0ba632085a882970adc6b840f5808236240218d9d194e03d416984b281eb01046c480431b3a329c0a580f5025204ac9488d931b4616f43748da681eb052c26982e9008236240218d9d008e329c16a82d3059e03d48748d930b7a16fc0da81b91b4e1ba46d184f1058e154401b807d20261134214414b89a6233c17480411b12010c6ce8047194e0b5416982cf01ea366487486bd037606e4812846f125600ac53283451332052c8bf44d385d20ac40208d89008636740038051194e1b9c6b880fb0f5a214494980431b3a014402a848f095e134c6d142e9808636741d88da7075e368c15880411b12001c02880531ae203ec3d587fd059e0ba46c95293808e0b5416982cf0e0e16f487444b3896612d435e529180f20e4c1af921585aa4852947c181034547c623091f0a51b0a9c37182daa51716c40f085a8a51318fc1b785b0a50f191c11f46f98df21af2942c3530d1a0d427a8c1470a4e3d42941c4610a094916922889aa50311ac35e527f8db20b6a887c6cf08c21a6284dd09b0a32443a93ed12b0e791a6628b913a8d2f1a643088696a4f73f34281474b8eb21d2a93cc6cb0a2e131c88bc723222e1baa93bc5b70dd60dec26184b690cf219c4545275916221dc337525586f218fc92a48018d9e2002846c789211946de36c91b6a4e710bc938c5cb0cdd49be3b1872ea36f1c748db526d917a2084375520983ea07e490443358ede0d5a161c1a1066a0b0a935c55f022612e23f4c0d104fa026c3c987e8a4d30a9416452678dda208444352658bb2195c347478f90fa1e3a931c5db0e15498642d88b30e51497e14f86bca4bb193431584310cdd496e0f7830ca4b314fc82d52578b96417a7a9c6e30d79080e1e08f5284031aec100820306354956220904c9efb191c7be525386da0d82928c1a10c8208e28fbd1f71179493e23584f09143))) (q (q (ReplayFast.packedGroup 6 0xc42a31c13102a9154e3328552a8c317ec921545f86422b9a8a9c55922a51cde3218736a8bb3ff4439449d808600fc24e545b8c7a4e22a2cc0c31f4d515e19c819b07dd5156431857aa8a7192c337545186c6172c88d507b8eba41eaa27c14102d1475607491d4a89b07c418654158dc25052a25cc7b0a7e319a8d9c8031ffa46ca3d3c7a725d1512605c80e6a88f196c21354458186059aa21c6a921e951062af8f90a87f10c43158672a87b1934337543b819e412aa1cc62b155d50de32383790786101a23dc65708f550d628b851b154d121682f83790b9644b424254338262056a8c9c65b23253ffe245848706ee3ffa8d9d1b30a0950c6292942f82820562a16c1a504c950ae3b790bca7f74fec40254298c7a3daa27dc6a909f6509e38a81ef0c5a21f2a12c44b0aa2165a821c52f2085508e0f98238a843030c14186692339507e263857aa83314bca0c541d866e2bda19ac28b0669506e0f9865d050a099aa0cc46b09ae121a461c8791186202442d84610a861d143028504a82f14fc87a541587221302a09c65b0c72110c347834d0d25504620d8624a17b0a4c31d90bc8a3f147c7c1540f82624c92a06c13d017a05b2a05c13b021e05aaa04c0a3027a056aa03c6eb0cde130c9bb54058c4209aa80dc64b203544ae831912aa80707b413a8216a8030c8c57846918c761a429e5c65727954ffe3ad907aa7fb05dc67453fb8fe20aea9fcc6290e454fde0388298a7eb0e2c1b053d1808e01140b351cfa39e22ba66bc59f19ae05de099813502ed4f369e6884e8a5314a48c6c33d27a105de3bc817682f322bc4548893205246320bbc7c500af05dc02b8178a64305048f2513d82823dfa423d321108d149e293913ca79718d49e553f3a69222ba9f8c5cd0b6d4fbe363903aa7db21fc7c9cf9310014fae3268800a72f1c4c39e88bd272e22ea9f4cf71109d4dee371937aa7cf0a7415f53e585c20d5a9f1c345109d40e61459038a7c30a743639201868a19540f89200a7bf09d433853dd9f2613fa39bc3410e6d4f6e449885709f94f660618669206a4f5e311826aa7ab1c442cd86510f1d4f4e2af816aa7a318dc3b28734a79f0a7c17682d8a2d70bb48b553cd9176200c92d53cb8bb21a429e4c33905260d529e3c141278b156c7c853c385160992153c2a722230cac88841059a4604127e9cfd311794f062938f82847b187411e53bf8caa4baa9dec6350b514eee0db82d88a231aec9a783d10a214e960a093a4a77305141e98510a76f18ec11e431786560c5a2ddc6510b753e867cf8fa100f94ed61a2850ea03b051c80e53b3853a4ec60f88310a03717349b0901b0ce14a261919288a2e30a748b89242a75f07cc1418408a75b02dc13253aba6524e2403e53a983ae0a629d3c6e508e6044c2ab84baa69f0aa49a753a5879a4b429d1c18b05754e8601b82c8854b1944152539f916643ba9cec5d920e14e6e0618264a73314ec7c8539791263ff48c653958cb6110c349450f8caa3f9223cc4790a1d4e4e37190b0a723030c0b752038c16480a12ec0af04b94a26944888ea6bb04ec07b53198cba4c627a8c32f1ea111ee2ec869288f311e423d935d0c494e3e14281f3205944f622183c322794e362bb8ec6a2b3158c8ac538b81fe126a177c29f05de0b123a7c42f0849199e36e86670ac315843a75389807200dc2d853878b9641c223bc11108ee03da9c2c6e305b14e0e90c8154a703176490e51a78b36469a9bfc7270fe71fcc45a537d827e45fa99ec55126794dee33085c2a6f3182c355830ca6ef10bc2c947918ee61e429bac3a721194dce1d38788a67b110499e53718daa170a9b7c6b50e154db6024804b0b914d063259340a6d704c49a853698c5e0f041f45367830206f29b2c64b0b9a1b242dc53638c8216b2840d08102e94d862e686c90dd92a6e54a907115354d7e31f85aca693166c9a44189855206229aec1ff03f600aa9adc3cd20694d6604c8154a6af041c0975355815202dc073440581561014816504182da05ac05b9040a6a711cc35e53518a9a3e521b7c02906de4c8a9a7c2ab00554d3615484be8b8f1b8c2e3534b8c12224a9a4c6d1112545ee3f3887704ae19c40d2917aa68f02840ad4237806e00d411b53458cce3d2a1ebc3d70ce54d0e07080aca6831734338533f90ee19ca99ec3c320694cee308861b07fd4ce63278670a66f176c99ac6d50b8909060ae80e121c9017e120805ea667012c1c7802aa66307640de4409837610228e2c6e323894cbe023804502dd4cb60db8264a6574a2c2fb85a8a6534c8c03d83b7034616aa18bc13f062d4c9e31682189ed316ac7b485b0a64b15447c853238b624a2c0d1532190de16ea81ac6692069448e40084610a86448c45d531fa006220a98ec2930c761a5298dc1bb0dc6487416c85cb05c21bb2286c5cb0ce1142e05c8424831307ec0db81888a131424495850b0a1a11ec1e9802aa22b06e40c4450988f20f44284445585424452228c45508a149a68fb884ea0d7198c90e81bb0b9641aa85fc8a90c0e49a285dd0bb217d4c660f9863b0c4914c6220853090cb18ec1e688649cfb0f0428c8e7ca4cf499c33853178fc622d2895d12b1fc9420e22c9082a4b70a74190925aa573166c95c52b1823a4ac27c4c55f1f113d6e2cd8f5a854b1c4415240018736000294ec11d2539) (ReplayFast.packedGroup 6 0x2b440f88b3b24860a121c7cc810e3e19ac3b89353071e2b427e5cfcb1fca1a848ff438fa03e2f6c1c788bb0efe4bb49fd438fa03e2f6c19281ef0c9a18a47f28345071e2cea7f2cfe50d363f2a1c7d01f17b60c940f7864d0c52288450f94a3116222a443b8fa5285a31cc371921d1e9a41ac0dd83b1071e4f3c81d8b930a760a7418881310bbe4102a16c86f203e2f6c3268a21143e166c82d853b284e0efc81a945908220dec1d68f9f0b7643f4a1654a3a03e2f6c976916b17252f8ea2c8be31ebd4d4e6408629203e2f6c8d18b9306461b0c82e9352a9434ebc639549f8eaa1ccaa4ec6290e490a161428b92a9371a8418854998a321caa8f2c46d23c94fee8d18b92a70f0dc40d193230b5e185431a85f707620d829a9d42116754cce14e91ad06461b0c9fd519786e2122a895c461217f150c367913a9edf0dc49914c3b84a63dba3f2c71b26a50e3e30e86cd18e61b3c61d86c51442287c3f28b3b1e9a06ec0fd81ff071e4ccc9a7811105bd1f963668c730d9e30ec32686c5068a09d485f81a5270e1f9285fc62d279e17145c985cb24b6465c338480b8d5a1a941a2880b1fd5418e831912b217e1c92a4bc31f064646bc5c954959e9a06ec20e8264a92700dc1634be1888a40923f5c29f17c11f2e2b88f0a84fb072413e87eb0f961e240048190a33f03fc82250098d964022201c63b233d0ffe20183fea4ef1b2493b440382a6100a8bfc13122fd3f467e890349f9306947e4517785c245daa48c65b0845523e10d80d104295236a45857f01aa033c10c548b81b2034c10c5133a05244caa44c3452911426609280d7213112de2a584b6a91307c47a75487a43a2c9aa41cfdf0e854ede1a28742a3df1d0c3a0860723dd4d6e311841904dd4bee138826aa5ab15442124847908e1282937c279086619ca8fbc64d0e8546fe0f6827525f5455e08e92daa19719840dc8429084602fc8ab4fad8eba3eb2816c8ab0e4d3f6e1c584c09f9309c47ed4be78cba0a2c3494be58d9218a42e6911690cf18a49b288670e452f8e1bd81a50b752f861768fe097af1b1c8fb93ee979b0cdc1a84bc189ca1c225d9d3ef08623e6a5adc3af07252c0e36b870a931f0ce4149902c93170a4c9db485f8c5e1454352869b219643d23b4c7630e651d7e28a8fe9237e1d0442d86a5282d11461bc83fd251611423a9c3bb25a907663b481d917ae190e3b3873283b307645e0864310be196c3a9853b0ac6156c5f38bcd0d9e118487d83c10a2a448c42b90290caa21144308b0301861d7c24c857b06f610bc94b8623051609aa3afc1d91782217c3b48637098e1d7c5f1475390be1da431b87530ebf1d7c7b6474f8af60dec3a747538ed2262c0ec8bc10ea62f9c2a08be30d96131c32190fb0782145442b9123108a19548228b0301fe4e423a9c85f0ed218dc3a98f6c90bf190c3b481d91782217c4318ffd21f6262a42fcbe10ed2217c4c5cc411799217e32184310ed207645e0853d21f6145442d857b11821cdc5f3856310be131c5f1485f8da61d447e447378a821cbe367903a8c871da45d9864317ce1d5439746438e6e3d643b48bb30c8607645e085410d9e1cf481d865517c2110c581876520711cde5d9876903b22f0444d85330e5e49bc39b875517c62d6c5f386c7098e1b0492b86ea8ed32f9442f876917ae146c28b8bb31eca2f3242fcbe50ed22f5c4678be703b22f043678541131e262c9ad84c3098e13142648be3290652145f0903b117e230443b878110be15faa42c76b20f1217e32686290ce619bc0e880d510bd520e5f2876917ae10bca42948317c14d6e5f2876917ae233c5f381d917821b3c2a0935b17c240ec46087810af610bca41c4311766447e31f83790786447a9adcbe50ed22f5c4678be703b22f043678541131e262ca41857b0afa10bc06b935b113652145f186bf0dd61bbc1d381d30246412aa42c635085e1dac2f59020a6b72f943b48bd7119e2f9c0ec8bc10d9e15048148f590e7a181432a887316064d6c5e6548390c244e47ac86bf0e7a2f8c32486550ed64b341458b02a11311b484447698ed2154c5f35481820e0bcc16d547f8a86438a3b4c52f03b22f0436785510a8e2f342a1925517663fa428c903b1e8a2f843b490ed17c551f619e9144a8f714d424250dd8dae136c3b590dca8f318d41e183790886447a4c8c6371ed9263631b87651ed90766089855f131a26440ec8fdd097e0e2c15582a928f5076608986e50abe26344c8947903b206c47f086bb055613041c5947b805605c605f813d02e151e6a3b81130dca157c0de82a923f21b9408982db132226342af838502de02e4179807ca8ef044c2af9390a8eb0ebc1dc8424a8e711ac26d84baa52f030c2135227a3be20023d9c7b30faa489a691cd23252d51c61e1844307fd51be38990fb08c21aba81fc4430cb640fa82cc1fd20b14e7e42d939ea4130e841d292fca32f21dc40341a1867e45440d0919706e24822928c0e90f150a160f98285067e4942a36c3c110f90dbe31f836ea21f14fc88751418a96450223dc63508f516ee36685baa6b7156c9ad5115855244522a6cfb300fa0114212423f8a9a410a0d0c641067e45440d0823f232e0dc405082a2a8470a0ca1143e9878214541f4546b8bb2417aa34c11d0f15461619c9184a8cf1abc439546590ae217444988790c16)) (q (ReplayFast.packedGroup 6 0x35d412f8de5048600140298ded032201343f48d44809b01046f0803d1aea097c6f28191048602ec026804f00a201540de92190466061c6ef41bd808237840dd93450176010c32389010b7623b20c8c0bb007a35d410382111a8a18fc90c418784fa0ae46d44149882237ea05dc03d1aea052405d814900e601046f08df9043e061c0c885c10379087e01e8d751bf232e49554191807a35d40a480dd1bca37c406f8dfb01b6351403980411bc237e430e8623030e3d2c0de85bd1c0e1a4c004892714ae0d147de89931f7223cc947820f1bbd052601e8d75008237846fc803b0322104420c8dfb045616f41c88e070012087c1168927119a277486586cf113e264c0a4816a845b087c0208de11bf232e401e8d7503224aac115838d0b7a107c20886930d1e37c40208de11bf2170401e8d75011e0d3c01d82db251a4d3c46283451191087e6fc803d1aea32e40208de1032208ac9558187045a233c1c685c1043e023c01d88d100fa4d3ca404009801219b46f2422d808237840da822b9bf201046f08191197200f46ba92ab030e107c2088dfb008606f40eb81db119e37943498e070cda28d42dd8a56843f01ec1c381bc832300f46ba80411bc237e465c826125550026335803d1aea01046f08df9197203740eb825f053200249558e6b0cd601046f081d7007a35d406e825f053232e46fc80092556087c6f6808f0322377c01d85c11f7a4aa4704834f1bd20b6c15988c7269d002633580411bc200f46ba825f03ae037414c80091bd20d3c7044009845e351401e8d75040e00140278053242600220c8c21d04564aaa004cdf9001232e4103822d2556087c10e8190845b081c116822b032337b46ef82b3032103de15580f68a9f1b7c2a754c58ad6015a988c7930f4a4c420bec0d502f91e5e3cb92d8a98703ac94e54c187324122a5fc39d209152f63d287c100ad4c46988809ca97703ac3c554b983ce3fea8eac11523a9494608a9250a96f011c02584bca96b2abca1a8aa8a9670bd42785291822e03b4948545f8f5e517aa58c68d245952be1dc84f081370204068809aa95b227437554ab81ae05d2a54c76d2151529e3388fed2939529683f945f8f7e05ca848d09117e6517c5d545998a5e1662848d091064e0c945b154a3a12a320aa50c1db03790a060e780d5050107a60d981e8a92f18bc28d8728a8ab1b44a37542d8a2a31ba95dd2bb05cd505615b9238a7f71b442dc53d38a7a438a5e0c76d178142569e9851721294f4e62d851b18194e3e14e832305754d4e19981d8a623003498952bf819e419608e8172897712ec25e853b06f616ea7fcc3b920c916ee82d8ff90b7547fe73b8f370ae23d128face771e7e15e479b51b39d9a3a441078d66a2a718449885105827e414287cc6410bb616aa82ec5770aea3cca828c11327a51d868e7872a8a5b1d842964f8fa69e3e3a827c33d1ed53f9623091f49f4318bc35f85cd24ea43ba5f2c6bf17c93e362e593bc9927145c63c94549923416c0ec4c799ffa1dfc87a869f19091b6e32d804b008a0f0c827465f8cbe1b6c9b64c738cb61854205868e98cb0ebc1dc8422989340d46399458983f17849b847f3a1f62f3c39b8bd481f71fcc15f401181f600440ca4be997d215042a18c5697d330e429f8c2e974311041fe4b49a20a02c256ec56d1ca9225636c8894949301fc95f4439809610e2461c3c306da4fd2291c8c318ca44f429188c30ab63192291c8cf192629246248541118631942b290f7183e148c648877121f1148e461852318c9230e46185371f1a230e52488c30a7e14f464992d71891230e5248c910a2e15948d18ba116922b744678c930ee2407c5f4832311860d147d04b49a3462e846488a490a2e460445490290d8631e45a488cf1926443c8138c490262510263cc3270c621b0c4678c9320ba407c5f448c39926230c7ef8c789f4346145a44a4987da29242a98c9294930fb47d08b4914924cf460f4a4987da3e845a486431922407c5f48a4915ba0c940f7854718ca14648d18ba1053a46044548fa5281e0c427d0c6431922292456e8631203e2fa47bec32503de0d14525c6551f9529267be8ba1149629240d04f7d8c8632442a38c651efa14642988c1e9efb407c5f4864319221b0ca108b49068a4a22642c51921dd320635986bb290131e63948c790e4d31fe45383ec98f31b0c5d086310c5e2b747be8c1e91871d0c3a0900f0caa1b3c6428b49204631223a2c54308c2230c8d983131176181c3a24c73875a0e4a609c6a10e492f6e292846d22a52e4e292915296771b343a24ad183721df21f6c3ed18fe0cf41f6942918fd28860899414943f0f3c05f842c931f0cdc0ac47838f060c421f6c8cf05090f96289815c871f0fb42fe83e4850b0a143188ad10c5e304c313838f18f2320480f8bdb143e2e4c3618339271e263c0558b3b0c460d14944851320a1287e5108a1f10d10a16142901f292e2f6a142c38f18f2320480f8bdb050a0d1459d938118e63e8492193fa9f431b34328901f17b60d1459d865d051622c44548f590e7a14ec7d081eb19113e86328859b203e2f6c1a28b3b0cba1c545108a1f10fa0efc81a80c30892113c7d0428599020a143288c730caa2cec1c7938118f10a161c78c791902407c5ed8fcb03e207bc59d8ad1050a22a47ac900f29410a1680f8bdb03de) (q (ReplayFast.packedGroup 6 0x1e0491f89f687cb087c478862900720fc44d883e52542122c4d486bb08da1cdc4d688bb221e145c3bf86c30e5224fc18f93a087cb087c466422b881e170a10fc035007214bc5d080390a5e087c86088f10c9a00dc4de86bf137208aa10fc91711e218a432680351436087c4ee85a3293a4fe418f83e48b471afc2d18a04843f286c10f803913a2146464287290d7e1b0c18f89e3128a37849d04917916221dc47886290c9a00dc01c89810b5e4e242e5821f14361904338891704ea238c478864d13ba08444a4491791e2193400c891113ba245a4c0c8a91f4a23c43268019043e286c4c089dd122226dc80f8978930322a47d28019122e26dc80f8980924b1b3c51948f18032249c492865511e227c410f8a1b13b627744ff49f1924e379429188f1006e00e450c89b913e1379600c8927124a195447880392542276c4ee87e913fd378635d909c9bb71b1c3774d758d9e150493e4c1f8cae307a525c1f1149528fe1928fca92bf1afc361895e91e3249c4784a338a821cf24ecc32b236926de1a291ac86630cc411b4959a076255e7ef93f8929f0f6443e48f187e226da160c11305ad09f632686708293407c4ce406b806e00e48a740199aea09f4160803900324a844f486cf00d622fc43b886f006e377c2d785b10bb619342e586110c2e189c51f86711bca225a035c06d00d601a4037814900320b0482d873d147e19348708a4e84fb006401c92a1213e255c6ed862911e2253c236848b0a261c8c39486c3063e09f446a494f92ae376c314803900324a844ab88f1213e1b6417a8bc112b21c9439486c3129e145c4a44959863e4bc413e907711b523c6036806b00d201bc0a482c1116222a443b8f5920b62564478864d0e5e238c0f9906a91e3006487093af11e1256616088eb13b242e43978a3292af006401c92a100da01ac034806f02920b046f0895720b6276439790a51465255e01c801925423784318909f058200dc45f88bb10de21dc3bf8f77128a255c36786510b5e42942d885cb12b2184430b85b90ce237960d290689bc34bdc00c4ddf807242945274ddb803200dc01c90a50b6219044784dbd872e36a601f92509aeb1da400c4a35946a275429f89d09a8b1dac3824d2ba03a2622531c131288928d62a0854313ed082e326862924f90066105821f0aa2006250dc03908da14742454a118a86426a4eec3c10a32448a115c6c700721234115848b098626a423686eb244e26b24c9c1fd03763d7a473c6a52075082e4ee83f105821ce43888069006a00dc01c806f11ce0fb44de945b0b62249c3b886270c82148c22e820b11e9239e1f882c100d200dc01c806f1326516c2d88927144a233430a86411432117435f851311ce46244548f5927de14ec81a499385821b1c4ee83f10e7201a401a8037007201bca2d85b1124e1dc446686270c82117428989931386237c4db86bf231219348fe88af115209c44108f5923661bac2b693ee93271c4401a80370072264c4f88a4f041719342188d671d223c94695866f07b2082c98f49f18d8e00e435f9165115e22a441090290dd64024261848908be11b4235941713a1264e47c88f122ca193421892748b0314fc9f742c1806e16041608f7b139523862958ba0919b01ac01c806f13250b06a2d858111c2298c53586bf13ba233450883c10a32321445788a9104240a416049dd806e00e44dcc5cb0b5d0b062c088e114c61afc0358069007201b4037814909fa117c35282c0919b16044938a5511c2298c53586bf00d601a401c806d00de11b44dc93f911661e04245851d1456052446649b98a36151c5154993891a493c2454927806e00e431a85b091c300e4856858100724a844f88a110b4628ac84f896d07e2272c87d885b1166516c8c88a6a8b033ebc2c0915900d600e403788e091e7131c36586ee91db3e5c87d47e9807242b23a6c6290e51160601c875d1f5a1d3435987e90b021222470c6b30dba13c424448d18862324a466c431215d23263178e7c918f389c15c8e3e918b1aec24547e980721f1e359848a841318c438783c126d2082497c45c1824636f205dc0c30175107e35f92788293052403e841f0a7600622d1c52f2181006601b8039003216c40dd86171ebd1686061866904d6099431181bb1891107e089853b27210fc631f938880330064624861527110b06896848884fb0a0c11b422d8a764432115c0392201087e01c84d721a1084614f82ed292506f614f93a08323012402386bb0d660b7a0c3c049008a188c30d826e8293012c02480450a7602ee334930904dd021e37291f8801302ec31f8008809b03749d44009817618d401e8d751bf205240268e0700120642026c187010e351402680bb007a35d40208de103b616842d18df51bbe0f74470820f1bca037414c4191810e35144dc83dd07be37d4701852f0906286c6ff85791bb5061e32080ba810f02ec3208df9007a35d42088dfb0176185c3088cb924320f541f88e031bb6014402a87c6809b01340c38d44809b021c103804d007a35d40208de104be37940038053041e377c94782b1058237a491c8da8830f021c103804d007a35d405d804f00aa014c1fd81531bf6380c6ed8da90aee4ac2043c04d017600f46ba81871a8a036c0438235037a02b20c3c03d1aea01046f0825f1bca090c00280530fd101360208de1007a) (ReplayFast.packedGroup 6 0x3fe221cc019087126a600c8f8e934700648a64451803211424cec0192195068600c81a0931300647ff454d803215324c0c019232525e600c934e8a2300642884479803211e24bac0191ea1090600c824092db00648204509803214224b2c019210521a600c88688547006415141e38032078a495c0191255025600c809492bf00648a14201803208024a7c0192499252600c91d2928b00647c4493f8032439a49ac01921f924be00c90e4924f0064837491d8032418248bc01920250f1600c83c49223006480b48a580322292485c0191f690abe00c8fb280570064015407d803201f2156c0190d720abc15681f7232523fe00c91430d760c5247cd483293922de00c83b9116d23d61d2909891c3010c470474b8c621d2a478c0cf26211d1636787448ebf14fc3af42118a2a084238ec71d20b123ae361938e9017195440548c387862f82433c66926b5100635f8866879f0454200425f81d64a62060c3cf0181013612f804c88eb11d49fa481b88ea230a23bc2ab08ed002601f8008850f0a1c0d9826482f31c4c0bc47958d9a4f5234cc6c32511046e36392688003046c00040378a7e1a62007d3150ae24202002c3dd10361e5404e8005001e00da471c5bd21d1238606b94c0846f0f7411b48df822a03a424b837f252517fe3bf8803053a490c2ff830c91330a0c1a840a580320de42389017078a02942034147828e226246dc3c321fd2356022804b1052413a466c04b008e1b5c26d846b097920a63088615084d1fa6074811524411ece09281230ddd1e860248045008e0b5c1a782648ea715cc734474b83de0c94a4d872488431084a0846d3848a070c3d944bf80324d3c25f430180320c022d6c0190ea51436372928087e30324a6143e59aba35b43748d6886ff1e8441480b1001e0dfa173c11f056e0b9a1ecc35b072e0d9a17bc2f723f50d0e36c870a867f11ac36b90a2866301d403985f686530b5c8d282da84770ee4a584237819e4b62108c43121f614f48148861283d052631681ed04ea0852060c1ff0182025a036c01900fa078c0f2870680d70064072809503c61c1a034c019008e425a01bc03307ba0e7c89040198422006201ac6c327f100660a4892728b601ac4678a6b14aa01a44d192ed00d6233c4938a55003224d401a88ff04ea193c4588877068500d601a8271046d00d603588cf00d2268c0a4892714aa1904035945b14d618a4191803728b601ac53586c3006a1cac01cc5130672057201bc8b110ee516c0358a6b0c52006449a864f006e00e433885cb0b5901a60358927119e2954a2d8a6b0c5205243618019126a193c0368069145608ec47f8329139643c4218922a8477516c0358a6b0c52006449a864f1eee22c443b86730ce210c42e587e9139501b60358019126a09c413a833111fd01a603588cf006a00e403488e1139501a6467832b1f0e01ac4938a5528b629ac314870f003224d4327814900d200d401c806d053223fc19381ed1eee33cc75d8d55129e22c20dec6650da61d2a0a4c06b12da456403586df12d901be230850280d7516c03781bd149e23340358271047501ae037814900d623e20a4c14900de06f452788cd0caa1c4400c8069006a00e4036820703da18b414c8ec31ab633e41a183f1110a270c1ec887a829306f400c806900da05240358298829301bc0de8a4f119a052411dc275046e23e20a4c06f037a293c466833f14ba08ec4418f59109e0d140a4423b80de06f411d8a4e867f01bc3b6833f14490d0e01b8039271216bc313850c867f01bc0de8a4f00724a844f48737117e21dc11dc037007216bc9c485cb0c4e09f20dec33f063e415c19f831f00de08ec0de8964847701bc19f831f04760c841f2899c867f2334335806f042226344b28ddf14ba1b1c0a4832d853a480211dc23b00de263401a8037110223e211dc06f065a23e431d823b216e297211dc06f006a00dc19f823b13390cfe363831f119a01bc900829d067e2592196c343068218dc18f88cd0caa23543b2832d11b60d140f8829d111e480440386c70d9a1f9c47a90bb11d5234618f8f6a919b0064037945b125d1fa601b803926bd168e191821e846f0ce411b43e5806a04fc0aa4329806a00dc0fb8329250d0a1619c8298843f0d14525406f91e2006401c821f00de0a144548f5907ca242c4d8873713524a844de884f068a44144ba43e58a6a0f92142c06f07ca144c47886290c9a4fe43618285117e21dc29a8019006e00e4485893f0b5e45442e593df11bd0a1601c806f11e20f9428993f90d7e0a14950869b043e40ec29d8a3521ee233439b89a8850b00dc7bd89bc80df0f94289821f11e218a4335871f0e7201a401a8037007201bc1ea845d050a10c43f487711d22359c2d188b122ca43c4394895f0426454447a45a391e20a142188039006e193431485a28fd30a14478864d07ca144c3f48737086218a400c80392542244484f89450d864fe445888a910ee3e9433989b704ea25e47c388e28fd310c43148037007222fc2d1c877137219ba142c21f11e2193439c80390b460a1495089d513ba1fa44fb48cd843e27543678019123a23c47f383451a55168e10f8019123a0f9428988f10d7e4fe44548f59109e0d1480f898887cb087c46683e500721234261821f11e24a84245846d146a168c39789d511a227422d1c8c11fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41c284d924d50fa608986e5148e3f8435d84c1071620b219dc0b902dd07560ea936681371b8c2a2853f0a7a14ec33083910ab20e1c1c68419189a193c2ef8c01086218ac41a8abf1f0e2f240f8809b18a60cec2e293cf0b962e043378fed24850cee371866126da20c40dc81b500fa02e40b7816d021a04f4015409b8a7a14fc55f8f8717921b8c330936d0a760e344188387124e30043158431078214544f789f30e2e0cec41b809b110a19bc2e585c5036a446c7b1807d017212040b782cd06a1026e1e085150e263ff4417887b07d21aa42ce859f0a06020404d81330f2120de3898673110a3ff443d86a919ea33cc1848502906b14ec371866126da0e442ac838d1062193c1c381ed04ea18ac21883c10a2a14f429f853b0e2619cc4428ffd105e1dfc43d83e30d521a741b1850321de04c4629863d02da4a2c3a5c0b900f9177e2a2853b0ab20e341c3866111861b8c9b6883100fa06d42ef85c488331d2c2ac838d070e1b8c330936d08321f8403e8831820e5204416c17112f11f8622790248ea30234056474b836a17949c9471d83f2028409e90ce88331564371866126da10642ec90b10372245c086813b02d11916a40891c8ab34dec2ec855926f619843be81db143e1b8c9b686450786230c21183bb00fa520492989788c8b1594121855926f619843be81db15a21b8c9b686450c3e4b7c48b464588460eec91d460d877611722acc661143e2b44371936d12210e46371866126da0e422a2c53f0a7a14ec2a286e30cc24db42ac8b29072340341c881130372287c49f84c08ab31b8c330936d243a3d340dd9023071a16840618f5f10ce10a40ff809512f252022a2cb4728ee311a29cc6651e9514767e78426871f09d499c43418e2651b2183c8ff236d06864a68323130d051e0a3831f06560cdc19c81a1060e234c29c88d8860f00b4018863106820c1c49d43418c6200b40188033230222c445788330fbe1fc410d81f70c1a0d041f5897283430ce4195833d063e00b40188033133623dc0f7854504361f8441a83410a3a27040d0838f0bd618d421790208a8b18b43198a4d138217aca0945398d864dfc0fb452d8c52476439b41a1805a00c40d0451d805a00c43b5851d0a5a0686511899b149a23dc0f7862b0342400410d452d805a00c4019862f0e5222c441987df07d6183410d88e5034223ba28ec02d0062270446e897315560c1e0f783070e5107de36181f688ab17ac34742a18c5a0a820d0c02d006606821f3c3c122450d06019802f06f214d46e4431b8ca22002183d31704350ab60708298828f07f40a342178eda41e20a3c147042e278483d8a6113c2190c52d859b0ca2440c4dd862f055a20b44198f591162403c18d90290c5e1c3c1e08519190a400c394869f0d860c1c281895d22fe265a10bc64314b640cc2a389bb140618bc1e084610a32085c416902909fa150c2a98a608637151c50142ad842e280c2a2802d0066147426b9089077e4ddc1f34217805a00cc1e0851907d507f63b684e520f107de018802f06464f9a0d0c431071d051e0a38a3d034231044fd41a18342051c51e81f7228a26d428a8643142d07de0a3833d147906860a38a3d034226d429c8379006600bc6e441a1834207640fb8955053a051c51e802d00660f040fe83eb106220b43f89029042e18f415686c1147214b47b68a170ea2505c52142ad828e28f4018802f11a20afa10bc02d00660f040fe83eb10621fc40d081d903ee255414e8147147a00c4017869f057e0c7ca1441fd828e28f431586331462191447441f7828e28f41a094288343051c51e8333028e50a451e4147805a00cc0d081f7136a18bc0a389b913f5051e0fb89b50c5e06840a38a31006600b4018871b079a151c2368a170a3607f445888330fbe0fac306821b11d2219498c81d91242087c5c98a4283fb07dc4da851b0c5e1ca40d0c1a111d20c9419381d926fa25520d0c1471462232c0d0863b11960ab48a441f7828e51e451841a183b20c8c0d08954828f232c10b89b503fa27ec18d81f7063e051c474832503b214944d1431b842e26d40fe89fb0a36151c50b41f7842e26d40fe89fb0c5200b40198729116220cc1c785470862285a0a3c31b03b207dc18f8217136a07f44fd83cd0a4a051a18dc32312aa232c0d042178c5219ac1e1821703b226c44fd831b11d21154191886912a91156335821703b226c44fd871b0c520f0c18d88e92336248410f8a430ab243da18dc02d00620c940f7821b0fb61f7c7d288b10e961ca4098851325a1085e10b8f8711d1085e18d88b1042e52749fc8975138627ea10bc3c30c521b0c4aa863f22b61c744748921042e2234150431b90ee1f7c1e186290c7e1c7449082a111d23ee43328a43205e18a492b827c854300b40189402842f193c31486c312aa417c8ad85cb27be23a20fec66b13620764314802d006200cc28c83c107d620b441b883320521f8c45889bd190a0c7c34f86c30a06255409882a108aa0c6c47481eb03fa085c13a89209387145c8198a16936326c44658323064a25540d088e8936328c4314802d006226c4490942111d207bc10d87df116226f639485170a32285c81989b4937314641e087291fe60faa4d8c629119e087c5214869919621a24bac8cb064e0c944aa897503b126b68ee82b90f9a1ea41e740198032) (ReplayFast.packedGroup 6 0x22a47ac905b0e7a180432a8893053a219485292f7165d219e8528c069083255c39b45a18d8600dc5fa862f21e2429445888a9185e21dc7ac8fa50c9a40ec21888410a7619cc4db82710b422c72432cb2d23920762420c317177912768d1819101de149429b848108d61aec22f85350a5e0fb486d8513108212745c18b6913ba19348528b90893b1b3c36190bf180643bc45788a91eb22344595849d22222f2a24ec9f90d860a749a4849c90832fdc6158b770c5e0f04361872307d222a409890291f4a13f429d8317177e26dc7c88b1e904714fc42f4705866e3d52322c69b0d9e30c42f0c53f2276443c42f8bfc865f4db451d41918a4a14dc235852f0a6a117c23e80ef104617840c88c25290a1912100c32f0401191629b853508d61494297845f0d7611f407788230bc206445ff86cf184240ec6128fc5117e21bc32285db183519167e290b50b96069444b45e18a8214fc61941918a4a14dc297853508be11ac23e80ef1046144c2f0864521ea216442d88771182416c0c88705189d06460c888010e6e195491e826f16951c16625862b086250f42e58fc48c8b30cc5048a0b18ce1b3c31584310c9a40ec45f88c110ee1e04339943d0afe15ec2fac0d503a20ea4092904a8bc303bc29285370a5e14d422f846b1046178442d94170902429463545e188fa11ac35985371182178436791310be91786460905b189e178462245f5a0b611f435985370a4a17d46358c610bc317846a245f58d9e416c23e86b30d76117c29b851310e6215c42288410ed61c1443285f51482191485948418d9e1cf432a905b14be322c1378b4c9047144c1f68c3d18b2305436788690782219c42b885b108a2304891905b0c9a31d463d876b10c904062ec93bc81df149429b852f01de14d422f846b020221a4363847d0902144c41188bd1176230442288211ffa1e0443384c70afa15ec24c849b085e035c1bd8841252221fa420c4c718162ecc63388410cb6283423886b70d822e2c31a85b1033a245c4c08911011e109a434c5410a863162433cc590e923052411c823144e3164400831b0caa31d41378b3c90471b1c289854120b61cf432a8823141a31841378b3290471b1c2a0873d0c0a416c263913309fa218442b857d0af6211406b91f109360e6408b81730f7e1f0441187a507024ba41ad8dc6820327b46198bff187a14fca0b885b118217fc82d8655188a09bc59340ef8a4a14dc86d846b0d76117c29a852f10ce03bc8d1886881df1b1c23e848108d61aec22f85350a5e149428988cb01de2344595831d0201234632a850f0e7a0d1480f85be81df1afc36380ee91971afc45e88bb10421dfc87793f91806301c420cf8d2011040635f86c708fa120422f8513020203be2a080ef0e7a22a48f441018d7e14d429785250a262f2c60190ef020222ba24ecc5504df06ec1374101904214bc29286c70d76117c98d8c552346469c14e8b8281df210435f86c7098e150424e849b2272126439e857d0af617e430081170732035c391878d115e03bc4109231020240243778dc70f6a074c94d48698d7e1b1c5ba8c2b17ea459445788a910423e9418b8bbd136e0a7458e91a7263630b2433c6bf0d8e149429b90db08d61aec22f85350a5e144c7f2803710d22fdc5bb90ef115e22a47d28867062e2efa433c8210d7e1b1c4db829d163e469c43348698d760bb48d04867a63630da41bc4db09ae0fb241ac1f525e520be37286e31f9d202606792908f2303aca0a46d38da64aba3b1c02d01a241221ebc62b10ee0f5c43e473581a64b622ffc6c70a7e1cf22aac3230bfd11ce2398555144118de302860127b5181e29f83330e821d0c42d91c08bbf031c840920684df19843be838d018609bc0ff81fb12f200ac08691c48a8b0d148e843338a7e23043a0853f11820ccc3a145398daa176c38343338c6e159429f88c10a7247dc39c8545066648f43679023189614fc31b8565118214e48fb87390a8a0ccc91e91cb0a46195430386cf0d4e20244c985df061a0c7c3b146378aca14fc460853923ee1ce42a28333247a19543678b230ab3157c1c84545918222cc29f851723790cce2ac86370a8a0ccc460853f0e6a17848e394868e6b18dc199853f1182435c3a046378a8a0ccc29f88c10a7243642ac94771689156629f88c123551516199853f1182472c2ac85391916219c3a186550a89156629f88c1239622cc28b882e86671d9431b85590a7e230429c88090e6a0c7c8f793530a7e230440491cb0ab21d0c3a086cf0c6e1cd418f91ef23ee0ccc3c845598a6e1562417c7410d9e20ba2acc53f1182471c29f88c12396156428988b3105f14e43a087430d3617e432a8723105d1566289853f118247dc459883710ce1d043a1869b0bf219543918559106a408c62548678a7e23048e348658daa307c2f0837b0e0a130c24c48378a7e23048e3853f11821d0c28988c1116614fc2fc883723761d0241bc53f118214e4622947721a520d632a85e121b2521a417c54519151d8e3b18faa8f231e4441745df8bbe2c123c8d0e10f2120be32a8afd160e43645824791a0462f122efd0231785156659390d9169515166279023169914e63288b3a89833d340dd828b207210441324419824e4a921f4c3c1190a146493d409b8a7614e429f853d0a76026c6238a4702260cec1f482f105e6)) (q (ReplayFast.packedGroup 6 0x10a46598a4b0e02334408f8ca888530454654400599ba188430f86190c261c5c51d8cb30256292c37e84290a6a120c0af80b91952397c66d8cbd087200140758c9b0f16054c90c80411cc2332a51dc71719ba28ec1cf848319b528ee6d48ca88e2f0ebc38c8717147a32a45258cb3149a04b466881cf03a6333c51d8ce6949b13c424782d094970ebc2578a43825613c251fc5710ad6349a51ec6fd0e02339c0e98cd094771a2437e8770947334b467585711a7128d6672856d19bd28ce30c861f084528c61149342945728ac51881d103863a8a518ca2b1d36071c75b4a2b838a074c0e78e9e944b074c9b94a1f96aa2e041a28aec8dc33ad4771866d1dd512f637084bc943714fc8ca85fe8b4307c42d04a1986da00aa50bc3b308b9282e3d9904a89df0bfc3b6835289db13b42774a09864a07bc3188c13061928162e69276940718ac43b883307c6514433749ff8d8640424fdc1f30c8218924fbc1ef147d27c63188f7c93d31c4c21883c10ce622147fe944310f50066022801893c70ecc91649e18306068a4edc121024a049c6d84011823e0adc00845ad81be011409685ac93ab03a491449d18e1e45c24e5c07727ed270e334929689df13bc4dec93506ad26ee70b8dad056e38424b9c739136a25cc56049b9963e150c59549b5936a14fc2a08ab2936b2b2c29e8abe936315e470f49a3979214f45ea454d8a1615324cdc3a509a9265e06e807c93270f0c3308426930f011c02482d683b701240ed807c92eb044c19449738a862ad24afc44d088e01f24aec95d0a7e15045ba495d9706150c5bb4957972e2e3429e8b8092ab48bc79c494d80ea01ec14c493b8dae51ca490ce151c3e19b471248ff818612ca477c5710ade3cca474c383005523962188bec88e711cc0ec45018782145428047218bfa1a7c39084fc91bb10c47c548d98eda3eaa469c3450d310f4e1e883d300550c3e0f88345061d22ae3348c888aff15fc455872891a31b2c4368821234e16dc24886ea8e0b18ac21886768b8b0dac27484888b43193c801449da67e22fa18bc07922a908066fe83dd1a8d06466a88e6307ba39b2080c8290d2903be18b8201032203bc292853721b61204359845f0a6a14bc28987050b42316c6068bd50c5e468c5c686c306460a7439588b1115e21dc9a4889318c618040808c69086219bc2e585a90b5e184424e45a18e0a0c5c100819101de149429b90db08fa117c29a85130b8a1684465862f21f6216442d8877116645948d18ba920f23f143b585cb174a10c42ed866f0c962e7a465d1a316e5168636188cb1776168414e85fb0bfa519a465c6c327a517163828317040203bc292853721b611bc359845f0a6a14bc2898a2f182e2f7c31783c123462e5c3618323053a426c395853b115e22a44189349205231dc2818661026205b405f80b912223e8c0dc91d700fa0ec42e2487f81aa219e26484c520951c16100819101de120435d85350a5e14dc2928c2918de320c87d88571042219c5d58705066e325c1628211098e0b8464a8f8d0de1219e100852f0a6e03bc641852518de14d461490fb10b221dc42b831717e6436c23e848108be0a744338c9704221b048d38c950202323a433cfc5214a176c6478c950b962196315843128a5208e317926121f50c5e35d83168403064407785250a6e436c235845f0a6a14bc2898c01186a30fc62989f50c5e08045c086c30b422f244af882310b622cc64248238782140c0988ff48b431b0c14e83230e5622bc0bc88930b36026a100c46b01de149461a853518020f0429b8c530c5e27d42978c3f21b611bc238845f0a261684454902921ea140c29d809b026216cc2cd8201063a2f24594865303e2400a2f0c3a106cd168623586bb22ca1c14628449d8b8a19049474191832211ac077852f0d7611c423785351802149461a853718a630fc31789f50d461a6c42f90f10a76026c45885b3063a2ca4329834103e20c5c5e4431d9892188c48b81b71ebd0c56364809b10bd064607785350a5e14dc29286cb03220fb46368c27062a325a0c8c6d101de11f429b819110ca323a0c8c6d10d3603bc23e846f0d66117c29a852f0a4a06445178c1718b631dc87183e90a7604c47e288310bd2179c3a5816c832303bc23e85350a4a064218ac53d10bd0646368819110ca318a0c8c6d10a7a217c4328c1c81df11ac29a85250322468c24e831d01de1b3c5b2882316e903be18e8191093a468c077848108d61aec29a85250a2616842f08b7516ce18bc8528b870e6e10c445f88bb10ee1dfca1e87290b960c7c2d486170c820c54322ca87064a2d5a2f0c5250a6a11ac24080ef0322468c24e831d0b4214fc32288a10bc242945bd464588be144c89988a9090214d44a190a516da18a4326872920560c7c09888ff16a60c94541864102aa16c4050819b122117860c8849d0a4a14d4235848101de468c18e85a113ba22843288655214a2bcc97b873a8b432df45c48b6f13ba2284328852302022e6a18ec191093a03bc292853721b611ac35d845f0a6a144c36185a10c8a17846188c090a8243c445788a91eb21cf4300865511262cc414e831d17a116860c8849d0a4a14dc86d847d090211ac23786bb08be14d42d086cd0d9e219c29f885f10ca2fe2433cc2d10cb176c7e245a18d86144c01b85a10a82210443390f1115e) (ReplayFast.packedGroup 6 0x16a42d78cd50c22184c30a818509461af4256923a924314d406f472d81be054c6ae80df19ce05444908cdb14b632da2b0c4db0cd6037c396856086ff222c1bf87b482071efc3e087af0f26482c08140ed822e03b45d94ce5911641d496c4511a7721442524c2751545266e4bc82da91f303240ba400f81ae003a47ac64d11f112ae08e84aa91e315e447a45c1823a170244cc12513351f8632d87e08b8b11bc2e241478dce051a1c7c62d071d0b9e19c889884c3072c173408f811e09820c9c1c1032508ee2c8823a8be717cc0cf4475879611d23b0c64f22f5082628c820880d70ee4035474b88de4e1a332c6c30ec112ae0678a488953192c7d040df895201146b4812d09b2037c0f3874a81bf35a4254834b01be136c26c812d19ca336c2558d4511e215ac0a680571f82352206fc4d9025a037c208855f12163f72255cce7149a14ec25586651bcd23c66738cdb14b633d465b906512421f040b1815f11e20f7c6ab44a9895241f42af811323f128f60b7932f01e600aa332cce71a8a29342558a3c8ac319943b886dd0ac135ae0b384ab02d935a66ae83569acf1afca4e4d5d89b619ac4678d5c9acb41f46b1c55f084912a625484b102dd357619e87709aaf3ce46e792c11bf92e860e787f8945728ac9478ba09aab35bc6c582b71afd35366be879d1aa1352649092b319cd1e5e2bb94aa81a7034c3cb4d459e723d2476c4ccb95aa09d459f49b58cd2332a23cd3d708f125ce4b989b515a90d76025802b12220d7424543db87b63cd46b583dd1e4d09861308fba9a7f3f6413e43e1982e300c2a18bf682f74b940bd43db87c2358c1ed8d6487c30f7c1f08f228cdb39e471d866d1cd134f64bc938481b3036406b80d51d95036671d80d91cd1264e193832117710ff64c983fc9a7307749478185216934de360900887a70f4c968419f833e48ca699cbcb0a322f7228ed2410ce50ff61e192230a3a0ff2697c52f0b2d0c5e1dc8316840308046fb4d2d823a045c6d54d2b93c21892151c2a3059134a60a68354947b28f470545a793c2169c3124d279aa239dc1ef8e6c9a4b03240678d409a43146c28a8b329a272cf459585191621342e1e1930e947b19b46fe40cb947a032a680c9b3138e14545064cff8a2a2b2267cc3ef084d26ce4d98a270a3227e2036c0e100d933d66ad8d6d0cda359a673cce71b750c5e18b84f099cf375c3368dce99cb3cdc76b866d1e8d338e1dc845c99bf03740364ca1994236ea66ec5e900f9336e7d88e3c9047192c0ec43c98a2e208a056c0890159025e1e4809694330f1450c8cb8833306640154cd58c824caa668c1e5132d08f6308823c999f244466746f38d822244a5646f18de21a6c37941e9930e07a403e4ccfa32e00aa462c2db12f20db4462423396e22d9c28b8b68844708cc1114ccb84d6188c2134cc595c60c8c54f4cc1a436122a65ec02f023a412a65cc02b12220d82463c5170a363022159c8c71b5e36c41598db2996f4194659cfc1256532be19c892706a132b6314862d287132a63149275193d328608e94ba993f1b0ca4e47f982461fe264dc33906a132261de904694b7322406a8a5a9913296c06c80d11a99129e1d784a698570f0c2134b939726072c0e98e968107020c38c4c1385d24a3a5f0c0d726e928f606a8a3c8197032c51e4bb3a8be48a2082c117020a05ca065c0d901952e860e581d31cfd2e4e74281cd1dd12cee02481d700f9231e46382b5056e38a2568c1611c2925562b885791da123be477895494d7185c2d446658cca1dc22e0c9db0b8129860c3930e947f035c51f439f873e0d9a4cbc045132d005e00b80ac94bb07147174a5b94b6033c06b8d5694b735240698e3494ab245c7d34a4f949e295406980cd1a7929566a680c71af5293e06780d7019234fa06dc04501b601f251fc0c91b4128f68f68d791b1d28ee51d938d1d9d28ee2bc85751d911c5e1d9871694733fcc97e4677877a13c233ac6770bf219d24aec6290d7e529a1f8cd911c7a36ec1f88e148e2f038c38b429f853e257251ac5170afd198e331936c946729fc53a8a790d7e0fa2398c8650e6243ea134c43125f902460ff809104d128960ce89108197032c6bd4a178bee197c03e49d580960eac03e499b8af2266a4aec33705911b4e08b86d292af0e746d447b186be122a38cd4a501611c5e00b8fa88e03010ca5f442981be285a07ec11d258e03f2162c99914ca0ee4244425f823e4aea11bc63928e10016002823704be15c4656425f995e08de0028a331472159411b825f1a5215e469783af0e0204b45258a4d1971097e2b2856f0ae234941d78701025a292c5268cb6846f001411b8d010ae233fa11bc0050aca097c11b8571147e0b140a9815108510b1638d87190d72342c16282b5087110a62b88c9f019e047466080eb259108de002811d146628e42b28d290af215dc6978d330852054c0a88ca1198a03ac908823709063482214c0d7023a00bc68982b502e64b6c3e1800701d2289465c8d370dfa292a12fc0051466123c12f8d290af234bc2578cb901d20474906425f891e04742b785711a4a12bc65b89d501d21ec2002ca3314721c6c38c86b90aca33746728a350ad2338c214800501a6036464d8ccf029e054c1a78cbd195233541628cd104be0ad43d187af0872123c257888b196510e64ae89568853))) (q (q (ReplayFast.packedGroup 6 0x3b5406a817b02fa09fc02e81d10e8a135435f89a30caa362a66fcd2d0ea60c8c3a294211a2523a63b88f448d6330f45df832316ed06168ae80e79ec6056480f86b1030a00040b08163027604f40ae8cdf19fe0d441a982d7025e4d0c49a81b701ce23a46854cdf99fe15d416b8351268603840eb83c319be0a6267fc2ed136a37ac9188dc08d6306140ac81610d6228ec0ae828d19fe0bd46ef4cff8ee2374c9188e048d63057414983510cb6029c35882730bda4c2a67cc7711e0506160c2815899bf0d441a982d70d0a0a2c33f8fbb0c491a161a8868506a528ee1a88df106a928ce1a29332830b06140ae474597ba2e54641829d068a1d1247ad4a31a5a1d4c6898d43053a0d143a2832311e9268e5ef8323172d092636c92ee830b0224098853b027e268c0a0816102c646bc0008185136a12349128249294634b41208ad7090e344c9968910849302a41b98daf118906160559421294634b4689848d03320d141248d430ea60a743a2832303091d1662c874518791d4e5ca8b830a3208ca124c65b0526092498585a50ea526d651989b5064e424a519cb9516b20c9454449b595a60c845ee49a3934636ca3c1c6c3053a1e0a0bec17d01aa4c024d1c6b1250900067b180008ea74c0c67c46b181c611246d74001800205622bbc0d7252115d635886b905b511ee2df89a2800300040ae40e78886111421f80e70ee236bc49a82f6841b3b442ba8e3a80030834000845707ea1232106c001041a0572151d28f13c23d7a106c161027a02a41068d69091a48941b98273069e2312139cdaf06a108362218db281cf110c1a883551bae1dc2000c0e70002373c22b40cb9daa3b3c2b78e38800305740738dcf02c6058409e813f02624d0c9258d691aba15dc51d80cb00020d446f8848d147635a42bb8d5d0cb61dac1248829084e26d434983bf0796169424382a308be4244139820d0ea63a342bc8e9284e709cc5198a8084e70d141258a9714362a7a000ccff091a08340008cdf090e09d4488932d1a410006000824988f63f3a000c65b105226d43498d210b4a09241398d811b0600046b94dcf9b9e057267fd43519fe52d26f4c6b10e151cb6224872c81cf039c6f48d691bda37c617a87709bdb115c0b08d690ee20d44146815d1bbf377c243848d076e491a6f4c0e71b8d37961a28fea81cf0a4c6f2845702c6196c1a880e7261617b46d74de59bca11242278dae9bcb1a1c174923306e2066c09e813b0055375e222843f060135ae6eb8d6a947728ec8f38de51c690bde07292ff05324dbc0eb82f693f719a44fd4de58ae638da37ac6f50d793786570832517d90ca636c83289b5706ec16b45778aee36ac2b985751ca9377e053812f00f93766a3e87708e33032438c4dd79bae15bc2b38e589baf3c542b58e569b9f038c0564dc9929a48b26e3cdb302b9041624a81049b6729942464db187660eb41b045779b563c2c2bb8e568d0f1a1c345835881cf029c0734daf85e60bc403e4dab9e2a3c342bc8e589b531afc8c74d8f86460c945414d8b8d8e49143764d7f88da121a6b6c64d1f26141222bc4571ad935ee32693ec9adf07bc1a04d5d9aba35ba6b5ce5b1e2e15d478d48f58d8623d26b4cd6923e935666ac8d6a9413200c3bf8a089adf3bec72785791de935b66b68d6f0ade15c47974d6d9cde39d42b68e668ea738e41068e2a88af35b43a9445388ae114c03e4d5d9aba15d42bb8ef29af307d40154d6f9e6a15e479e4d6b9cee3cfc2b78f449ad3417473985731cd91d4e6b587531ce135666ac8d689adb159c2b585691cc935ae2ba85771e61020e06480829ad339ec2ba8f409acb43ec42d83329abb39342b98e4a8333121c0ac86bb08e211bc0ae82c9011206626acc5670ad639ca6abc869190535262df8bde9a8f18ec80a4d458c2a186c34a42818d8e3d3a0bdc28101aa05ea6a1cc7b18ae14646084d33a4b63dc48e54d2d9a662ec2690cd21161e145c58c4ce78c62339a67ac3bd07721a4a673c1ef0f0533965d18517170d337e66f8c210a2e301a66fc5150a36319a66dc65b0859335606a80cf1ab133261de83b90d2d328e79492ad1e592ece1788356949b21e497a4921808a012c212482d837200aa40dc82d05b51c8639487210e4d1ebe38886cd223a416a39ac62f043d1cb6227807c8c7318e49ca46138fc218547e145ad9ee215122b0c5170a7e12fc2b088610d3e1a6c89945618a2e40b425fc53f0a2e15ea23acbeb068a2d2a100c04519bd0616314821e81bf080419c80df069219ac02684bf030a0b5c19c921902be055a0c2c201017e0ce406f834d0cd6013402284bf243211ac0a88483030a11d44d444bf9036011405f84be840308046b244ada3fe12b4736856b1e7112b62b485771cf5128e3148fef0e99091e314903c848b18a4915874c8403080406f866b077248b42359128840319ac06f83b90a6a48b2076c247048a09246c440df81be05442b080ec830b328c6648ceb1962040e0678cb681db037c0a98185077a136c08984dd01da36e45268ddc81db037c2418113030a123c1ab8d6b0b5a296c69680ed020a0802076ca5b01da128c0b987bf0f821ebc3c984ad1b56040c6a144ad9116376439a8d4681db296c6fe8e6d01da387a251cdb91aa2383c6728ddc830b19ac396892101be120c26d91a320e2338c039846b0772) (ReplayFast.packedGroup 6 0x20042a184611fa538fe37192b481cf0cac07344878d6e121a71cc3251c71344e6d781b51a2538e619091a315ed35e60fc8d789c5f1afc88b4c65877a186c6324e2b8db20802714c3451b5137d631a83e10d1d2a9e318862f154d13be08e908c88b7193c6fa4459866e13ba1e5c1dd12bd0cd619a845920710c762a883cb0639116622d84591b5d389e2e6943c9c4b18a4a1e4e238c6218bc5584be583e243ca386c7b32119124e3268651190d10ce34d93f8858f0bfc386918305fe1ad42d282c688032f942498a04824f1afc9fc88af104222c443b862917ca1004254934126c201040e18433024d387e1e086290e1e4fe41f4916f116128163648e1e89a728140ec4127824e134a70fc64b27e1385e2cd85cd0c8d35b690e81d8846b1b1c3764109821208d2476c51511d934f62a18d6c8f070c8c3c14cff8a824312526c65519fd28f632a8a4c8e8b1d1421240cb8986032a288c6bb0a2111462958450818f02640634a2b839e28aa03ac07b00e91b4e06a86d2896714647f4903b0d360f04352939f09f911e6259847893d318ac4f4499d80922672301c603272d238e51e816c9063073c12f44ed8eda13b231bc0631061180e3018636908f1b44423474b8762238a014c0290e95114631f845094570b845154ba181aa2e82689c9871a790a166908d1280eb01d414249f78c6227da008c1cb00211e460e587909c2314d47054d0181ca0ee40f149b393663404845851b135d383e29a845c9c17019c030845c94bb073c52e42cb85da0b2a6efcddf189938260958a4b295e109a6a2cd45288d381e488848685bf18d499142db85be0b6a39ac7351c412c565da8c23068a2c52701c1c70e0129265248b0a84b7195412d41cd83a607347414cdd8b7a528211ac4dd025d089611282350c4924fe015893f1fb5276e089816e8f87044c37287c2866315b471b41db83b616f419845c18b82276c66e4db58dca380a66ece45023e048c6da45e78bce3372701c11323c23f82269c3a509a534ae0f0863f1a5523b629e843111d937fe82d873a91bb150446e87369bf7402420f889d0bfa51726fcc10d01ed37de9d185aa949b0d14526944c9beb09d4122417988c214f40bc48658b9a21926f8c26f16f137b61cc90669bd7417c93988da88ab18d422a4ddf95722c8c62589f1178533e60d28cf89baf17c417483b50e15373e2f8837705d1336e022804b19b535b62308d6c9b8f416c5fc4dc18b36194c1a0439380520e4a6d9c13107d1365635f86c316f920b6371937b256a0e344164d838d7e4fe26c0d1db239a470c5564d738b960e3a6aec6bf1aaf2ea43618c969a9309bc0ec4d438c5a09d40f682188f5f166c3d74cff83e20d1490245038d3a140a3d8c661070e179c9b845e98daa17a43d84a33826237924cdc5e31335198e36386cf178909be371826e8b6f1b2405dc64b0b9a4d942db81a506f602ea137c66304dd140e35486a30d5628cc28140a59ef612140cd80a48de73f7c8e64647853a1bca052c6470149337e31f8cde901f1dd440744638b3a118c4494cf98cc24cd240dc34510351c2635a87088a0b28cc28248c98d86232266fc37926450b7e99882de863b09bc18e4b5b83163dea519c71528c928962ad872c93c70dc41b093bd06f6172c444472d8516030c9ec82871f3e1cb24e8c1a5273526c62e6895c861f0d149f4830e93471b0c4e8499b870e4dea4a7c6d524c523d60b3841502d516b61a285ad111d23c640e87c491df0de44a748e990b622cc3a648998a8a21367b88de48def1bdc37d83569037143c7b8830e8fdb13ac27489348f874cbc40d47b1836a4ad230dc6150c361a3a3a9c6b50e0d1d1663994468acf2d6c7e787b0841b261c4cd40cb8196159c10640c79a4a031c6be41db87624a9c0ed460d833e275226ac60d09a91cd64d88e0e8c1b23bc01144d591de39ca1f0c5ef0bda01f2164ce0f0ade388a159c6150c361a4a04bc1ff012d08361068ed484ff0aa493f423d8cb64b2a0c2c629231505f6072868b0c1905ee11e930a804739ec2b68e6c80270ac41598a310452008c00940019ec60002073c13f02b102d6488915f005500060ac813f02b2000424386bb059204f4512400182f606140988001136a02d46a4843912e60a740f7831110f222d40738f771905039e7bb9084816b00040bd89b501ce394402b87c3109a3bf405a817d01ce394477e827f0dce22646e38ef684ff1dc4782417d8cd6110c4788ef6816b00040bd89b5030a04c407380b51a9210e44b9829d03de0c4443c88b502fa4604843417d826200040bd818501ce02d44b994a302fa090451d417d82fa26e406193910516066613282cf06a105f66a489f10e8902d64da81311e02394402b87bf20fe34b4a5189b515ae344c0618d95019202d20bdc1991f0a061409880e7000213540bd8d4907c250840be8efb1c9e049402b87c3109a09fc67c86e7211e22647768ef513c61ac617a835084ff393c335829311e23bd4224844f04e505f6a518d130e6a1d120bdcf011dfa3944a518d2d0ea604940bd942111e905ee02b87c50fda081c33582931d7a03540bd817d04fe0724519874489ab1ac426a8d4908720c8c6ab44d599be39d479e812500ae1f0c42689a311d21b9c26a908f07520e6c7938f431e56176c7e749a380ae1f143f687c3109a0494103866b0526)) (q (ReplayFast.packedGroup 6 0x36f46cd414b809636740238d770b4a255c6d34119808e35dc08b804b1b3a01246c4806300ca00c40e081191b36052c6b889ad029e081c3d4871711c236820a5c0491b12011c0a58d76823301246c480471aee04640a5cd41042626b46b841199ae201246c480471aee012c6ce806300c2019403389ad040e005c1ea87e881eb012c6ce80491b12011c6bb806300c201940338d7101ea349406a8a3f0032052c6c289ad040e1c5c08c80168297012c6ce80471aee018c00d8065045228c438b811987aa1fa46cd40f58562011c6bb8d71079e1ea440e802f022e012c6ce80491b12380c6d3817f0562011c6bb8d71079e1ea43e6804925463622074cd7d01d2364c0248d89008e35dc1a48d990da60062074c0471aee03a407a91d51ae103d600e80650562052c6c281a301ea08c46cb82b51ae103d603282b1003a052c6c281a301d201240238d89038a35dc08c804b1b3a03d46a0802d1ae2222c15a87b51b2e089c00c80d10ec61c041cb8da70b4a366a074c0471aee012c6ce84971b4a12546d1848f00c603a42c28223295d03a60238d77009636740248d89038a03d46d083991ae235f40748a3f28d1088e0238d770096367424a8da305c21b6438384971b4a01842c2822319c605f433d92cc8447012c6ce80471aee12546d18063091e125c6d28585295e1b9c0248d8907aa088c6c98119038a0de46cd839706b60d94875881e8447123c24a8da30e0652ba063c3bb037e031c0e18d93003203940348d77092a0eec072806905a235da063c39b038a03d40638d7d023a00b43c2881920921ea4983817f9b0a16941ec8d9a829f0ae41e740838c36524200cce3d0032379c08b92c31b7500666dd80831b22059476c8e3d029e05fc00c8ed30ade015a00cce3d003204ac206417f829e419471e414f9c7a020c6c8815f19663852041c0831c2a053c6f381611db238f46dd835502a2053476b8d5b0ad612aa0a7ce3d01921a1a056c7b92589020e6dd8e3d00ef04740414073876233742de839280334f9475c8e3d00323b3406b81e702fe08f40ef8e81006201cc03d807712163a8402081bf044a41243e280ad029e328470a40ad8f2e3b5a00cceb903ce05fc1118ec3047a38f476d807300f601dc4858ea1003202b422e83d5051e3b141ad91250b690a3e75c81e702fe088c0ef807b00e6006471e80ad13323b5c11e8e81006201dc4858ea1008206fc20784111db236442b580c9044a4232056c1df03ce3b0c11e8e81006201cc03d807712163a840208edb037e006433590c70cb60a3c0568bfd243238546c891eb0f3e205441387890b6a175c08b81251d8a1b9c6f38a4b1da5088e00c8a650cb6088a11ecedb00320e9c1d18ecd1d8608f4532417f82fe3ae20d5c48302ad05fe71e8d5b03be3a04018807300f601dc4858ea102fe079c76d81bf1d8206ac6c883f1044a1a421f8c3a7073a0fc2348c0cf1d42010482541ab819e3a8403f80b30f3e1f540d543f18d223b3200cc019044a38f200cc7b71bce006470a8e3d0aca057c6c888f90f7e41fc9678d291ab5006671e87b71bce0fc4769812b0aca2b4441f8d911766006241fc0c9107d2b462978e3d1dae3b343cb87bf20fe035c2cb87b71bce47ac0b28d9087e336ec261852f0f6e379c2b28e3d0b2a0fc494e80eb15a12ff606780c91ab648646c842e38ba20b8c93347b79c7a15946dd8117297a485a04ec7b701391a462088ec48d0f36ec6919064881b035c0648ecd003236421f8c0d701923b3420a8d90844b04746dd422399f6038c1fa8bfd0d22088c206840b1db216941f78153029a3b5c1f8856b1c79088e67d80e307ea2ff46a381f504463a041128ebf26321a4410393cb0bde528475086871ff6011c6f389ad1b751a1e67d80e307ea2ff467d82231d02089475f8691040e36ec4d68de702521a1a5fec6350ea12fee3638f6697f315e47724bf78ae215bc770476183da09d43b04bf589b62c0a5d6cc7b098e148a5b2c4e709c62472538c323064a29c2586d1a3151919162978594885b41cc88c891c885310a4322832706462a5a214cbd315920c845c542158c62393498b8214884710b42148422954b0de429a912693631764858928f25cd26ae19c82e7050607cc32082e10472062c475482d99764754658463d8c9626c22c9d37b009620b2151c2a3251e07749cd40db81b60bbc5ff876705de1ccc5ff42ef81b6154406d82ef0ede14bca1242ef81b6154c60089ab17f618a40738bad05de2ff417a821711b213b418f821f16190bbe31e8bfb01b6154c0738bad05de300431489ab0b462c34992903502760c721e5c52f0b250bbe06d855318021934314842f05de2d9419185a31952395458642ef81b626ac19b82ef05da0d441e582ca81cf14bc073463da3462d9206dc0db080718f482740db97ee2ffc8d18b65203e2eb44678c0101b62fec31492ed0b4622a45868f591eea09bc5fa925917f1036e80f8bad119e30045ff91a316ca0c8c14e86c313561e645fe86c724022c3432e828b1b8e22ec3bf92431eee1c9c3138aa50a260ce41738403233a000417882f319ea036a6e3c9ab0e5a09bc29d8dc69cab172c2e6921d17f1394682d923c9c2f1b2470b457790b61e044248ca70afa15ec2bb90449c9f0a743618323239e4bb207dc6c306464bb414e80fa9c9b18c43924e4b8d9e) (q (ReplayFast.packedGroup 6 0x3340248eab008e37cc00b866b007600bc46f8115079e3c7c3d187a920fe20f4701904923d610f421d8f210386386c28d83d50c5e006478e8da90cfa141c22a832e83470bbc789804b1e120e64022809f019a012475580471be6005c335803b003a01949328dc5005e0454126843b1bda20e40e181c10f26006474392e1034608a46b0424d80963c240238df30732011404f80cd11be3c7c335824d0f3e20ec8f5843d1c36146c3af8f1d0a0e27f44ff894a849b011c3d38df2802f0bbc4c8804500962484a2381871266005c1ee856314dd005e022804b288e0f345068713030e24cc1df86db138e196c490853b013e018c0308049008e01940338df31e26347c7558f09019a094c1268399263a23ec00b86331ac2183c1ef885b09fa11841bf8dc487bb0d141f8899e872707b46e0432f940e26fc7f4905b0e821b1419742ef9242158c490855b05de248420683930a920f7425583f1134e1c7c3b8870f142a23348d189f512e2118436192ed053a4fcc21142ef881a0e4c38f85490ee224841ee84ab05de012c022806527a214d446683fd1a1602ac156814d14750bbe2ad82ee8b0b05049e842ef8a76193446691a30b0a22ec397873d13ae0bbc42f89d28b0b1c7c4d98ffd0efe4fe401a869f12a6250c87a894a8a930f741c9840d124214ec3ad876b14ce0fb402580450db6511c4df83cd140e3fa442f873d0caa10ac49644ab809601142918a1d0eb229642ad8d631402277c28b912b0d86468c4ad43dd872610341ee871f0dce233c3b843dd8726103449086db08561d6c022804702ce04fc1ee442b809201149e143dd8d7e1c7c29d8045008e059c0988141136610ac1ee89a717f62612215c6bf139e2fec4d743dd8e3e011c0228167028226cc09886bf0a7618bc87788a920520f740f88e290f06468c4b843dd9272409c48d4393881a248421588d507ba0fc41c943dd944e1b9c031806100920114032806714a21dc432f8747142e290425585cd1b3e3ac4788824f07b90e4e4cf875b0a7629bc1c987a1148224cc82d88bb100607c41a291a312d243cc09893d0898328544c28345123510ae46a842a892f0a7451e442b8856297c3ac84968957012c02284311856271a24bc40d14a229bc51388cd13da1cdc45d8ffd092e447c4e34497919a27b451390fb1eea2832215c40d124214ec02580450eca297c5138757183e29bc520905b11763ff446689ed0db6271c87d8a0d079a511a211c04b0092291c3309186881b15444904405867210121f8c13f27a10f763d08932874f0114023944e8727012c02483658cae1df21add0a10e510cd631f85a886631b1c936884e82ff2c0457e8aff02fe2bea16fcc25189e43ec63540cb81963b3c768856b1c6d0ae67e78422856b131c29e90fb0a2a215c814884510c21d3c8f8428f8ae20cc2118c3c32346053c118423d8c5602ea118d05f1a563dea0bcc51702f108965f58ba306422b7a05dc0bb10da221c0618225268207ac97d42278c7e4caa112c59b0c96173405d886b10da21ec44383bf1fa1088e13889d082ff14f4876417d879a05042ad88a4829f02ac29a943681eb04645d380f50a923db208cc1191eea2e2208cc17f203e2d7c08c83ed0a7e145c0a78b6f02fa2bd44f88345151a181c19c80ab10aa14d4a19417d829e2dbc80f8b5f02320fb428b853f22ea2a3419291db11523d6482d817c829f407c5af811907da14fc07a85490ebe12cc7f483450a46416c57a84c1173504660a78af501ea15244b09419066a2df42918543096604620a7d01f16be03d44f88655151a14c45b789dd047e2df207ac14f01ea2d045af414f9faa03d67ba8b8901ea2e9c111814f16de1454112422381ea2e9c11182258ece0fb2111cf751712053c5b783c101ea2e9c3aa87651752148c218864d1406084e29f8859117e239c27e414f81ea51f45d340f581ea0c94546814f1eea2e2428b851907da14c45b7414f829e05fe4678ba8829f03d41928a8d063e3dd45c4817f28422bd41a281f1029e14fc2a183ed16fa14c45b783c10c5e0a948a08b9a829f3dd45c4814f0e8604c442a417f8caa508457a414f9eea2e243a18fe916de052e0558f7881eb233c7ba8b8901ea0fb428b871f17521dc429f814b16de110c1e1814f15ea087c1a28a3d0bfa0ccc3568fc6829f0fb47ba8b89175214fc2a4828b17ce4e6c4e181a50b7a0dec2dd8b9a82973dd45c480f507da2ea40a583c10c5e0f245268b7d28822bd20a5c0f502620fb40a58523029e1d6c5d4414f9eea2e240a7853b0262145c42a8ad720b62bd40bec26f1735053e0988f751712258407a83ed0296148c3ad8ba90a7e2b5c3968af482973dd45c483ed0a2e1c7c335874d0ee222a48148ca725ae2df207ac75d0ede2ea429186290c9a087c57a80f502334cf45b740f59eea2e244ee941916f90306273848c81471b94a5b89a8811b023406040978146025a05ac535016903a6015837105bd031e1e08d3c813f027c0748d96813f35f418f804b1b3a01246c4801d00ca03d408c8d850346081c0a78d411a4a35c40ae814b1b360d6c0bf81c70386027c6d3801907aa0f746d080c702fa162c6d1417f809636746cd8397008e10ac6bb414b809236242d28da7038e052a0a7c0f502323614032801d034601246c482290032070c06a8d71008e35dc0258d9d0296) (ReplayFast.packedGroup 6 0x2c1c0de8b0b003f150433d8b090d9e241c482903b003e22ec57d877f23463d945748aff0a2e00d233dc769160d197e2a88b070cb31db42978f808c371da4584460fa27a2bfa26fc4df0795181e23085430f5d06c60cd8835222a06c47b445f5833600aa2b6c84d0b11018e0318e451c8615b472345eb8dca497a198c56517d231a429e8c4c834f1b341a2850f117e21dc43786290b461afc2e68a0526ca4d04198811b034e09e41cd84188bcf0c940f782148baf112c2a89477264a40d409d831c8b77150480491df20b516d63618d748b1f335471d80d11a9d163609583c48b1319549db4585864216b22c1cf4d26360e3417745638b06163c2c683ca803f150400f454fa53e2f84339401f8e6e22fc43b86cf0c9a146c21888dd24ba50fc2fa801e8a931b2c0bc451d8a2e1afc6fd417d83e21e0a00bc01702f910b600b842c8a23005c5b240a5802e029205ac017016903a600b80e88a13005c6bc4507802e344a18ec017063913b600b8df489cb005c4de44c1802e340225cc0171c0d12ae00b85e6893b005c49f4495802e1fb223cc0171449115600b88ee88a7005c39643e1802e0f82000c0170001114600b8452887b005c6d74273802e09ca21dc0170a210f4e00b83d28857005c23c406d802e01b2211c0171189107e00b8cb88827005c667440d802e28621fec017195d0fc600b8a5487d3005c27643dd802e257a183c017060d0f3e00b94b8878b005c45b406b802e01aa1d3c01713510e6600b845086ff005c4c4432f802e2602180c01727550bbe00b8978858f005c4b642b5802e1422147c01712c9078e00b81e284a7005c4954095802e0252126c0171ff5070600b89488347005c4a24187802e24d20b4c017124d046600b891c822b005c48b4105802e0f12076c017122100ae00b802a80fb005c03e40a3802e0c0204fc9551d8d019e4aa8eca80c72fdc5fc8ee280c3018478b85791e1d01862b787ca809738046ee85791bf9011e26386cb0aed01163168760807738ec1478e34803b193428e4017802e15449974017802e0bd44c3401b8a821ce439b8e50802f3dd400d804b002e2794363806113da1afc4eb8045008e274c29f85171ece04c40b3401780c2006c00b8a2707da3dd44fc8fe5003a26ca00bcf75002e018452f801b0d9e012c01d8a07006e1b0c024d1a30231005e7ba84c7003615043678017085e01242bd801f10c6181432a864d1ffa21cc48d842b1401012600b84031366110c263801b0096018c00b94af0e721dc4698804919fd012e02580470abe021a030c01700c2019c19e9057228a1172032c49d109d007e7cd873c8037005c00d801f0b124cba00fc09f002e0194221801e80cb012c0328045119e027c5338a2f002e011c70589cf19b60f3450a82b5010e27d204fc09f0035019600d8065013f1dac00b806100ce117400ec01d2346053c66f4065919e299c29d8a2f0036005c217804b008e007c3b28a6f0d7e1b6c4e790f10a3622cc3c0857b0986131c25c89f4803f233c00d801700c2019c6ec845c8037006c2a7801e8077281c23089e4803f006c2a8801b0a5e007c00b8045008e410c2ca89f509ca299c1d381690d7e2854098846107d211044e7401f8e6629ba00dc8cf145e3dd450a873314de145c01d8d35002e10bc00d801f00ca27d423580ed013e130c05140ed8096011c29d8086813f145c0258c93139e0de46514065802e3dd450a873314de00ec517851700963cb40238e051a6a10bc29e84951e8a324c4e78049882608c201dc06512e200ec3998a6f1eea285402486bf14ce429424182c6809314d44e7862f01de28bc28b8017085e43c4024809f1162291c2e585eb1066299c97e86c9237238ba032c01700c2019c707873314de1b0c7ba8a15145e019404fc017085e14d49de89cf06c628e487840659eea28543998a6f0092291c5178517002e006c00f85cb0d1617ac53386c90a6a03bc4e7862f083e38bc4fa84c319e2028a024c04b00920d9401dce11002f012c02292d5022a005c01d82ef0e66248429d8a51143a296402583f127a216144ca81311402145c42a905b0c0e48f41a28f4d125100ee1778045013e0124023803b030e04146f9824f1bc500ee01d82ef022a248429d8045013e005c030804b0092019449c83f125aa156c32780ed134e28bc50a801903e227a414c879d139e02ac6b0824f1aa5041600b80650076018417780450092061c076801905320ce41a9804b1ac64b541f8806300ce52cc1778045013e012c0248105049e0d147578eb3092a25f2082c2ef0096011472e8f091e3228fc082418780760bbc490804500c6012c03392d50ab6358c48f93d1123624540988d7b0a2635a4a598986822b158c490410184ea006201dc04b008a298200bc2ef002e00ec0e081a300960114a23862313b201140259447030e0f342608101134e242432a8d6313ba25f2080c0450096511c0c3865b0202248429d824d022a299c6b190ed13e909361a2829322d64f4448188d7026223220e0c03b0382012c02286db288e273c0c3890d068a0fc44bb41c185de068a01dc2ef0076068e36f86588077005c38782ef00960124022803b0db6511c4e783bf079a061c3178a151272045453386bf190a027c68f8eab187622c208ac65b08a900ee1778dc503460ac41778f1300963c241cc8045013e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c42b5856f1df23c0c77f83b90256290c23e84b1059a06bc76e41ad83a6071c0d68edc8253035c0948ef88387060472941af8dce04ac729806b17420062094c0d5019e032475f8d5f1b2e110409441ad859e3a9a03bc16502c238647298d9700ee370a0cac3af0e061bec16782cd06be4b8a0c9c12906a9060608e8dc28253486468c8221045e105a069c0d3241d03861dd844500f902ce31f83792516417c1e1853528f2101c82680e3077617dc03e84eb091902261f9852f245901a6666834d19d1017641792b680b7167c2ce8b48800732ac001923119690046297815c8007147c02d8d0d002233bc04481291a0601746828003037e071c0e18d1519e6093404a80dd01c234246698ca5193a15e412785de800732ac017805d1a0a0224094801119de010402d8d0d0a3e167c2ce859b035a1f643eb882b0302077c0018cf300d234241d28787018a27540594069876603940344003811206040ef859f0b36004467781ad0fa21efc655802f00ba3414020805b1a1a147c0018d09076601a466980e3257e32720c0c59f0b36004467781ad0fa61f2402e8d05011204a402d8d0d19da064c1038181074a0ea46848d15012a079c6798717041e32720c0c59f0b36004467781ad0fa61f24676819301121f6443a87d7195600bc02e8d050252010428f8787018a0f3c68a85d304f6157202eccab00b634341d08d03002233bc28f859f0b36017440f88130fae1eb40d7824f194a057c2934089802233bc02d8d0d0b3e166c67e81c5035a1f4c40c8181011234120c0ccfd002233bc0e2859f0b3606b43e987c919560654676805b1a1a1f6443a8181072d06562cf82b7032902262ce85e080230b3c67e82d505a6016c6868cab01121fdc43880111a0a060468a85a504c233b20c0c59b0dd2074c1d485d48023016c16782d305aa46a40448825195633f46868c990b3a166c1b183a106ce207c40987cf0f5a00446768c1321a21d2c059c3811a0d02266558cfd1a1a32642ce87a50f9220640088ced03021af407680890bc23412044ccab1a1a12049868cbf0112057202ec59d06cd016e6558c9919a6016c241847f059a343c67e80b304be0adc676805d0a6e0e5e2d28d1480bb1f4c3e887a50f7e4acc65f8161298a344202dcd0500b633f4682805d016632642cf859b091614cc095851f0b3a1f4c3e888190fea0f641cf836705d6341c68483a30dce12bc2c586771a2902ce64c81c50a510176669812b0a3e167423e8d0f00b633f405981bf00ba073c1b38cf310320f143e087971a1102ce252805b08fa1acc35d8cd3195600bc28f859d01660d9c40c88130f5a4acc9898cbf000e057c3c280c9194902ce1d183971a2a341c2b385bd05b1016e6698cab0b3e16742cd82cf1a0633bc2c181ad0fa61f543d288190f3e4acc9898367197e003402d815f016632922c1c1c30abb33cc1a78d168a6f32642cf859b08fe0b3467e81d30a6706b4294d21519dd149e9078cbe8a3f334c08e8caa89ff162440593dc87d30524446838e842f0bd41f48216886722c445f8433207501961a2827500c9045e8468125022e4112269c64b24cd12c625886d9295d102620481ff0b050cf63bc929485ff2e5c2188b7282ff216445f8ff709fd012629f8431003900de36186bf0091007e8d1801f15fe0bfc5ed8b0a803f0bfc585803715fa007c0528b0109e6527c584851d24ae05fa17fc01f15d21b0401b8afd014a2c0417f8aff221e2c2419e898d160a08448a28afa85ff147c58284d305fe0762269c51f160a14a458480a5160200dc57e8541003e416c45d877f09a5147e0528b01006e2bf400f873711761dfc6208b0909a745947b28afa85ff14a458480a5160200dc57e801f15d21b041e692d3028605142c985cb201222743bf82fe88e7145c39040a5a346007c57486c1006e2bf4239875d0ede1d9c5858b090a8e2bfc2a190e3014a2bea239c03715fa11cc2a38aff0a86233c58544738e6611cc58440a5960a18a400f86c1006e2bf43658fe527de193428988bd25d62084052832714e511ce2a38aff08e640cc57d4473806e2bf4876801e806f11cc5858037293e2c22239c037161211cc8c680370a6e2c22239c473006e190c5844473960a11cc58080371612007c26988bf0b02310457f44d3806e2c24235801f0b9a2c0443b925d15f614cc8a280df220d11ce2ac81d8806f147c5808037160a18a400f86bf08d611cc57f85170e4622c445788a910de20847ac8581161615742698a211045134e36e855d1442134a239c47327822bea239c51f1602007c01b8b050a3610c425484728a3f149c28f8afe8a4f159400f8037160a123c482903315f61464093c127228207621acc52f201500de01b8b010a9600dc580876f208500de01b93ff161500de00f86bf0d8e44f457f853f006e117c1ac88bd1fd22084a3d8afa86b34e7464842ff803e459457d8ae91eee149c539401f85fe2c1400f8afd21ba2c1a17fc01f15fa183c8d18ae905fe19ec58442ff8cbe2c0458381bd161614fc17f801f15fa1b0c4ac855f0d9a0e440ec42ff960e007c57e865f1602144c7c18aff0a2e186a00fcb07037a2c2c32f8b0105fe007c58242ff85fe1dac58342ff8cfa2c1432f8b01160e06f4585867b16120bfc57486c3221e3dd457f42ff85fe0cdc1ac8f550d6a10b233ec65f1602) (ReplayFast.packedGroup 6 0x2842fa442186fe1e645da437f86fe1ed45d784210f970fe406d47b582821152210c8cf1776140c8d18b530d860dfc88781fd17610fe62af83f886ff140c4678bbb176e1b1c35f8421175e0fac5d8864d0c5219aca0c80db2256150c9f5851324fa22fc45e91a3063e21dc4108b53064e2a4c1ce8641036203b42a894070b960dfc22682910ebb029ca2444218a062edc35f88cf177644f406d8401274a144c42044018a8e2ec21f5c53f0a2e25621bfc19f06fd049e819876d0ede1d745f8860917da1e8c5dd86290a8e1ed45ea88b1115214641e0883310de21dc814812721da01bc29d8401026207640b5816d07d64c9408680bf1546007c6b9859287d7158c3b6876f0672056c32081b107d5049e3ae86090a8e2f5428c89a10aca049c5e443eb8c82026405080a707d60e8c1b1928a82af14bc0ab41118aea0b5c04784208043009c010811104191f266088c070a2e14a23dccac5159e145c25247b78cba18d404845998ede16623dac60921e232145ef854717a91eb61de812d00f91ea60898e048807157c6ac41df8806077a110c403044101b6201806c8163100c05842df88060b7a112c40304491e9e2018bac8853100c21447a5880638e23d1c4031ab9124e20184928f43100c6ef479f8806355a3cdc40314751e5e20189b48f2b100c69647938806339223ac40308e91e362018d208f13100c4c9428588060a12117c403045d1e1e2018cac8f0b100c6624233880608ca3bec40310d11de620190908ee3100ca4347698806512a3b3c40328391d9620190d68ec7100c86f47618806258a3afc40312cd1d6e20187708eb3100c5364757880629a23aac40312611d3e20189c48e97100c599474788062d123a1c40315ed1cce2018b268e5b100c4f547218806279a38fc40315c51c5e2018c248e07100c627470188062fba37dc40318f51be62018c588deb100c51146f388062f1a36fc40316c11b762018c6a8db7100c5e946d3880630ca35ac40318c11ace2018ba28d57100c5ca4691880631d2343c403190519f62018bdc8cf7100c61e46798806322a33bc4031699197e2018c968c8f100c60a464388062cf2319c40316a1186e2018c448c1f100c629460988062fca2fec403191d17862018c4a8bbf100c5a545d5880630a22e9c403192916962018ae68b43100c47b458b88062faa2c1c40318dd15c62018c668ad7100c643456788062eaa2aec40316fd14de2018b8a8a67100c547452b88062e72294c4031841149e2018b188a43100c605451f88062dc2281c403177113fe2018c1a89f3100c4e044ef88062aba269c403150112f62018ac8896b100c55e44b188062b4a257c403154112962018ade8943159422e8456878b0a7438788bd1176224c3bf9460813f139c271816880cf16541e28596807700ec033856f013d122e4728bba88df172c2ed846f0ce10f6e90c83da891304ec6fc44818cc217a43d888c300f90e4e319839288ff010c01f84a088fb1c1c86180a288df192c63b41af8a4206ba22ac525112a0aac15483d287af07b43ef83d71a8510b62cd94548857050496942638e2a166c36687950f5e224c13143f9822624ea1fad23705d50fc62cd865106810f66a3b85be878f1c447ac91630f190ece36485cd09a502962e585cd0149025e09e80bd012d02966b680a4875307bc14e936b06210e9645f862d249108a611482ac874703b41bf41b183ea0aa40d843a1891203bc246439f853a1b04449439d827a4d1a1cbc64f24dd0e561de83bb07950e2609687030ced019e0338e3a8703164c0ec433f8d521aac301431da1f614f442942fda34603d217dc0bf0939068e30c9404821f043c33483f104d612bc25a81ff03450236334808c85b72e8477342cd82b604c427f42b78df21b6437a870a84f719e4341862484f30bf417d807c83cf079c2a091f28327064c81a42778abe0cfa131c80509f20c42130c8af117a44da048c1ff0122098c135425f85524eea127c36d0a56122a117d4a3212a50b46144221969e2cd458d8b2921da2d42107c4dd09b20462030c0611cae2b7472d41f9830e0d420f3cb350a7a2ca20f1c10d0055077e3b8800c808f22cc29e804683a71b3c230913311521ca42fc85fd2245071e0fc84b8838b44fc05941c384ee09e482441af878e11542759108835b010c0208eae832b1c542d04193a8ee0c72049c12b09610236049808c8303035400c41758c12140a012c2ab004a03cc16d41298e2a191a092c46f13c5035e38d842a819f13a4275807c81930bd43b586d9085902c65b88bb90b5a2c6203fc37707c24ef203bc46b09b20e2425e406da43a2b62019c6c7068a1bcc287400f877a078a006c00d1bde48c46e1400d801e370c729800d1dfe04940d780330f36365a019ce53035e370c00794c302be3862007c00d1ca6035c06780c91df2357c6cb819307ea0fe4246400d9ca6044c0078033148604a40d781c302ea370c3e087a50f7e41fc0d78e53253a4acc0068e190162057c6cb4033835e394c1ca83b5075e0ee41de8eef1de23be478380330086035c0d681812119003e27481af0226394c68c800f059e1c0c0518ea71e0e03140ca8041038e3bc46e1839d005e13ba007c6d90dce394c76e812317423afc0958e5300ee3c14035820100da3be46cb8d5f00fe003a0d7c1131ca601dc7828d190aca)) (q (ReplayFast.packedGroup 6 0x5b216cc6ab08722e445cb8b8309662da20edc28b06720cdc09e8151089a0d341a4810709ca0584a3a907882c3041c0af816103b652bc525842483b70b64246928f06d62cec072850b22a6076c2d5436b929a0dac0db88e2889b05840af89da86bb0b6452190b521520aa404a81e506ba153216cd22520620b62225cbd50a2e18221ebc3ed118e1b7428a8716879f12d454a832315090c8637984b5064215721dec6e30b850e8e8d1865f01ea0c8c14e87a3027e46141d18ae4827f197c3b785230c5204fc5f891a301ea4bb419188b1077a2d3c2ab81f10c9e2b9419c85310a8e000c613834118d90ef61de942115c90ef609f8bf10cbe468c07a8323053a00dc1d1d40f19cd0c6629780a701420e8a09fc76f0a4604fc19583190aae3e1c57243ab864a339a1d2c43d06ad0e8632683a50e6d0e163168d3e81471b5c5e0854b09ae11ac36b84b7070a137c22680a280cf14ec03342ed85da2f321a7c709077a1d4a18dca9f0faa03d213cc85d116a11ca127c2330a32146c5c142418f662f820aec64f07ad02a613c800f0ac60d3c1a689cb129a09040ae81590152502459d824f05ae0b640af87c7105e4b52127c6bb049e0bba13cc5511a5d020e39f8784801f0a541458279001e154428883ca801f003c1a488cf01920a5404185cb05160cdc0b18f750ec60d3418f8279063603241f6828b003e2a645e58bdf0cfa18c432a92eb0a761ffc089820f23c63f8218dc3ed0d82233c14e83a114f62cac3218b3f19ce3ddc09888a924ca41447ac8b3706362c7a1d0c29d07da1b0446793e10d0e2b547bb8ce7115e04c4932905118ee30fc32988d086e738240b3408385160a54007834d0cb609e431a868e801f0a541458297001e0d4c344808282c71aac5788b59172e27c45444083a8f24ef41bb807d0482120c9ab400f852a09e414b865b069e10f4041800f075e319481f81630e89020e03c88cf07420f3c1d583730e8a020c0b1c163270509e6225829708921fa494282790d191fa614c844900fa1a2c1a4810711ea04ec09e87db85ae164c0ea92e68d1b1e5c346800c8fb3011c8e641d38a86074a3ebc6d102f11f562aa88bb064647bc8368f728fa314fc2a086d28d4b1aa435290068f3f155c38f8b0d14fe1e7c4548fa5203e2a7c4db87cd919e2b923cfc71f0c52490c80f8a9e8e07158c3ad45578e06155c327862d203e468c07a873f0f3e05240c587d10e021f343618f7b06be0dfc6ba8a110fa70fb42a38bd08fa31c4432782750c5a087c1a2925b24063dec40383d70e2d1f3613a864f203e1c047bb88b111523d643f3873f0f3e350c38881ed0ab2044c37281d90b36416c1eb853b0f3a276ca05825905f606949a6479f8e7e1f6c3ef850311623ddc380473f864e0c843804703a346233c32f8557203e2fc4192864f04ea03d43cf8c9f0bce22c40c588770e060fb4a1f8f7b184d1c0e2ab88cf0cbe407c5f8832501ea327c458862d0fbe350c04c81ed0f0604c40ab45578aae1a1680f801e8aaf233c5a786770c9a0c940f7868511523d6445887df0c5a0a7c07a86c30f0604c438183ed1aea0d7c089855702d51c0e9a8835f27d6151c598429f85da0cdc7ab829e8d0b19dc7bb82fc8aaf233c5a7864d0cee407c00f83250abe156c2a8835f16620fb436788a686bf1c0c80f8bc5119e314439f89f1164a155c458826f06bd155e16385230d0a155c381435f8e7e407c5e288cf18a20b1c291864d1886166ca1383bf10de1b3438189f1164a1a14061828706be156c2a88c7f18610d7e624903517c651641af8db11f9e17dc53542c7858e1dbc1f687030e7e233c628901f178a27c459286852702310c32886cd114e11e461842c78e061cfc4678c51203e2f144f88b2503de18c4342800d0c6a0a2c19b903921564f2c07a8d95077617bc62187830ca21b34098927d0a760b1a39fcabb119e3144342901f178a1c0c8d180f50e7e148c31492ed043e1f3239fc70301ea365480f8bc5119e314438186850e7e036c317821f24861f3659288af0fe226aa39fc8cf18a2407c5e2873f068a45d4592473fa03e2f144678c510e060a7434290630d9a51ac6214685a03e2f14381867f86460bf22abc0372939140e0f883450caa1cfa23bcffd0efe11ca200cbcf053a2e1a037c3c10a3223a4037437f86fe2ed44678bbb0a061e645db86c70d7e11dc3e887cd080249f43188339152511de18f84008843094c15583d28803108420080db0aae11da200c7d1119e2eec281837f176a1e645db86c70f9a1cf445d877f117a208435f84210e36100426386ef05c20d4c0a083510d0a0a4c14b867f15261d4498291888803100421047cd8842233c5dd853b08ee036c2a0840088ef3d84210cbaf06fe2ed44678bbb0a0610845db86c70d7e11dc3e687d10e7a49f445d86311ffa1dfc549847328562ec23e8c8cf177619543e7c6511a92007a3e6c8cf1776150c29f87cf01b511de4678bbb0a062ebc2108bb70d7e0dfc5da847701b6443c5d891a30f9911de5d788cf17761f4423b853f0f9d1f465d785030a2e1f3ea0c8bb08f9b2d4c193876f217a2a4a23bc503119e2eec5d78421176e1b1c35f826110423d9c18f91a316a60c9c5498131119e2eec28186bf0d8e0dfc5da829306a20b8423b45f5814e262a23bc6ef09860a4c31d847721a20dc4284898b0472) (ReplayFast.packedGroup 6 0x166c2fe86e3136103762af860e808f1b944ba40318ab6024c064865f0d960cac30483370ace0a7436086870b061184a3781290baa172ca09402d8126022429d834d04e20374079812b005a1a1c32f832b066e18242b387150abe156c3078583098e08442308e170baa17f41e18661006233ac11840318656182419b8567098e08442ea863f0672169418f8031008e10bc1bc83fe808f495c33a40318d960a740f78887110a211440187dd208a0c444049326805b0ce406e80f302560224049831f0abe156c0168ad515ca2b2c55f86bf0a2e011ca4e402d8112156c2af809301e6037409580e50a760d341a48271063e00b41f6835f18da155c19583370a2e11dc13c83c901862fc43d180f510c61f8c0f785e7264e52340c780990f3a35343fc8d92805b02242ad855f01ba03cc09580930a7609c418f863d0d7e52744578845104200b40eb81db0d9600c40bc832b17a9076e1958bde83af0cac5e440318d4e1ab4263900909320cac2e5837b26f60762016c31f01260374079812b0d7e527445980890ab6157c072853b069a0d2413885e703160cdc018802d0d4e0a745c08b8d098e145c2bb4031987e316c8768f7b182d00b635f83ab0262157c2f381ef063e52742ad802d0d7e2e042a48b8c805b0c7c35f949d11621f7c99380990062062c4598781115e208443b863d0ab6157c29d818f005a27cc61a8517291a3dec06d831508621c1451a85cf141500b645788210d7e156c2af86cb098e40240bc86ef0b96173c6318a1305ca4dec7f1802d0cc210741b9412b8112024c18f852318fa174c35f833915c239342af855b189a31a428b804681e7022406e80f30abe148c044833902561afc2ad81d706562f645678c3918ae27c4a3f8b39035e30420ebc0890672024c291812b0ab61afc363853b063e0cac0eb91cd11523d6482d873d247a195413787a1221e2cba0ebc51b0a2e1ee43e48bcf13e22cbc0d7c26f016504ae19c80890a761784252832b066e162c359829d1a661b0423a855b04de15c4303856a81e7022406e831f06720cac19b812b0abe193429d81af0c524bac07941af8c9a14ec13881d70e7a22fc43b81af03b61c7c25785330b9a0cb403684d283b7193429d81d70e7a22fc43b8271035e076ca1f862d0ce610bc10087170aae030c685826f06e9080629d82710c9a075c39e88bf10ee06bc2e681db287e075c100905f0161080690e925709fd076e1f684b10d5619f42e685850d22487432141af835e09f431684b0825714ec138831f0b96157c09581af07da12c41c293ee835f06bc9f788bf117a21dc410827d0c5a12d469b8532835f1c7c1d0835e82571934314895d01e70fb407a85b506bd03761a6834921aa0d241a6808901ba03cc19c8337025614ec13881db0b9606bc0e2878683b70d341a490a683af1a9c36787650de628f43b841af8c9a09f44418f590e7a14e43b2412b863e04ac64f874d0ab60714127412b8c5214ec13888b1115221dc7ac827d2076172c362870681e70374044853b01e60d348d8858b063e0cdc359829d147a177c24a907881e70d3406e91b10126022429d8349063e0ce419b8d3902562e445ae8a8b13e22bcc14480f317321b3432888ad0f6a1e4a095d1b102562a747bb88a91eb2416c29c923c82571b0c095828901e648f4366865124fa3dec555412b8faa0d1459c8a7d1eee22a47ac85391bfd03ce36c921d1b56433425540dd81260d3418f80dd18fa0cdc5cb86870c5209c464f88b110ee11bc85440dd869a0d2429c80930112037439d8337174a0ce41958ae117da0a74079855b18d103ce2e986c30a2e46042af87d71899037604980dd01cb18a431683390b490376044855b06920d3486a833901e6024c18f80dd0c0a192c56d8c63188e145c8ed8fcd10e503761a680e501b903ce13880e5012617f4325943f01e503960498089069a0d244428ffd01ca04ac86a860f21f6156c2c1412b812603ce0e285d481cb1dfc04980890a760c7c23b8c9f0e9a146c19b8b8d035e2dca06ec2710ce2172c8544093869a459a016c3e5005a3922044c08902d605c4079834d0692024c1458151095a1a2c09d87da812b37cc9188dc48127024c044816b02de037419c80f3069a05442568ce303b6025414c81dd243d024e044816b01e60d34072408983ae03cc1a68089012603960a88d588127024c0a884ac812704ac07294af012a024c23e4089820e05b410780dd01e6075c1a6834901120aa4100804d23f60d3c2788d591c1e1352100c28300ea05a2044c10d041e04540b680dd01e6075c1a68349069e2cec10084f11ab213540448411017e107a1a7c36b02d900b6016943a841f03cc1a6811902c3196c2248c6509a903ce1ae820f03ae0584079810d069e0dae0618074869f265c66881dd017e164c05985ab0b5e184430a82b8840342d436c9079069e0802107c20f02560d740b7833903b50d76149832b001d083e1a4935683b7030c4e541d783ae0d246da41d783ae076c0b680dd0692136426e8b3b0581075e0eb81511f29075e1a68d5906920ce410784ad0532075c160429981ca0a642c6939083b7076c0a8820f22c1076e0b0815f01e505861a4816f0672013416b40f382da03cc1a6834906720cac19b8151027a11340ed800f129a272c0b086d920f21c1c035835d03ca01cc2a641db83b6))) (q (q (ReplayFast.packedGroup 6 0x407c05785d30eb611d404a40dd80c2407c05780310cce1d6c8b591850449018603080af05ea0102030c031037a174c80f806128ee11d2030c03109b600c4030834b0abe36d2030c031037a174c05786fb1eea15c4199885b01ba11ac07985350a5214040988155058a157c03040f3806202bc37d855f1ad503767ba80af0ed203ca057d419006101762a8816a806300c437d85e1119e174c367805d034a03f42ef80dd203e162c23a8545291222ec1388803015e04c45f282ed0d6502be2f080310df6233c2e986cf01ba03f42ef805d034a407c2c5889f015e3fc2018c5e1119e174c367805d034a03f42ef85650a8204a42b8901d0b16522413891a30d661614018879a8253159407e85df119e174c32a85e100ba069409484c30f4e1b6417a870b0b96249445f88bb10de3ff49fd90fb0ad644fc29441298bc2233c2e980fd0bbe195436791a30d6604a429185ff0d8222f445d88211ffa1bac87d85cb20be14a2094d1a30d66233c2e985e10a821b3c02e81a501fa177c17a901f0b161614a4484a504e2326a03dc6c108c21c4c36588910252210c2e5912f23e1017607985e100ba150406e86fa80bb468c02e85b30bc21b3c39c871101fa177c359901f0b1611d42a2829d0b5a22fc45e8899063e089443781310c8204ac03d83771b9e3da417485231912172c36088890b764d2424886fb0aa23c5a02ec5e10d9e1ce407e85df0ad61b8c9e786b3203e162c14e85ad11320c7c1128131025617742e3805d05d104ae08c82f305ea10f40b480a706aa1c0c0ad411985ae041c1fe40fda346233c2e980fd0db20bd4173825f04de124c2f087b519be07f42b885290df60f0428a912281fb178435988cf0ba61b3c80f85230d8203f406e858b0d660a742a3933d264a50842b885290262089423083c10a0903f635985230d82233c2e985e10df61d6c02082e111e6226c00dcf5904de006a079c8cf0ba503762a185470ae103269e781d50595030636d874b08520cb429b40ad8d8e1b3c163405385260a54029800f069a14442cc852f0d161a041478595066e0304243840b0b4e4b9a029c053015a0a5414b87ad0d120d4a056c05305260a5ca3c892f09064ef2029c05302320bcc9ab405380f20a5c03f404f80a6013a049c3bb09a9015633582ac80a71cfc07a404f8f0a03d2021c1dd045101061a9800f06ad00fe335875a801719ac3814009818601040058e310082002c02a8ea51d52010c75680931c2603248868009015a02e405f88cf020e044c19b8073009e00fc1a2805280e738fc1c683870a0e0aba02ac04100163aa40498e1306120372005c009018602e405f800b03aa041c08680e48017002c167800880a724642308912809f1d8c02080430eb2284c4b789f3134a24dc52286c3053a118432986d12571002e0048113017e02e406180090126002c027805100aa010c083810d01ca03cc20880731f9e014c1d78b3b01fa36dc6e5817311e20d9a07ec007009e01449648e3b1c8e43244184053800e013c02989bb1b5a455c706405380a6001c0278e471b7e018c94e405380a61e4474a8e891d3238b474785790dd2212a029c04f00a636dc6e88dd50dd21fe2079ce1d1dbe37343c88e8a81cb06d40dc859300fa04541dd899c81bb02b471840c986560322056c04f00a202b409b40c99f3a024e0af8008807f00fc02080430126248c4898651108d024e01f804100860d1432a81d9108e25ea044c535270500ce28f85370a2a1aaa018c339094900b619b86b2801f00cc007832b006200b414580c9011214ec18f80930cee0cdc24b80f481270a2c14980c90a76024c53f8337068a0c6a049c0c9051614ec1a689f1066e03d47bb88a91eb2416c0728b4280670cdc01886c701ba003c016828b0526022429d834d069209c418f803301e607bc07e87670abe0a2c29d809320b603943a3409385161ccc36088bd104240242e580e501261d1a07ec6c7065a162451e8345117a1ab414d8281108a3f840d2855d05ae131c9c540f38a6616b426940338d8e03cc07e832d043e00cc317851702232a0c7b28a8681fb1afc2af8a77221e156c53c40f38a7618c497586510abe27c435f855b01e6443c0728b2c81e7039459040dd86560374016400f865600c40168089069a0c7c19b855f0516007c32a853b0192198c39e88bd01e60a2c00f86550a760324331873d11761dfc149800f28f2525c1bf40f390420324380867d0dbe1bcc36090090b9603940ec80938c6a0a5414992e7277a4a3c4f0865b18e63f3c69d862480630cac19b8031005a0a2c14980c901260224138831f0f4603cc5f88aa303b6007c72681ed115e0854410818b0abe075c80485cb25cd03ce016829505160d24079939d008d03ce0448093005a0a4c06e80c9006218d414a8297051614ec1a683490ab6196ca3c822f044203cc07e816502224994347944700524b72088c449020e046207ec31f05260324a3c853b1c460a541a6834901fa10bc224835b0232130c09740fd8cb618d4932868f00524b74088842681e70c7ca3c855b045e360445987811c46196c31a853b0c3e102c20d8751149e13b4083935702ce130c09881510afa05f407e8dd281bb0a4c0074031805a032404980890cbe037401840e58bb2195c371822b24c9037634384c701b900c6049802d066e0a4c04480dd0062) (ReplayFast.packedGroup 6 0x2f942318cd689bf506406d85470a42150c80f837f0d9e13bc26f85270b0a092226fd41901b61b3c38882170e2e09bc20d85510cd213fc26ec787017512de0a885968493468c28f4105820a1ed4290410584923f1425b810501b512de7e282f50db211ac089926b058206942de84bb09fd04168d181050c8e1cdc45f887710de1b3c29f85cb05ea147c2ed85f126ae0ff427f84ef0f0e225c3c4827d034a02c4138939a8493191c8d1851f098613ac27484db01b615043678737117a22ec422880305ea1ed4290904501fe09241bf83fd09de1e248a58a6301610cf619c9430844f0e4406d4093844e18fc2d885a9067a024a256c73310361bca0dec053037906061aa80411cee0c7c1708181196e0af2171c6c105c512ae3579282869b1f7c6a1827502ba0f7c001834d19ed12961a58bf48943068439244998aba131c35544938a3e053c299429387760a4a140c1a10e4d08c6140823100f912460ef80528243068439140d38242034a238c47101ed122e230934b1a79121e467803e890704ec07b40d181a203546a8447d8d7e1b0436f447b85ce2baa23cc5570e3d11d62d282750c6511ce0298c9a84d30d8c134446f8dc6102a228c87708a111760c5831488a702841d344519bd60de411b444f93c24a3c20041db83b6110401f41618c5e5262095c66b0255006e0b0801a808719ac02140ad815a006a16cc66b05b1014e029801a889b1edc00d44498bea006a1b2c3650035110e335848a884f19ac250427b84f6006a0efc66b03bd1096a15801a883f1e6400d407f80fe006a079c66b01e5106e2eb801a844f19ac11342b98cd60ae2205c9b10035101e6a2801a81d303a400d4401a06e006a1f2d3bd00350f864cd801a87ab2f9c00d4125824a006a1e2c47900350ebe229801a87430f8400d417b82f6006a159c2b300350bde33582f6872f19ac6e44387a0aa006a1c2c98b00350dd6228801a86e719ac3cd436b8c26006a1b3ccf500350d76664801a869f18e400d433f8cd6338a18bc66b062d01d63358074867b19ac6444237846e006a198c66b13950cbe335894c86571f8400d431ba726006a026c66b00990c56973801a860f19ac3f942dda8f2006a165d42500350b1e197801a858b506c00d42afa792006a156d38100350a66985801a852f220400d4295a18e006a149c66b0bed0a3e2ec801a851717bc00d42898bda006a140c5e5003508c62f1801a84571dac00d42298d06006a112c65d0035088632d801a842b18ec00d420f8c6a006a101c66b08b90806227801a83bb112400d41db8886006a0ebc76f0035075634a801a837b1a4c00d41b18d2e006a0d0c6bf0d8603d20cec6c10d7e1d0a0c2c6070e6505d63218b2b163e43b4588415f8d860f12097c6a3067d04762ba8f5281fb159423d40f38c8206c2024c62b009100ce127803281bb18ac1cb409583421bd2010c6e5004101fe03c807e805f00bc19e40618a32387a02dc11d259100f601e805a805b18ac101401b8036039c04a401b812a5064016812f0a461afc079801b01ba2fb45e1947f00c10376016812f0a461afc07980dd189a1b2c0af83d501f9057e00d846101e6295c52980950a5e15940168c2302be2e946d9898e82bf146431784610e1e0a74191872b115e118c449859f19c205dc0ba40dd805a04bc29186bf012a006c06e815f01b614648d18b7b053a0c8c4698b23264a50840988ce71571057e079812f005a148c06e86bf0036150ca3f91a316da0a743ea8607162a09bc60c412f83fa0252079c55301290376819809581ba4b5c04a40dd825e03cc04a80dd030a057c5d24185805a02540798523025e037480f815f17da0c8c3ad800d053a1afc19c8ae1026e339a0afc01b005a148c35f85170d8e14fc7b381378262414206ed01f005a037463e8b9117b2168ca3b8b38825f025423582b101e61d6c2478113105a17aa094c55f0dca28da079c3f901290186030837e812b233c04a40e38a2e0c8c3ec409581e6006c2798331012a313407180fd80c2308a071c01b005a438c1e486c3174a4df41618de0812b03cc00d84f3066200b428b80e3225603f442f8fe90e7a416c32a8095247903f600d802d01e6145c071912b00c2036a071c0f3003613cc198802d0d8603f48d180e281fb1a6c00d802d0d863fa482d873d247a19548d1826f15e503ce00d802d187211840308c110a32233c63e8543228e1d24291885b1182277482d865518e24bdc59c40af86720d4a00dc01b227a006c07980af220a2f3a057d1a318d200b45c383232832315c07e88a90a0602ba079d2d700373dd48d1901f119e00b45c38bcf06461004617801b0a461b2c3618c69065a03cc59788a91eb250841378ac518ba339c82d8131264a2fa200dcb87185e00b40fe81bd18ae31a43678105179e0c8c19680fd165e006c454410586560c1a079c02d0e4a18bc07940fd805a525c079c061180d038e0308b6c81bb00b40308184819f04c422a40afa8ee2cba04ac26f1645022e09883aa80c301847bd905f03c20de431f83c30a6a02cc0a790ff080e44a433089e10d6e0b72030c5351ef6067482f81e106f218fc894848d0d6e11c4076810521fe101c071808b019e3edc6444031814e056a016c03125ae02540308523203e162c05780310ba6077c01693e128ee177a04ac0dd00624b5c018811300c2)) (q (ReplayFast.packedGroup 6 0x151c60680690146036c230809108b22dcc14e86c30eda1c3c97688af2692307436a85db233101a609280910aa6039c1bf80a125da22a47d288af053a0c8c61386bf0c52151c60689c9139a159438784610d96118c449860b0b3e4de40018783067204d40998ab10ef61dd440887c1068e015c13a80688143232c048d01f234602440fe809101ae0dfc05881a1020a05ec191829d147a2c5c2a386c7161e082c0eb82af283229d406d8e4d08c202820bdc10501ea0dfc06b8aeb0b1222f441080b113e22a0c19c86c703420244297839d028610940a2c0f30971050e19c84c3013e1bbc1708350820b02c40d080d701220dfc2a3810516ce03d45758941127a150c4f880db1506450421281a716d50416048854701ae0dfc0588323020a0ce400681d70c524bb410f88a9161e3d649f58125a832036a082c37f053a02442a380d7016204145878a750a860eac9b580da820b02c419189f127c22ab206bc091264a030c2a8813b02de064c08380c5850e0f72050c3c711510246048947706fe02840488113068a2c44062853b0a7e05ac0a08b0e818b02c41bf80a1068a468c57583230122031445d905b0ab22c4a062cb1108ee44f4587409181620414050837f234606841a280db0d9e031417081430a8202445758b17064623cc105889b1eb20492048c0db0286150436780b1020a1ce41bf91a30342024401f820b230a363a048c0b101b604141bf91a30342050c88780c505c2014c1128125117a22ec3f888210efe23cc07a8c0906460a7415d92430e36050429280d70316189c04892bd02ca0624238841282871b3c058810501420dfc8d181a1068a2da45888323053a050c1058053078a0ebca4a8c030c0e303a0a1c543278e300a062c73901420dfc08291a3068a02c4020803f00a6326c0628b6916222aa47bb88a91eb20ab4607905b0a760eba062c0a106fe1ce40828041007e014c64d80b1068a468c06280db0342443c09288bb0efe12847268aa7078a29d2092c0db0a8202c408280a106fe468c0d0910f068a416c0928f75161d049602983c509f23012085c2fb02dd04161bf80a1068a02c48d1810b020a1f2a085c2f50189041636791a30f6a02c408282330d86107c3268629041635d42a18c02820b02c40e98c030a5a107a062c37f064611ec6c740a1814204143e540a181620dfc09287d50286468c07a8b6b239622fc43b8145014218a471340a1a3460dfc08280db0dca02c409287d501ea472c45d877f02160c7c0a18b6b0ca227dc5418b69034222fc4378877117a20842358227028a0314174837102f60aac177850901420e120bdd1a301620dfc09287d502862dac32889f71506041406d86e501ea472c45d877f0216014c18f8b69034222fc4378877117a20842358227028a031417483770a1a18842248272821703d436380b103420a04831823305361f92062c4cd09861b1c49e89410dca02c42e586ed1c4a3d6c885828b0512042c03e80c508310516058837f024a1f548d180f516d2089c261810501b611ac0a18b6b0ca227dc54191cb11761dfc372842f0ae6360c140831f00a605142e581131eb5051623582e9028a05ec1b8861908a5089e08280db08d6468c058837f024a1f540a18b6b0ca227dc54180f5239623043c088bd10421b1c0d08b690dd6172c2e6923505d20dc4113842f028a186430e850d074e0a6c0509063063e0e12113c6e5016212fc2bd8b670a2610843f2414580a60a620a1c10501b6157c0828226824b041406d837f0a7604940a18391181d050e0588651201e27dc45d8aa90aaa0b0c5b441258a76041406d837f016214fc1c88125201e22ec2aa913d0fd62d9a092d13d18090416082853b0a8615048868c02820b468c09280b106fe1f5436787411176282408288c11506050c3508dcf028a093c5b3857709860bd49ab83fc828b0dfc38d83cd08aa27ec098856d15d5050e058837f0faa0494082910f0f6a2d9a092c0b106fe1f5436787411176282408288bd104222fc43791a3150603d40d09009221e172c5b383cd23ca050c0a2859316d61734092923504a504168d18b68816302c4a3b85011176200c80f837f0a4e0d148d1851f17ca04c482880b18a0222f441084f12346147c082841f0e2e1b0436382490c8e014c80f80db098e1bbc170826501620c7c1a84265820a107c38b86c72346147c36082490c8e131c28088bd10421bbc17086eb0b96014c80f837f053a487427f86070a42083c239831507aa4a3c132841522191406278810500a6407c1bf858920b6149c27f84f9a92a0eba278c24909e2191a082d01f06fe468c28f82490c8e1ce432681050e2e00fc36386c109f20c7c196852700820b842808d8b09e3150427880da8a03172c2e6921d09fd13e68d1851f0492041438b86c10d8e1ce401f864709de036c278903b117a20841a982e117ae4d842e5907109fd13c612486470a7e44f429044ef8d8e131c39b88bd10421bbc26fc2e106a5106e3b682f5015d092620d84df0491106e20d84ee89bf13c438b86c1203e0dfc14e84ef09be07cca0c80db0a8e148423085430d9e1c4432693ef078e1ebc45e888309fe0e7c2fd906a89e3085c277c5272832036c36785470a42150c80f837f0a8a22ec40188bd068a137c2b2874f09f21c4419c88d90e2e13b4161851e89db118414e86c1073e) (q (ReplayFast.packedGroup 6 0x4ae46791a3203e02c43cb81df057102c6467828306e602c203fc07f00f9005e8d18016820b0ce48b94017919e04ac355901f0cfa0a7434382c90c9a0b1417a86d925ee097c34886cd002e1cf445f88bb0fbe21bc43b880305ce12c43cb862d03de0c4409882230b9606ac082800f11fd06ae7e293230b56062c10d80990355088e46786870d9a19342dc82230ce1005e09588cf0a761b6417a825f0d0e5034a3b80170efa19ea162c8cf02560b243558687007e0fb4360804105c20bec5eb947705890bee2e585cd243a1a42095c643119e1a1c80f867d05f60fb409586cf0d9a19ec34885db20e104ae467901f0cfa0bec1f686d905ea1a1c1a286ab053a0b243268fe7065a22fc45d831f0f2e1f9c4018dd71bca04c41a88fc902550bee46781f10d0e0d14355829d05921934373884f279a00fc45f88bb0962347c401814f1bca004c098862b23ca0d0437c42c9919e1aac343841f203e0fb433e86c70592190c176879706590bb619c8345053a11cc05d80a70a1e22ec40194631bc90b2615c80b1816211ca15cc225041e014c0f9826b080202f405b81b703660c047b7802b01da041c24141f383fe07ec7b782b9005503de38d820f00a6113407b862303e607ec9698f6f04a503de112846d0a4a1c6c312826b08020f440db802b04a60ad40b280f6858b19ec29d910d0ef90b0e7e783fe857303b424442998c5e0a62157c51b06b50a6628d8e2e8517495c00940d38862034a144c74304ea14ca140c14f002509965df90ed179509261918b848467500400f422f83de07c4269422786420f3c193832516a902a62b2835306a216440544101803e040425742198e66031c3a54211818e004a0e9c6db10021bca0e6d13f0025070e596821f03b101be314933d0026146439488a907821c3c0bb932504de51dc0f5813125f201bc62341778aa205dc9924199885e110412285190025064e00f81ed153105ee1648e2082f304c48a54177a7223d7c09d81930366041c1ee41558c521cbc975835e825b0e4c00941258a6a004a06dc05301af11cc05d82010eb902ee03f843c81630bcc19c81f3058a112403f890a80e70b740094069919e01a405d80730c1e492c00984310aca18ac2c1822f016214f423084c9098a22e487d885910ee084432f88ed0eae1d647e28fbf0b961f143988705038617f4137863280e701a44678609227a0fe432f80130b060f0431585590bfa2194325859b0e2a2214441887b032a01ca05dc0bb09b601a42b288cf0176037c0ef80d723461de40968565007e037c26c816906a9035e0348565119e02ec06f803f06a502ee00980690862159446780bb007e0c5c13680d703be010401f865f07120d2419c8f3b0032173423a921d0bf9035e8d18779015e0e2421e83b505d102ee4678069002610c4261860f0f6a02c62b280130b0608bc18e407383de18cca1085a480d3233c034864f0c66192c13785fc80d3233c3439419119e1824034863303e2004c34385470b060f0438a862b0c1e11840398131027604f48d18567053a14bc0fe865f0d821b2c3c7859b0bfa02c42d287792296141440388050a7621dc4108413280e06e42e58e3e816307f429780f3082501ce467860f00d21824009863303e21a1c8d1856703fa0a7434385470b0611841e087150c56197c36086cb0f1e166c2fe86e30aa20174330816d017202fc086810701ca01cc2e440918b3e16749fe8cc680f7167c2ce8cc302ee3382034d1a3119e1a1c4678013042e197ca0785470b060f0430487150c5601a4a0c860f0d964a0c29d826f0cd202ec2fe406990ba21e4304856700d216943bc914a80d3215c410885910ee46149d78339083604fc2fe86c12035010e14e807a8027024400988cf0ba9004e46791a3203e0dfc03480b101222dcc19186c3053a4bb445887df0fce21dc009833915620eac098804301ae01a404880b1203e2dcc1bf8323182e4bb445887df0fce21dc00983391562010c14e86c3075604c49e28c0d02f21b441378c1c80870dfc0488339156207bc0078b1b0c9e09d40a4838f1a8600640c585cb0f3a00fc1a584a50b5616bc12c86110c2a069499b82d71aaa059415c401380d20244092901f06fe02445b980b10c52036c009817d0085004e098801302a9010ea108b1a80275084034901f06fe0c8c05881df0dce1b0c0488c17139a2c6c32782f506e6004c138804323fa09140e68435086e32f43fc8e4e81b7407c1bf809116e60c8c05892ed11621f7c14e86c30c522ac40f783ab0262036c0aa8099243208640b38271033104160ef8373092a3f1206dc09116364d646a140b18162407c1bf40b18122014c058829d05da2dca058c0910162232a06bd44101b502c604880d70456309c3618323056201a40588ab1067204144578281024b144ca17822e820b014c64d82f305c2085419c8091182e1fc441082bb11e6062c06d82972606029c21e83a106ce4d8c306926a81630c8c06b8091045607bc36183ab1c9a22bc41087f111621f7c0988631184e01a460b80b1181a3dfc06d90090b96117404ec2bf0436523c07580810139038e16b928f062902c60488c2700d2305c07180b081af1b0c0488069182e0abc0208ab11c460b840f7841f184e490c3c188af0262208447980b1a0a2036a034c069014314bc0eb82ca80d302442a980e706fe) (ReplayFast.packedGroup 6 0xbfa18bc8cf0f450c564678a488003233c0004311919e287a180c8cf087103be46780ee85f7233c3bc42d9919e284a164c8cf141d0b16467896e8573233c4b542ab919e23f2154c8cf15450a5e4678b4684f7233c49b426b919e2f22132c8cf188d098e4678b2884b3233c5c04253919e27ba11cc8cf169d08ce4678bf0845b233c6364225919e3232111c8cf15f108764678bd48417233c4d24207919e26820fac8cf1719071e4678b348383233c61a41b3919e318a0d3c8cf0cbd066e46786328327233c3074189919e18220bac8cf0bf9058e46785a482b3233c2c14141919e159a096c8cf173d04ae4678b628233233c54840d7919e2b2a067c8cf157d02de4678ada808f233c480403d863e1ac2012c8cf06e5005e7ba901f016e2f2c80f803d002e009420f8629008e1b0c15880cf0f2e1c944548f5927d62efc17a86e702263f8416086bb034a04ac0ec8837129d02de00b8025083e18a402386c3007a0ac480f80cf0f2e1c944548fa51eb2168c06b93eb023229ec05b8b1e8233009497b9477023104ae012803d0db21b9c41b84ba823300f400b8025083e18a402386c30562407c06787970e4a22a47ac93eb053a3e94458864d156a30dc0f7914b09f6098a06bc03d002e009420f8629008e168c36182b1203e033c3cb872511523e947ac8b2b15824bdc8a58c5502624e6482d40cf804a025604886410db20bd46eb85f306720d441fe82f9020e1ae415582a9065243e410e81c081230bd41734047a346011c01e80250db20bd480f8b59170605047bf8b770d9e02446eb8c9b02320ff41738271034a0be457894890a7610ea048c8cf008e2e0c0a0901f278a058a023c8cf004a107c36c82f5203e13cc8d1804702c6097c66f83f905b1011e46791a309e6009436c82f5083e375c0a783fd05b213849ab403f8abe0e44023403d919e02444678017004a407c5ef841f25da22c4158803f18b618a436c82f5007a2cfc97b825f05ce31dc66f8ad50b36192c6b78012807b00941fc88cf002e407c5ef8025083e18a401f8c5b02fa04d4099864f03e2090c97688b110ee1f9c457829d0d8628a417a870f187e11849a48c770bb644fc4a7801309d213ac06e834107fa00f46658cf904b100fe467803f0123468c5cb403f919e009420f8017203e2f7c01f8ad503de18a40678782807f009436c82f51bae0ff4640932080670ab40144025919e407c0128bdf002e468c5cb832300662b5419c849103be035a019c8cf203e00945ef91a3172e0a745148a2d002e0fb435f870f040e18c47bb83ab115e04c47ba8c5b20a230fc23091a718ee1b8c20586cb134600fc048402580664e94467901f002e0fb401286310d7e468c10387970e4a22a47d2809502c604ac096914b02620b748288158825b04ac04a8017004a18c41f686bf2346407c10387970e4a22c400f8bcb277e14ec2df839105ba04b40ec41598026005c0ac89f1137205d20acd01f002e16fc132412b919e407c012820707da468c04a8163002e18c435f87970e4a22a47d286c7007e077c105800f0a76006413a910d0d0a26e405bc137229502568d1901f004a081c3cb83ed0d8e005c35f809501ee08b41054095919e005c012863107da1afc8d1901f040e1e5c39288a91eb222bc41086c7012a056415681df001e102204ac26f119e468c00b8025203e081c3cb863107da1afc39288a91f4a22bc4108029007e1934020809505c204c49b0914b171d00a68d18053041e08940f9826b080202dc05e81b3036e0c04076802901d2041c177935c8067233c01291a3203e081c3cb8033032606240cb812b0922077c2274193919e00cc01291a3203e081c3cb812b0922077c107932903e609cc05b838682b3407c0ec83d920b504ae0a880330a4a144c00b802507da468c80f82070f2e02543268651055a31547f29477186d025600b863127324baa019c5252346407c01282070f2e005c31883ed0066180400192eb02a214ec0b581130b7e27c44dc4033919e407c012820707da468c0b185350026149400b86310d7e1e5c39288a91f4a22bc45886c70e1e00cc4f8914b073e2cac098846120a22c7a019c193003e2f2c32a8340804b0fb436380170d7e468c80f812b0572088c0a780130c5e00cc00f8655014e025428985250e462f2c4548fe51eb22efc39e86e50a76044c82885590e3a0092053c64101e6066c0fa80530471025680f812b0066007c32a83ed2346005c111814f00260ae436386bf012a2f2c3ca8fe5190a2efc45486e51eb21cf429d839d022641442ac8025804a127204ac8cf0d8e0ad46bf853b09861cf445e882102b2376c01f84de8067005c80f83ed234604ac111814f002618bc15c86c70d7e029c1918095046625449da88bd11762084401877f0242144c019871b08da05640d380f3171e1b8c7a986bd07a60a6c51941598e36014c0e380af02b248d4a2b81f504f505666bf84c30dd6172c1f2837104a605620e3c2e101761bbc22484c303ea071a053c8cf002e407c1f691a30256088c0a780130c5e0ae40ef8f5d043e22bc57887f108e60b8405d88eb014e062c14b4223919e058c54c879704450ae6467831f0672058c54c8223a7c229ea095c8cf07da1b1c00b86bf02560c7c19c800f044600fc6b3820b06ae22bc29d82e1104244349b0897320462b32111d1a30571))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc12083991a4e004a02fc6291ace360c02f91a305f5017e8d180390026146410e924303e900d640783468047008c4548f59013e4fac01b80350b9a172c45787f1000e039c35f805f0486487405291a328ee2de44d59325053a022c55b405fa34600dc01188a91eb2017c9f180310c52001c073864d004622c44548fa5006e3d6442793ef013e4fac02f93e314e215942979419062229dc4878913206607bc8a58013026213d403d834080bf008c4548f59013e4fac01b80350b9a17442e785cb27de14ec42788af104222c443b87df0c9a001c07385650d7e18a438781d9014a468c0538a9b04ea07b41508673085e0f2c2618ddb0a5e50642cb8227062225eca45834d05ca017a04fd1a3013e00dc01a85cd0ba2173c2e58023115e208445888770fbe1b1c326800701ce151c2b286bf0c521c3c29780d1038603544c1897f014a417c00980dd014e1c3454b82751a86057433983df19c103563148037006a173400380e7013e151c06881c30dc6172c01188a91eb24fbc29d8fa5043e2bbc0188e3f26f629e40da928f071a452c2d786370262275405c816c81a3027c01b80350b9a172c01188a91f4a22bc3f8800701ce151c121921d014a2e144d58ac3281e452a04fc035000e18a401188af104200dc35f88b110ee0c7c2a388a91eb2406c8d180e70852027c0ec85cb014f1c742c9813b021a017204fc32327c62e149d78aee80ef2ef41918b74806b00dc01188a91eb24fbc29d88af104222c443b86c70c9a001c35f86290a5e501a011c0371b06359c18f800701ce151c01180130a32468c2148551006a10bc1e5809f09c61d741394035806e359c00380e71b06008c00985190a8e468c214831f0a260e74363864d0d7e18a400885cb0cde221c41080a7061500460cf923506320042011c0371b06144c92a8007806e1afc00b8487000e0104170802306aa09c40688ddb006a130c03b40d18c9a18a4451889d113621dc3bf8f590ce6360c2b493ee80ef008c01b80070d8e193424380170d7e18a400085131b062564458853b10ee3f5c26a4023806e121c003804105c2193400b86bf0c520c7c0078d6725d60064457853b104208d46ed85cf0ba2130c267856f004635640a8815302f605ac0b680d11b7203ac1678411035a1e2a01ac48706a6077c00b8007006e1afc36383eb203e376c9b084c30fd6009417882f302264e9c214829100fa01dc12481d8800f121c80f8017006e1afc01a831f066e0ce40078d67003222bc3f8882106ae0b84479812d062a013c72788eb05a2072409f811301be377470080d500b613340038cbc827f033c13a8262825b00dc01a831f1ace22bc41086bf090e003c1ab82e126c2005c479947704de0992027c11904ea088a01ad01f2346121c1a982e103be005c01b82fb009e04ac01291850d0a193c0969165006a04de01c8012825b18a435f82710766076445888af10ee208433888f30b9641c4135404fa346121c1a982e103be005c01b86bf0646053c17f80130a3643bc09688af104223cc2ac8258806f0bf4027901f04660c8c01b813f050a00342ab83390f9900de027813706be3dd41168461006e407c119829d0e1e18a492188af2692089419181df06721f341378556826f51dc0278137203e08cc2ab87cd067219fc0ef4137809e04fc11f404f826e0dfc314804f234603d492188a91eb20a742d18037026e151c9f58b3128424c940458ac6826f005c09b80130a36121c0278629234600dc07a812110820a7419188af06be077c3f883390f3e010417082bd05a21ea40a89440826f121c00b804f0c9a18a48d180370a6a03d419181df1aea0d7c06f8402809f06642438017026e0554009901f153e19348d180370a6a3d9402780f517a252740ef853f114e145c457800f048e1a9c3f88180833304dc0aa8013203e2a7c99e855682ab407c09b864d23460684027949d11523d640cc8bd1221a44f429d81548333468c0d08137009e5274458883311522a7c3268a11096614fc1af853b002e0e441ac81d9085e08240cc4137a3460c847c381a1070a005c420835f06ee004c7b28bd10a7e04dc123437786420e1400b84870c5204844588877067219341bb943e870b3e1c2a38bd10a620e1400943219f0e00e4009851b0a321f4a15ad1a314e10a1619082328433468c29b412d81ea12a409640318672053ca108013014e0a142978547056a066c1c4809f09ae138c10c8273026200c21c4c33907410ad619c80a7050a151c2979421029e004c01b8389056a071c64288af10420e4c1d0c39d09710e4e26b82630d96050a1c4c23916620e1601b947f06ff50641af42b5806e0a140a780130c56407ca10801f0672029c15a837f15de51fca0c8aec86ff1b1c2978339248622bc410839d0617050c25c4285a03e508400f814f00260ce400b81df050a0c8c11180f50d8e0ad44508aee850b0ce40ef8017029e004c315901f2842007c0cd86770c9a0ad40ce82850e960f0429f8a1b042604bc1858340856b053c009862b0672029c3268525056a14ec2a393ef002e121c45f843110ee19cc1bbc27106a900e6055803886e714d425c406f919e01ba1a4c8cf09210c1e46783068653233c22141db919e076a0efc8cf03bd002e467800a827f233c09f4321919e0e8a18ec8cf0895079e46781e681fb233c07e42ff919e) (ReplayFast.packedGroup 6 0x16dc375846708d21ccc1cd84d1068a2f940d48851026a0052027c05f0d82173400882e100161b1c00c80e70a8e193438880030aa2013c36d829d11a222f49f1874b20660b9c33484dc809f00642a8805f0d8214bc2e6800b0d8e19349f58607117e22f414e88771042501c02790330f0d017e2e6800b2346004436380190a8e000c3af87610a6e150c9f584610aa222fc45e886f10ee211450285b72216414c1be8743254a0e3c06e8492808f506430d402f84de1ad2008c02f234600440188177003100c630b81f2805f5084008c00b0d8e00640738547000600bc02b804700621b6c8d18345018214dc19c86c10022046a02bd4190031011e017801901ce002c00186f323464f8c01c855d117a0c7c11386c1104208d4008c5cb002100c6017800b27d622f441080310672013c0f886c7003214bc298839d002600b434e8046809f0ce400586c70032039c8d1852f08fa0e74023c0f3061500c600593eb117a208445f8877005e0064073864d0006468c018847d095e376c3168275098619cc2178551079500c6001800b003215949f588bd1176200c018834508c21b1c2a1884508fe22fc43b87e70c9a1d8429982890c5a01941c791bf0b9e174406681171c8238cc72e4031868a11843638543108a11fc38885850b4213b2017c00b0d8e00642a3871100061d54342874b234650643a1819d0e660a742a193eb08c20f1c45e87ef1136122c231839f1bb604cc09a859f0062132c01784d30f4a0af201cc00b27c622ec40183450032000c447830f26d6157201bc07900e20cc41394035a78e51dc3694019890e407c00b800b0006006438080350a6a3d9436e853f006e06bc23c40378672461401c80ab059a19da01ac487203e000c00c8701002e002c3268013086200dc0579185006a19dc1388291068a50fc21e8f13110a3dd426083ad1ffa49ac16f4037802e004c315901f00060064380800b0c9a1c4438f81ef1eea1b741eb853f0782084c43e869d025d00d6243833906a90066243801906720d541388281090e00648c2800b0d8e407c00b864d000618ac2188049287e0074441853b1eb2443442786db00470d143a54019a03e468c00c8787002e004c21880230b96173401a803700161b1c32687110006011c90e806d03b207bc14e8f750d6a14fc28a83c10d4a180a023c04f090e407c00180470201013e243901f234600643c38017002610c401185cb0b9a00dc00586c704e2003c1a4804909de10a489e8226808f407c8d180190f0e005c00984310046172c2e68035006e002c3638003009e011c269404f802e004c218848700160d141968f13063e0e5c1aa4047802610c4005864d00ca3dd4009800b0c9a000c3c6874b0a7e16041e0812f284e22fa01ac00b0c9a000c01a86de806f002c32680030d8211f401ac5330a56487403287428047005c00c801300161b1c8d1848700064974443888310423d6402093ef0b020b8429d86ed221a1b0429b40199eca468c243901f002e002c001905f0b96008c45e882100320c7c21483530a7e0b845eb86f10d82130c55284988033008c45e8f7b2346337c0c1905f03c24a3c1bc8535090e002c00181df001e006401a828904de099c149933a806b208482f85cb0d824f9411a402386f23d9424380170016000c9f7853b0fa20e44049400b8006001e80f80692346417c0a78f7b0b96058c17d818b07d20a8c0cd4003a34600d4018864f001600d419c8037000e151c073802300be22a435f86290a5e506429880130a320f04001804703e2065403083091a35011e297812704d60d4c1aa900521da0bc40334003801a000c0ca8126801700dc003854701ce008c02f88b110ee1afc45788210c5200d419c901b043a468c0d981f5275e0c8c0e3800d02fa002c7cc4035806e008c0038547006a035c073821d00be22a47d291a305f607d41d481c10d9622bc35f870f053a118c458925b229607bc16482d90fe221dc3ef85650c5214bc02b804701d603c415e82bf1126072c172818b0c023dec009804f038e09d41c786730b9e153c1a68ce8809f1c3c003854701ce008c01a821d234607d414e803700be22bc35f80d711523e9417d83a903821b2c8a588b10fbe0b64164925b08c618a40f78057008e03c48d3804e80af035c04080851a864be40e3804f84de06ca023c1390f761ef43bb8811031a05241a34035a34600dc003854701ce008c02f88af0aca1afc314870f0a5e506401a82a90232011c15580cf053a1b2c23084631126182c2cf8783026204cc09a807b0ee614643df881700260da402b837919b100d6003941901ce008c8d182fb006e151c02f88a91f4a22c43ef803504d609648a58131009e027c131404f804601bc0034035800e039c01191a305f601bc01b86cb000e14bc073802323460bec2a3805f115e208445888770fbe159435f86290e1e022c01a8223058a0ae4027864f1a860e3c33980990ba2495c217824100260d34693403588c200dc36580070a8e039c011805f11523e9445787f10d7e18a4387829d03ee452c92d89a308c604c409981350b3e029413d8034814b00dc003854701ce008c02f88b10fbe027e6a1809902ad022e003852f01ce008c8d182fb006e151c02f88af104222c443b87df0aca1afc3148207024e082c09583150d0a00643278d43071e0cc433982e30132)) (q (ReplayFast.packedGroup 6 0x1b6c01a84bd0c5a07bc337801d0b9609c413a8351007a1d2c19b825f0a6e452c09888ff035500d604a80028043001432680030dae407c17a802102263f8416086db04fe0a6c0d280350e9600e429d810a807307c41a285890ada22fc09887e704ba059a01ac005091e00d201bc02f0862004c217911e805f002c00b402780060bd408984db05822c0c13f894f2941006610b8002801314d400040058c9a000c17a800b002e14fc00282e728ee09bc0048271115607ac00c80130f0e14541e084b307ce084c1f8861a8033000c17a86d904be22ac0ff802f004e002c01288ff01860a1c1379477003200dc01c840c8013000c17a86d9000a097c13780c328ee002c00b80090eca01240098097005e00dc01d8187004500ee00182f50db2097c04b802f05ce041c7de836e807311142078f9f00f900de21f83831a1500be0f1820c8047030c143826f28ee000c17a82e7001600949cd88ff066e4a3c00c8445087e03840f4401987860b0c6854009800a030c143800305ea1b6412f800b002e14fc32686290966145c2198247002621dc09880970ce65114217810d020e342c015838300fa061c9aa40058016000c17a8041000a1c7400487b107fa041c640811d0b261bf49ab400980060bd464d828d007e09c400580170a7e053c00984b30eca0122002c00b002e000c80f864d000a157c004802504e200640118877287e0042016c10d08e1008e29f84f30c9a22fc0e98517086500660058009004a09c4002855f002e14fc00186d905ea407c3268019068a07c42c4833313d222fc45d88490fce200c12d82570f3a06948fd93cf05ae0a6c07f8a3d0626089c09a86cf08c2126c26184c906861c640f280551a9500660058009004a09c4002855f002e14fc00c86290966145c21980130fbe21dc13e85cb004629dc15a852c804718a4001832503de0a7c69c921e803314fc3268003045e27a400840098006002c80f8017000a157c0048011838a004a004c337063e14fc326851509660f9c2ae86f3092e1cca002c00b002e14fc00182f5008200640b6816b017e043408380230022002400283bb07724dbc9238de9056d001600182f50016010400b80050b8a0bbc07784e9056d0026005800f02a6163c28980b9017e002400182f50082005c36c901f0dce01f40df85e91f46051c0158205022a00b401786fd0dc21fe4336402f80061b9c2e0803b00c62e843fd84351cd100b6208820307e60fdc1b086b7082d0046005800f066e05ac083810d02da02e405f800305ea010400b8011005a0eec1dc802e80230364008402f9f8a000a016c003002e1b6403e8fa3005a0dcc213402d8056000c0e2837100260cfc1ed4023803205ac083816d017e002c00186d905ea407c012832f009a265c66891fb1c7e3e8c35c82050112056c01683fb082d006600580170a7e000c17a864d02620064012803704e20cbc011851302fe468c43b8d39287e004c240802f243e0dbc0f287c325ba1532017c3f325fe0cd2011c00b0032009409e813b002e000c17a80410db2008c37e8593019234e4016921f047500b600182f50016005c29f8041004a008c37e86d9019234e401680030dce39d479a8ee7172610dc3fc402d8a2a236c009402380060bd417b8456803304f409d81310016005c29f800305ea010436c86e7066e003c0a8814d0b1e0044217801901964d5c0118515002602d4246844506863e8c126402385b639d200cc31f0a7e000c36c82f5203e130c26d86fd0ac2164c3b2903b095a22f406388450026411407f84228023000c37384570dfa1b843368a2b0ff1002e00186d9083623643b685512166191410b8075066238ac0b6806b096d000e001800b0032151c07380110e021b74011802f0e3e00e433b834503e21544298801307820a9433c914106be150c68e802c8073000c008802f28421c7a017c003002200642a386dd0016155ca3b9325267a0d7c09882108047006400180110c5618b400985310e3d0056137861a8023005401c8011004622fc00191a30a561b8c017804584de1d0a017c0030032039c36f81f100160d1401785430aa2198468e8045005a124a017c0190a8e000c10c40238072015c00c80e70a8e002c3268003109e4fac0e9802f0045004601c80570032039c2a3800b0c9a000c0238011117a213c9f5802303a5004602386c10072005400882e100161b1c00c80e70c9a000c4228821009e150c297805f00c2130c05486eb208a392c18f85cb01fe0dec02e937b02621d1c18781d880c3002c9f588bf10ee150c00c855100221b1c32685950796076c0098787018e501c09886e9233e23d202fc5510286326c9ab83cb088e05a2027c0190aa2208402386c10562005400882e100161b1c073854700061ad406080a70286326c1ca935702d100be01c80150032151c005800327d600ba023c01105c2006402393570aa2030c06283ca808f0044170801909ce138c27281870b0e16449ec4039802a015c00c8003008e000c8d1855d0d82006429780e70de6002c363826f0e664f8c01c88bd044e20840a1871d0289005602b801100161b1c00c80e70e22000c8d1804f0de615741728551002a4f8c8198733002619a411e40158032154436080030e5a1c8407386f30a8e1b4c2e6859b00161b1c2b28711117e22f445d886f10420e7c4019365140a) (ReplayFast.packedGroup 6 0x62c098822d07de4b4a017c00300a606dc0fd8400804f000c00b80050456407c8d18007015a0c0407e832d03cd0096001820f0b961ba46fb40238006014c29a837508090086001820105660caa00ec5371aca157200dc00303fe02f41c340199eca2b1a008c323064e08cc7c387cc800b000c00d805306ae00440018053003600640028017003a01c405c944906d6101c0a984a71ad1007600180530749006e001801900a60a540098221002e0d740ee801b036235a40ea83b7076205440a988290e6a296c0b2804b2522064200cc00300a60d52008c2010879003e90e86b4801b000c110400b800600348d1800b08de05d2005c0030016075c00b91a3028200140d386c11eea056480f8189053a001c0c9842d00e5003600180da8017000c005841f034d002e00191a302821b0400381931eea056480f8189053a002c0ba8009002610b400b852f0595002e001800b051e0c6a005c0030dc6468c005871d0815002e0dc80ed0912000c14785928013000c16e4007800e136437281130abe0cec0438171087a0e2c106400788d604a2002c41f0007000c00280068007407c8d1800b00120074002800305f600340fe8017004e071406783c90025003600182f52346007400282fb001618a400685b30bb6253ca5484c3002e145c04d835b08620732006c00d23460024002801104460a5c00788b125d9004613a864f2346007400282fb0016000c0fe80170a2e116c2518431051500368d1801d000a0bec005800900060aa4095801f03fa1b0c00b800d0a2e116c0598328801b07b4327800b0c52000c2ed913f002614640b088b1115220cc3ef834120520524354818b0e92003429d8659002d003e325859b001618a400181ef06820042006c00b243e16bc13480128017002c002800d234607d4361901f003a0bec06b8009038e09d4327821d0c52005c976802323fa179c22d85cb031610c490f8012801b1ed4001400980060034051800d0012003c061855f004205ba006c019234600740028017001a145c28d8013005e00947b280d6805f3d940fa4025800a18a400e82a72346005c006851b00260bec64f8f65004722bc3f888b10fbe1b0c28d80130a2e0c740f7829d0f062d6c04e400d802e0a9c00e800523460bec3148729115240a47d293c7004604c40068ca703ea08748a580d680474f1c00b82a7003a00148d182fb0c521ca4459878111523e9445887df0012003c1219399115607ac012948d0062008c028820b058a05cc92d87bf101a0d1a011c031054e007400291a305f618a400b872911621f7c45987810012003c45581eb278e4e64012948d01864cb4a2288a91f4a22bc3f888330046094c13582590382003414e86c3196e199415f802f0396048c0098035209648241ad402fa346007466f4023854e007400291a305f6005c004800f0186068c47f808d27360b4c9968003004607d41e4801306e603b429a86f71981008e004800f115607ac00b82a7003a00148d182fb0c521ca44548f592052000c017830700260be4011402f8c52005c39488b10fbe22cc3c0948d115e1fc40fb829d005e063c01a886706b500d63148435197a45b409186648063002400780c3034623fc046932d2732005c153801d000a468c17d86290e5222cc3c0857f0afa10c42618373002500be00b86290e5222a47d2914b11661e0445887df043603ec081857f01a615f2012c8af0e1e046415480cf01ae1b0c14e8461269209bc05b400d85f6033c135914b04b1002600c802f054e007400291a305f618a40018017001a00242e586ff0dfa0d4400082710a261ca445888770e0a0492004c2a7003a00148d182fb002e18a400480130a3610c439488b11066009413882450c0a0f8c1b182a30b5d0026012802f00121254001402f8006136c7e28031054e007400291a305f6003400186ff03f20ec413b401d800602448d180030836005c01b82f5203e007419c800506a209c4146803f04d600bc12c8323048a10c4140403180060c0c084402f8c9e0014a108262803b007401b8031002d0076a10802f0c5200c400b872311523d648148003067a0ce4002901f05ea053c0098431003a43ec18381c70646193c80c824480630ce446c8002803b005c19e90fb003900be00286c3234600bc19e81f4805f000c017841b002d00be8d186c3000a053c00986410d3e18a429e8c79086243ec44288b910b20264419810525fa088c1b1864f24e20ba200ec005234607d2002c64d000a00bc00e8f75006200dc01c80350d9e1cdc2a08841117e22f4460869f234621dc422878108fe053c4a380130862237492e943f0af6074443f403580723dd401a800523462dd201cc02f003a00c401b83391eea00d43148565000a1b0c420901f177a168c58e8283004900de28d813680633dd40028031006e407c54b4037805e00dc39b88bb0efe00147ba801d234600c47bb901f16ad00de0188f75006a001480f8bbc8063468c01a8f75000a0074314802f060a10a432680370d8635d455981ef043e2c7464f88a91eb222c44378711000600c497b8c2d25f2416c1df853b17c500de7ba8305000a10a401a801d0c5200bc2b2864d16ea1cdc29688bf0a2611441274035a8ee009a010d32d021d00767ba802f000a008436987371176200c45f88770fbe1b3c3e880370c9a000c80f82f50db2))) (q (q (ReplayFast.packedGroup 6 0xbc40118012801b000c8d180050456001c000855d034202b480f9421044e2a14318927d0ca237c2000c003000e001411580ad2346407c000800d0032003c39e88bb1006005400d9421288a12d411381788037000c00a8019000200440038005045602b48d1901f0e664f841768226802b000c7ba800d0032006c44d8015000e001411580ad001e1cf445d8ffd00221b040298031002d005600180110d82001c8d18053002e1b4c80488f30b960b8464d80e2801f000c00d889b00320034000829d1eea00443608007000a08ac0568711002e181430086490caa194400f94450262005480480250b96003a00ac0070029009623084aa8037000c00c8001053a3dd400886c1000e001411580ad1eb20f1c82d873d276a1aa400d864904de007a00cc0030002001c002822b015a006444e889b0efe3d6489a92428033000c002800100220c8c14e86c1000e08ac0568053002e006401b8c9b04c20b843f886ef004a08d200cc003000a0004008832327c23dd4360822b002e006401480330ca2416c97588bb0c6211dc53c4033800e005c590910f1659006600191a308dd0036001800100221b040038005045602b400b800d117a22ec410877f00320c8c0af9165239a117c009851309090066001800d117a208442280ff00023dd400886c1000e001411580ad2346407c0298017003200cc01a8c9b06a2030418f93e122d21cca01ac0030022001c00b82e1059e08d447985cb0636186a019c00300020a747ba80110d82001c002822b015a014c00b803327c2161418f835105c223cc17684b48067001c0c2874a8033000c08691a300a60062006c003021a00047ba8007000a08ac05691a300a6416c39e93b50c021924006801f003300bca108018803f004400380170e8e1d2c39986e3098e010a00dc6b508c2186a006c003021a03fc0008f7500a6003416a82cf1936006c0018005000e08ac056873d0bf2490c4578821108a19249da905b00221b0400b801f098e443c24f8b2d06f640242e583bc803f000c8d1800708162c8200dc00300a6326c8d1802f0033006c074400d800600040028007045602b439e85f9248622bc459878110420c8c32493b520b63dd4029800d2736000c00886c1000e005c00c85cb20120a3c59040198006004480f8007002e06f418d842f1642070c26384be801b000c10740018006083c0018f75000e00141158053000209b4006836704e6290c01940019eea006401980031eea00443608007000a08ac056901f00a60d4400082f320b61cf401a81d90caa0c6c00f93ad046100ce00886c1203e001400b831f06720d2c16b8035117600cc3bf84771eee2a5a01ac003000e001411580ad203e416c39e81d90caa06ec00f40338006004400b8007203e1bcc36d8053117a22ec4108ffd0063402487d802b8b960d3c009401980063dd400886c1000e001411580ad203e014c00b80ff0032006c00f86550e7a22f44228001063e0ce401986f322d21b6a000c003117a2084008901f000e014c00b835100020b8429a88f300261bcc7f48bbc8033000c08680ff1eea00443608007000a08ac056901f00a6005c015835100020b842898535002600648b28261115220847ac823520b6172c1c0402b8006043407f8f75000e001411580ad0022468c80f8017063e0ce401880130056007c32a873d117a211401980c122d21bca019c003000e001411580ad0caa1cf445d8011203e005c9df863108ee2a5a015c0030a6a00bc015836d046d00c6001831f1eea00443608007000a08ac056901f003218bc9df87cf24f90066008901f000e005c37991130db5004600191a3203e001c002822b002e03d41af8011015a150400c8701053a00c419c80b10cee15142b688bb02623ff40a5943105bd00c600180050456006480f8701000e0d7c00b80110a82468c07a829d010628f401986768033000c003800504560d7c00b80110a8202b48d180f5203e068488780190062062c01a80030062062c00c8011002e468c002822b0342001c1af910f0a8202b4029803a8063000c00c8011002e468c002822b0342001c1af910f0a8202b40298031007200ee10a8339006e508c1f7812111523d64215873d0caa2cc201cc003003200c400880172346001411581a1000e0d7c8878541015a03d480f8035810649f400180110ca219548d180050456083c2d5828f168603dc62f40198006004400b91a3000a08ac0d0800706be443c31786310026053c00c40318006468c002822b0342001c1af80170022150405680f5203e014c0188339006e02c413081210fe222a47ac83510e7a0b8432a88eb003d00c60018011002e468c002822b0342001c1af910f0a8202b407a901f01064a3c93e86550062007c07b8bd08063000c8d180050456128445787f1000e0d7c00b80110a820684056927d0c0203d4029829d134623ac15f8465023e03e43d587fd05d6016402d8a5c8023000c8d18005045603d480f800b062e08cc008829d00621f347bb83ab115e1fc401a818b05760afc2f3811f039e0fd490740358006001411591a301ea002c01887cd1eee22a4814800706be005c7bd801321f63dd411640318006001411591a301ea002c008901f04660c5c003835f00a6005c19c80372842326c393823905c20bcc17888af1152008c3f890291f4a004c47593b321f6) (ReplayFast.packedGroup 4 0x14c8b2862f053222bc0be85cb104204c401088f3005a05b40b582e1017e041c64d820f0b5603a40cb807e801b00040058011002e495c28e40018006468c80f8007002e000429d85410a7e44343698077075e009a000c0112346407c00380170002003400786df002a22f441080190e860d1400d90090b96417c0098f750039006e00191a3001e00040068011002e407c36f80190e8607c41a280151176200c45e8845098e001c002822b015a014c34f86a109360c342b680ff063e04c41a88167017202ea00cc003055a000ca108005045600a200ac003203e468c000800f0dbe001c002822b015a416c9da80450a55003e001800d0002468c002822b002e0684887800f002a00bc00c905b04de468c7ba8b848033468c008801711761dfc8b28cdf00250056001800f002e468c002822b0342003488780010022014c00a8351063e006445d877f1c9a45940884019800600040038005045602b48d1873d0caa3dd457740158006003c00b91a3000a08ac0d0800d221e00442638001000e02b480f82e106961bbca18889b15de2d5c2148502801f000c8d18005045606840088017001a131c00380ad00a600dc64d917704c100360018001000e001411580ad0022468c80f8053002e15745aa800d15da15144f888bb150a1dfc64d916505e6)) (q (ReplayFast.packedGroup 3 0x22c48d1805303e21a6400a865304a209541258265003a36346c3833906964a3c6aa401d80060f8480f8053000a02fc05c841d02ca164c139843d06ca475c2ba82290672023c163401b800600b4000800b203e001c135832322f222c40078053075e05b40b58263017e02e408381f10d3200543298251049609940728e9c802b000c000800b0e1e21f43178072801f000c000800b0e1e00448d1901f000e005c29d910d075e0c0407e81e7053a0c8c00781c10a2e026c8bc859b0d9222bc454839f1f4a13dc9d8400f800601cc00180010a76443400b80110d96131c00391a30602002c80f80fd075e079c002822b062e) (q (ReplayFast.packedGroup 2 0x1b2c006821d06460024009862f05320abc2e5842f041e06f2006c00f0002002c00890ed001a004a002c00f0002002c80f8007002e09ac0e0829d0646145c13c917910f222a4814917d0262005427e86a90002001c00c8263005a001400d401580060f04039400580060004005901f000e09ac191800522f2) (ReplayFast.packedGroup 1 0x8003014100067ba8003001e000400580112346001c0298017000a09640fa90ed00561472002c003001e0884000800b0022407c00b8005098e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31418 : (runProg 6 (evenMask 217) (s31418,get4 s31418 0) p31418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h74 h78 h79 h91 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31418 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1067 117),Z4636,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z5679,Z1972,Z1972⟩,⟨(R u53 Z2726 53),(R Z7286 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),Z5071,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2167 106),Z5851,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2895,(R Z7511 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4187,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 Z1438 96),Z5228,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2319,Z6524,Z2319,Z2319⟩,⟨Z3097,Z7763,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z840 65),Z4390,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u39 39),Z5389,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2481,Z6952,Z2481,Z2481⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z4664,Z1105,Z1105⟩,⟨(R u103 Z2023 103),Z5703,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2750 117),(R Z7391 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3861,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1268 121),Z5113,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6020,Z2215,Z2215⟩,⟨(R u57 Z2918 57),(R Z7577 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4233,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z5280,Z1505,Z1505⟩,⟨(R u106 Z2379 106),Z6620,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3175,(R (R Z7796 u64 64) u95 95),Z3175,Z3175⟩⟩,⟨⟨(R u114 Z908 114),Z4417,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1833 4),Z5412,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2598 114),(R Z7026 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,Z4704,Z1128,Z1128⟩,⟨(R u103 Z2058 103),Z5807,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7435 u80 80) u95 95),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3885,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1325,Z5165,Z1325,Z1325⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R u57 Z2950 57),(R (R Z7659 u64 64) u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4267,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u78 Z1545 78),Z5303,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2407,(R Z6730 u64 64),Z2407,Z2407⟩,⟨(R Z3234 u64 64),(R Z7847 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4505,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5554,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2659,(R Z7133 u74 74),Z2659,Z2659⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,Z4725,Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7466 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4143,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨Z2278,(R Z6333 u80 80),Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z7718,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4304,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1706 u113 113),Z5338,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u79 Z2446 79),(R (R Z6855 u64 64) u95 95),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3302⟩,⟨⟨(R u68 Z1012 68),Z4609,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,Z5577,Z1942,Z1942⟩,⟨Z2697,Z7224,Z2697,Z2697⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,Z4641,Z1079,Z1079⟩,⟨Z1976,Z5684,Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R Z7291 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3829,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),Z5081,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z5865,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z2903,Z7543,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z526 79),Z4200,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1450,Z5233,Z1450,Z1450⟩,⟨Z2342,Z6545,Z2342,Z2342⟩,⟨(R Z3101 u122 122),(R (R Z7781 u64 64) u95 95),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z859 u113 113),Z4394,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1799,Z5394,Z1799,Z1799⟩,⟨Z2488,(R Z6970 u64 64),Z2488,Z2488⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z4669,Z1114,Z1114⟩,⟨(R u103 Z2027 103),Z5707,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2755 53),(R Z7401 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5131,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,(R (R Z6112 u74 74) u80 80),Z2221,Z2221⟩,⟨(R u57 Z2926 57),(R Z7602 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4240,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1528 96),Z5284,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u78 Z2384 78),Z6664,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3182 u64 64),(R Z7814 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z930,Z4478,Z930,Z930⟩,⟨(R u4 Z1838 4),Z5416,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7050 u74 74),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z4710,Z1137,Z1137⟩,⟨(R u103 Z2062 103),Z5811,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2806,(R (R Z7443 u64 64) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z3919,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5170,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2249,(R Z6292 u64 64),Z2249,Z2249⟩,⟨(R u57 Z3001 57),Z7674,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4282,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1643 96),Z5307,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2431 79),(R Z6781 u80 80),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3258,(R Z7852 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z982 4),Z4509,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5558,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2665 u113 113),(R Z7148 u74 74),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,Z4729,Z1178,Z1178⟩,⟨(R u57 Z2102 57),Z5834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7476 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4169,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u27 27),Z5194,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2282 106),(R (R Z6345 u64 64) u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3072,Z7728,Z3072,Z3072⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4308,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R Z1737 u42 42) u50 50),Z5356,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2456,(R Z6877 u64 64),Z2456,Z2456⟩,Z3307⟩,⟨⟨Z1018,Z4614,Z1018,Z1018⟩,⟨Z1948,Z5581,Z1948,Z1948⟩,⟨Z2701,Z7245,Z2701,Z2701⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,Z4646,Z1090,Z1090⟩,⟨(R u103 Z2010 103),Z5689,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2737 117),Z7317,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),Z5087,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2191,Z5869,Z2191,Z2191⟩,⟨Z2907,(R Z7556 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z535 91),Z4218,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1472,Z5251,Z1472,Z1472⟩,⟨Z2347,Z6557,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7785 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,Z4404,Z885,Z885⟩,⟨(R u103 Z1808 103),Z5399,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2497,(R Z6981 u64 64),Z2497,Z2497⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3674,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1119,Z4693,Z1119,Z1119⟩,⟨Z2044,Z5793,Z2044,Z2044⟩,⟨(R u53 Z2762 53),(R Z7420 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3877,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨Z2225,(R (R Z6168 u64 64) u74 74),Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z7621,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z599,Z4247,Z599,Z599⟩,⟨(R u78 Z1534 78),Z5289,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2389 78),(R Z6688 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3206 u122 122),Z7834,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u91 Z945 91),Z4486,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),Z5525,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z7071 u74 74) u80 80),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1147,Z4716,Z1147,Z1147⟩,⟨Z2067,Z5815,Z2067,Z2067⟩,⟨(R u53 Z2817 53),(R Z7450 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3971,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1377 91),Z5175,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2264 u42 42),(R Z6308 u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),Z7679,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4287,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5312,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z6792 u64 64) u80 80),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3291⟩,⟨⟨(R u4 Z989 4),Z4590,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z5563,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,(R Z7164 u74 74),Z2684,Z2684⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3794,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z5057,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5843,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2881 u64 64),(R Z7480 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4174,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5201,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2293,(R Z6448 u64 64),Z2293,Z2293⟩,⟨(R Z3077 u64 64),(R Z7753 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4312,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5361,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2463,(R (R Z6900 u64 64) u74 74),Z2463,Z2463⟩,Z3311⟩,⟨⟨(R u53 Z1038 53),Z4618,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,Z5585,Z1959,Z1959⟩,⟨(R u114 Z2706 114),(R Z7262 u95 95),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z4658,Z1100,Z1100⟩,⟨(R u103 Z2016 103),Z5698,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2743 117),(R Z7361 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z228,Z3854,Z228,Z228⟩,⟨Z1231,Z5108,Z1231,Z1231⟩,⟨Z2210,Z5914,Z2210,Z2210⟩,⟨Z2911,Z7564,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z554 4),Z4223,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u95 95),Z5256,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2356,(R Z6568 u64 64),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7790 u64 64) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z895,Z4411,Z895,Z895⟩,⟨(R u4 Z1825 4),Z5408,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2506 u80 80),(R (R Z7008 u64 64) u95 95),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,Z4697,Z1124,Z1124⟩,⟨(R Z2052 u39 39),Z5798,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2782 117),(R Z7430 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3881,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1305,Z5161,Z1305,Z1305⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R u121 Z2941 121),(R Z7642 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4252,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5294,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u78 Z2394 78),(R Z6708 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,(R Z7841 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z958 91),Z4499,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z5530,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,(R (R (R Z7081 u64 64) u74 74) u80 80),Z2635,Z2635⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1152,Z4720,Z1152,Z1152⟩,⟨Z2073,Z5821,Z2073,Z2073⟩,⟨(R u117 Z2834 117),(R (R Z7457 u80 80) u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4133,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5185,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 Z2270 106),(R Z6317 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7686 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u80 80),Z4298,(R (R u78 (R Z701 u74 74) 78) u80 80),(R (R u78 (R Z701 u74 74) 78) u80 80)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5333,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u103 Z2441 103),Z6826,(R u103 Z2441 103),(R u103 Z2441 103)⟩,(R u96 Z3297 96)⟩,⟨⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨(R u114 Z2693 114),(R Z7187 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1192,Z5065,Z1192,Z1192⟩,⟨(R u121 Z2126 121),Z5847,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2890,(R Z7486 u80 80),Z2890,Z2890⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4182,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1430 91),Z5207,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2310,(R Z6489 u64 64),Z2310,Z2310⟩,⟨Z3085,(R Z7758 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4386,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5385,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2472,(R Z6934 u80 80),Z2472,Z2472⟩,Z3323⟩,⟨⟨(R u117 Z1059 117),Z4624,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z5675,Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z7275,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1069 117),Z4637,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z5680,Z1973,Z1973⟩,⟨(R u53 Z2727 53),Z7287,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3826,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1210 96),Z5076,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2173 106),Z5852,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2896,Z7512,Z2896,Z2896⟩⟩,⟨⟨(R Z515 u15 15),Z4192,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1439 96),Z5230,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2320,(R Z6533 u95 95),Z2320,Z2320⟩,⟨Z3098,(R Z7765 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),Z4391,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1792 103),Z5390,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2483,Z6954,Z2483,Z2483⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z4665,Z1108,Z1108⟩,⟨(R u103 Z2024 103),Z5704,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2751 117),(R Z7396 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3862,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1270 121),Z5114,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z6028 u64 64),Z2216,Z2216⟩,⟨(R u57 Z2920 57),Z7586,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4235,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z5281,Z1507,Z1507⟩,⟨(R u106 Z2380 106),(R Z6652 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3179 u64 64),Z7805,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z911,Z4418,Z911,Z911⟩,⟨(R u4 Z1834 4),Z5413,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2599 114),(R Z7030 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,Z4705,Z1129,Z1129⟩,⟨(R u103 Z2059 103),Z5808,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2787 117),(R Z7438 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3886,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R Z1336 u122 122),Z5167,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2242,Z6277,Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R Z7666 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4268,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1546 78),Z5304,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2413,(R (R Z6747 u64 64) u74 74),Z2413,Z2413⟩,⟨(R Z3235 u64 64),Z7849,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4506,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5555,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2660 u113 113),(R (R Z7136 u64 64) u74 74),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1174,Z4726,Z1174,Z1174⟩,⟨(R u57 Z2097 57),Z5831,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2845 117),(R (R Z7467 u64 64) u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4154,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1409,Z5190,Z1409,Z1409⟩,⟨(R u106 Z2279 106),(R Z6336 u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7720,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4305,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6860,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u68 Z1013 68),Z4610,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z5578,Z1945,Z1945⟩,⟨Z2698,(R Z7226 u64 64),Z2698,Z2698⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1082,Z4643,Z1082,Z1082⟩,⟨(R u103 Z2005 103),Z5685,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2732 53),(R Z7292 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3830,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),Z5084,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z5866,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z2904,Z7549,Z2904,Z2904⟩⟩,⟨⟨(R u91 Z529 91),Z4206,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1455,Z5234,Z1455,Z1455⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨(R Z3102 u122 122),(R Z7782 u95 95),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z864,Z4401,Z864,Z864⟩,⟨(R u103 Z1802 103),Z5395,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2491,Z6971,Z2491,Z2491⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z4670,Z1115,Z1115⟩,⟨(R u103 Z2028 103),Z5789,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2756 53),(R Z7407 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3874,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5134,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,(R Z6129 u74 74),Z2222,Z2222⟩,⟨(R u57 Z2927 57),(R (R Z7604 u64 64) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4243,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5285,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u106 Z2385 106),(R Z6669 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3183,Z7827,Z3183,Z3183⟩⟩,⟨⟨(R Z938 u27 27),Z4480,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z5417,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R Z7052 u64 64) u74 74),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3726,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1138,Z4712,Z1138,Z1138⟩,⟨(R u103 Z2064 103),Z5812,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2807 53),(R Z7447 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3954,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5171,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2252,(R Z6300 u80 80),Z2252,Z2252⟩,⟨(R u57 Z3002 57),Z7675,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4284,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1645 96),Z5308,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u103 Z2432 103),(R (R Z6784 u80 80) u95 95),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3259 u95 95)⟩,⟨⟨(R u4 Z984 4),Z4510,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5559,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2666,(R Z7149 u74 74),Z2666,Z2666⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1179 u95 95),Z4730,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5835,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2859,(R Z7477 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5196,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z6348 u64 64) u80 80),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3073 u64 64),Z7730,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4309,(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u106 Z1740 106),Z5358,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2458,Z6878,Z2458,Z2458⟩,(R u96 Z3308 96)⟩,⟨⟨Z1023,Z4615,Z1023,Z1023⟩,⟨Z1949,Z5582,Z1949,Z1949⟩,⟨(R u114 Z2703 114),Z7253,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1093,Z4647,Z1093,Z1093⟩,⟨(R u103 Z2011 103),Z5690,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2739 117),Z7329,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1223 96),Z5103,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,Z5870,Z2194,Z2194⟩,⟨Z2908,Z7557,Z2908,Z2908⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4219,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1473,Z5253,Z1473,Z1473⟩,⟨Z2348,Z6560,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7786 u64 64) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z887 u50 50),Z4407,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1815,Z5400,Z1815,Z1815⟩,⟨(R Z2502 u80 80),(R Z6991 u64 64),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,Z4694,Z1121,Z1121⟩,⟨Z2046,Z5794,Z2046,Z2046⟩,⟨(R u53 Z2763 53),(R (R Z7425 u80 80) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3878,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1299,Z5157,Z1299,Z1299⟩,⟨Z2230,(R Z6176 u80 80),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R Z7626 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R u78 Z1536 78),Z5290,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2391 106),Z6692,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3207 u122 122),(R Z7836 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u91 Z948 91),Z4488,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),Z5527,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,(R (R Z7072 u74 74) u80 80),Z2613,Z2613⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3733,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1148,Z4717,Z1148,Z1148⟩,⟨Z2068,Z5816,Z2068,Z2068⟩,⟨(R u53 Z2819 53),(R (R Z7452 u64 64) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4125,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1381 91),Z5176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),(R Z6309 u80 80),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),(R Z7681 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4288,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5328,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u79 Z2437 79),(R Z6817 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3292⟩,⟨⟨(R u4 Z990 4),Z4592,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z5564,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2689 u50 50),(R (R Z7169 u64 64) u74 74),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3795,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1183,Z5059,Z1183,Z1183⟩,⟨(R u121 Z2121 121),Z5844,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),(R (R Z7482 u64 64) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4175,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5204,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2295,Z6453,Z2295,Z2295⟩,⟨(R Z3078 u64 64),Z7754,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4373,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1749 106),Z5362,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2465,Z6903,Z2465,Z2465⟩,Z3317⟩,⟨⟨(R u117 Z1053 117),Z4619,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z5586,Z1961,Z1961⟩,⟨(R u114 Z2707 114),(R (R Z7264 u64 64) u95 95),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z4659,Z1101,Z1101⟩,⟨(R u103 Z2018 103),Z5700,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2744 117),(R (R Z7369 u64 64) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3858,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,Z5110,Z1235,Z1235⟩,⟨Z2212,(R Z5972 u80 80),Z2212,Z2212⟩,⟨(R u57 Z2914 57),Z7567,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4224,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,Z5257,Z1498,Z1498⟩,⟨Z2362,(R Z6585 u95 95),Z2362,Z2362⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7791 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u114 Z897 114),Z4413,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1827 4),Z5409,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1125,Z4700,Z1125,Z1125⟩,⟨(R Z2053 u39 39),Z5799,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2783 117),(R Z7431 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3882,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1310,Z5162,Z1310,Z1310⟩,⟨Z2238,(R Z6232 u64 64),Z2238,Z2238⟩,⟨(R u121 Z2944 121),Z7644,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4257,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1541 96),Z5295,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,(R Z6712 u64 64),Z2401,Z2401⟩,⟨Z3231,(R Z7842 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u91 Z961 91),Z4501,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),Z5531,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,(R (R Z7117 u64 64) u74 74),Z2639,Z2639⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,Z4721,Z1153,Z1153⟩,⟨Z2076,Z5822,Z2076,Z2076⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7458 u80 80) u95 95),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5186,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u106 Z2271 106),(R Z6320 u80 80),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),(R Z7687 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4300,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u1 Z1663 1),Z5335,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6828 u64 64),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u68 Z1006 68),Z4606,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z5569,Z1935,Z1935⟩,⟨(R u114 Z2694 114),(R Z7199 u80 80),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1198,Z5066,Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z5848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2891,(R (R Z7487 u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z464 u42 42),Z4184,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1431 96),Z5223,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2313,(R Z6492 u64 64),Z2313,Z2313⟩,⟨Z3088,Z7759,Z3088,Z3088⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4387,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨(R Z2475 u64 64),(R Z6940 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3325⟩,⟨⟨(R u117 Z1062 117),Z4629,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z5676,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z7280,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1070,Z4638,Z1070,Z1070⟩,⟨Z1974,Z5682,Z1974,Z1974⟩,⟨(R u53 Z2728 53),(R Z7289 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3827,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1212,Z5079,Z1212,Z1212⟩,⟨(R (R u106 Z2183 106) u122 122),Z5863,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z2900,Z7518,Z2900,Z2900⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4197,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1447,Z5231,Z1447,Z1447⟩,⟨Z2321,Z6537,Z2321,Z2321⟩,⟨(R Z3099 u122 122),(R Z7767 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u65 Z845 65),Z4392,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1796 103),Z5392,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2485,(R Z6958 u64 64),Z2485,Z2485⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z4666,Z1110,Z1110⟩,⟨(R u103 Z2025 103),Z5705,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7397 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨(R u121 Z1271 121),Z5129,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6061,Z2219,Z2219⟩,⟨(R u57 Z2921 57),Z7594,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4238,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z5282,Z1509,Z1509⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6656,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3180 u64 64),(R Z7807 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z917,Z4419,Z917,Z917⟩,⟨(R u4 Z1836 4),Z5414,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2602 114),(R Z7035 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,Z4707,Z1134,Z1134⟩,⟨(R u103 Z2060 103),Z5809,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2788 117),(R Z7439 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z3907,Z334,Z334⟩,⟨(R (R Z1337 u74 74) u122 122),Z5168,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2247,Z6284,Z2247,Z2247⟩,⟨Z2999,(R Z7672 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z634 78),Z4278,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,Z5305,Z1568,Z1568⟩,⟨Z2428,Z6761,Z2428,Z2428⟩,⟨Z3237,(R Z7850 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z978 4),Z4507,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5556,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2661 u113 113),(R (R (R Z7144 u64 64) u74 74) u95 95),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1176 u95 95),Z4727,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2099 57),Z5832,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7474 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4161,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1410,Z5191,Z1410,Z1410⟩,⟨(R u106 Z2280 106),(R Z6340 u80 80),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7724,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4306,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1734 u42 42),Z5354,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2454,Z6871,Z2454,Z2454⟩,(R u96 Z3305 96)⟩,⟨⟨(R u68 Z1015 68),Z4612,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1946,Z5579,Z1946,Z1946⟩,⟨Z2699,Z7235,Z2699,Z2699⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1087,Z4644,Z1087,Z1087⟩,⟨(R u103 Z2007 103),Z5686,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2735 53),(R Z7304 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3832,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),Z5085,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z5867,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z2905,Z7553,Z2905,Z2905⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4208,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1469,Z5249,Z1469,Z1469⟩,⟨Z2345,Z6549,Z2345,Z2345⟩,⟨(R Z3104 u122 122),(R Z7783 u95 95),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z869,Z4402,Z869,Z869⟩,⟨(R u103 Z1803 103),Z5396,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2492,Z6972,Z2492,Z2492⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1117,Z4671,Z1117,Z1117⟩,⟨(R u103 Z2029 103),Z5791,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2757 53),(R Z7408 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨(R u121 Z1279 121),Z5135,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z6148 u74 74),Z2223,Z2223⟩,⟨(R u57 Z2928 57),Z7615,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4244,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),Z5287,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2386 106),(R Z6672 u64 64),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3200,(R Z7829 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R Z941 u27 27),Z4482,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z5523,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7065 u74 74),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3727,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1141,Z4713,Z1141,Z1141⟩,⟨(R u103 Z2065 103),Z5813,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2808 53),(R Z7448 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3959,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1370 91),Z5173,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2259,(R Z6301 u80 80),Z2259,Z2259⟩,⟨(R u57 Z3010 57),(R Z7677 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4285,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1647 96),Z5310,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u79 Z2434 79),(R Z6787 u80 80),(R u79 Z2434 79),(R u79 Z2434 79)⟩,(R Z3261 u95 95)⟩,⟨⟨(R u4 Z986 4),Z4511,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5561,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2671,(R Z7155 u74 74),Z2671,Z2671⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1180 u95 95),Z4731,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5836,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2878,(R (R Z7478 u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4171,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5199,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2285,Z6361,Z2285,Z2285⟩,⟨(R Z3074 u64 64),Z7744,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z4310,(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u106 Z1743 106),Z5359,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2459,(R Z6883 u64 64),Z2459,Z2459⟩,(R u96 Z3309 96)⟩,⟨⟨(R u53 Z1027 53),Z4616,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1950,Z5583,Z1950,Z1950⟩,⟨(R u114 Z2704 114),Z7254,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,Z4648,Z1098,Z1098⟩,⟨(R u103 Z2012 103),Z5691,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2740 117),(R Z7342 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3839,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),Z5106,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z5871,Z2198,Z2198⟩,⟨Z2909,Z7558,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z548 4),Z4220,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u95 95),Z5254,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2350,Z6561,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7787 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z888 u50 50),Z4408,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1818,Z5401,Z1818,Z1818⟩,⟨(R Z2503 u80 80),Z6998,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,Z4695,Z1122,Z1122⟩,⟨Z2047,Z5795,Z2047,Z2047⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7428 u80 80),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3879,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1300,Z5158,Z1300,Z1300⟩,⟨Z2235,Z6193,Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z7640,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z619,Z4250,Z619,Z619⟩,⟨(R u96 Z1537 96),Z5291,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6700 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3208,Z7837,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z952 91),Z4493,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1859 68),Z5528,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,(R (R Z7077 u74 74) u80 80),Z2623,Z2623⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1149,Z4718,Z1149,Z1149⟩,⟨Z2071,Z5818,Z2071,Z2071⟩,⟨(R u53 Z2821 53),(R (R Z7455 u80 80) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4126,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2268 u42 42),(R Z6312 u80 80),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z7682,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u80 80),Z4293,(R (R u78 (R Z699 u74 74) 78) u80 80),(R (R u78 (R Z699 u74 74) 78) u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z5331,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u103 Z2438 103),Z6819,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u68 Z999 68),Z4594,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z5565,Z1924,Z1924⟩,⟨(R Z2690 u50 50),(R Z7170 u74 74),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,Z5061,Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2884 u64 64),(R Z7483 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4178,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5205,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2299,(R Z6457 u95 95),Z2299,Z2299⟩,⟨Z3083,Z7755,Z3083,Z3083⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4374,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u114 Z1750 114),Z5382,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2467,Z6914,Z2467,Z2467⟩,Z3319⟩,⟨⟨(R u117 Z1056 117),Z4620,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z5672,Z1963,Z1963⟩,⟨Z2709,Z7269,Z2709,Z2709⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,Z4660,Z1103,Z1103⟩,⟨(R u103 Z2021 103),Z5701,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2745 117),Z7380,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3859,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),Z5111,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z5989,Z2213,Z2213⟩,⟨(R u57 Z2916 57),Z7575,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4226,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u95 95),Z5277,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2375 106),(R Z6589 u95 95),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7793 u64 64) u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u114 Z899 114),Z4414,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1828 4),Z5410,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,Z4701,Z1126,Z1126⟩,⟨(R Z2055 u39 39),Z5800,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7433 u64 64) u80 80),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3883,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1311,Z5163,Z1311,Z1311⟩,⟨Z2239,(R Z6236 u80 80),Z2239,Z2239⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7649,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4265,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5296,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2402,(R Z6716 u80 80),Z2402,Z2402⟩,⟨(R Z3232 u64 64),Z7843,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z966,Z4502,Z966,Z966⟩,⟨(R u68 Z1864 68),Z5551,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,(R Z7123 u74 74),Z2649,Z2649⟩,Z3447⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1155,Z4722,Z1155,Z1155⟩,⟨Z2082,Z5828,Z2082,Z2082⟩,⟨(R u117 Z2836 117),(R (R (R Z7460 u64 64) u80 80) u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4141,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5187,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u106 Z2272 106),(R Z6328 u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),(R Z7696 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u80 80),Z4301,(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R u78 (R Z704 u74 74) 78) u80 80)⟩,⟨(R u65 Z1689 65),Z5336,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2444 103),(R Z6838 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u68 Z1008 68),Z4607,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨(R u114 Z2695 114),(R (R Z7201 u64 64) u80 80),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),Z5069,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2163 106),Z5849,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2892,(R (R Z7488 u64 64) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4185,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1432 96),Z5226,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2316,Z6493,Z2316,Z2316⟩,⟨Z3095,Z7760,Z3095,Z3095⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4388,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1773,Z5387,Z1773,Z1773⟩,⟨(R Z2477 u64 64),(R (R Z6945 u64 64) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3327⟩,⟨⟨(R u117 Z1064 117),Z4632,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z5677,Z1970,Z1970⟩,⟨(R u53 Z2724 53),(R Z7282 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,Z4640,Z1076,Z1076⟩,⟨Z1975,Z5683,Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z7290,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3828,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),Z5080,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z5864,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨Z2902,(R (R Z7538 u64 64) u95 95),Z2902,Z2902⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4199,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1449,Z5232,Z1449,Z1449⟩,⟨Z2325,Z6541,Z2325,Z2325⟩,⟨(R Z3100 u122 122),(R Z7768 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u65 Z849 65),Z4393,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1797 103),Z5393,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2486,Z6959,Z2486,Z2486⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z4668,Z1113,Z1113⟩,⟨(R u103 Z2026 103),Z5706,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2753,(R Z7400 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5130,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,(R Z6100 u64 64),Z2220,Z2220⟩,⟨(R u57 Z2922 57),(R Z7596 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4239,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z5283,Z1518,Z1518⟩,⟨(R u78 Z2383 78),Z6660,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3181 u64 64),Z7812,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨(R u4 Z1837 4),Z5415,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2605 114),(R Z7036 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨(R u103 Z2061 103),Z5810,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2789 117),(R Z7441 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3911,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5169,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2248,(R Z6289 u64 64),Z2248,Z2248⟩,⟨(R u57 Z3000 57),Z7673,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4281,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5306,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u103 Z2429 103),(R Z6763 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3245,(R Z7851 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z980 4),Z4508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z5557,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u113 113),(R Z7147 u74 74),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1177 u95 95),Z4728,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),(R Z7475 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z384 u80 80),Z4162,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5192,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2281 106),(R Z6344 u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3052,Z7727,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4307,(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5355,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2455,(R Z6873 u64 64),Z2455,Z2455⟩,(R u96 Z3306 96)⟩,⟨⟨(R u68 Z1016 68),Z4613,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,Z5580,Z1947,Z1947⟩,⟨Z2700,(R Z7237 u64 64),Z2700,Z2700⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z4645,Z1088,Z1088⟩,⟨(R u103 Z2008 103),Z5688,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2736 53),(R (R Z7306 u64 64) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1221,Z5086,Z1221,Z1221⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨Z2906,Z7554,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z532 79),Z4217,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1471,Z5250,Z1471,Z1471⟩,⟨Z2346,Z6553,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7784 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z875,Z4403,Z875,Z875⟩,⟨Z1805,Z5398,Z1805,Z1805⟩,⟨Z2494,Z6976,Z2494,Z2494⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3672,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1118,Z4672,Z1118,Z1118⟩,⟨Z2030,Z5792,Z2030,Z2030⟩,⟨(R u53 Z2761 53),(R Z7411 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨(R u121 Z1280 121),Z5136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6160 u74 74),Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z7617 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z4246,(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u78 Z1532 78),Z5288,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6680,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3205 u122 122),Z7833,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z943 u27 27),Z4484,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1853 68),Z5524,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7068 u74 74) u80 80),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3729,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,Z4714,Z1146,Z1146⟩,⟨(R u103 Z2066 103),Z5814,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2810 53),(R Z7449 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3963,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1375 91),Z5174,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2261,(R Z6304 u80 80),Z2261,Z2261⟩,⟨(R u57 Z3011 57),Z7678,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4286,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1650 96),Z5311,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u103 Z2435 103),(R Z6790 u80 80),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z987 4),Z4512,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5562,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2683,(R (R Z7162 u64 64) u74 74),Z2683,Z2683⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1181 u95 95),Z4732,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5837,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2880 u64 64),(R Z7479 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4173,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1423 91),Z5200,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2287,Z6409,Z2287,Z2287⟩,⟨(R Z3075 u64 64),(R Z7747 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z4311,(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨(R u114 Z1744 114),Z5360,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2461,(R Z6889 u74 74),Z2461,Z2461⟩,(R u96 Z3310 96)⟩,⟨⟨(R u53 Z1032 53),Z4617,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5584,Z1954,Z1954⟩,⟨(R u114 Z2705 114),(R Z7256 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z4653,Z1099,Z1099⟩,⟨(R u103 Z2013 103),Z5692,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2741 117),Z7350,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3840,Z225,Z225⟩,⟨(R u96 Z1228 96),Z5107,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,Z5872,Z2207,Z2207⟩,⟨Z2910,Z7562,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z551 4),Z4222,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u95 95),Z5255,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2351,(R Z6565 u64 64),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7788 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u114 Z894 114),Z4409,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u4 Z1822 4),Z5402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2504 u80 80),(R Z7000 u64 64),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3679,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,Z4696,Z1123,Z1123⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,⟨(R u117 Z2781 117),(R Z7429 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3880,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1302,Z5160,Z1302,Z1302⟩,⟨Z2236,Z6212,Z2236,Z2236⟩,⟨(R u121 Z2940 121),Z7641,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4251,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5293,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6704,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3209 u122 122),(R Z7839 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u91 Z954 91),Z4498,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1860 68),Z5529,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,(R (R Z7079 u74 74) u80 80),Z2634,Z2634⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z4719,Z1151,Z1151⟩,⟨Z2072,Z5819,Z2072,Z2072⟩,⟨(R u117 Z2833 117),(R (R Z7456 u80 80) u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4128,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5183,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2269 106),(R (R Z6313 u80 80) u95 95),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),(R Z7684 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),Z4294,(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5332,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u79 Z2440 79),Z6823,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3295⟩,⟨⟨(R u68 Z1002 68),Z4596,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z5567,Z1928,Z1928⟩,⟨(R Z2692 u50 50),(R (R Z7172 u64 64) u74 74),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3800,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1189,Z5064,Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),(R (R Z7485 u64 64) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4181,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1429 91),Z5206,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2308,Z6477,Z2308,Z2308⟩,⟨Z3084,Z7756,Z3084,Z3084⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4376,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5383,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2469,(R Z6916 u64 64),Z2469,Z2469⟩,Z3321⟩,⟨⟨(R u117 Z1058 117),Z4622,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1964,Z5673,Z1964,Z1964⟩,⟨Z2717,(R Z7271 u64 64),Z2717,Z2717⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z4662,Z1104,Z1104⟩,⟨(R u103 Z2022 103),Z5702,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2749 117),(R Z7387 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3860,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5112,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2214,Z6008,Z2214,Z2214⟩,⟨(R u57 Z2917 57),Z7576,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4228,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z5278,Z1500,Z1500⟩,⟨(R u78 Z2378 78),(R (R Z6597 u64 64) u95 95),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3158,(R (R Z7795 u64 64) u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u114 Z903 114),Z4416,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1831 4),Z5411,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7025,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,Z4702,Z1127,Z1127⟩,⟨(R u103 Z2057 103),Z5801,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7434 u80 80),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3884,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1313,Z5164,Z1313,Z1313⟩,⟨Z2240,Z6253,Z2240,Z2240⟩,⟨(R u57 Z2947 57),(R Z7651 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4266,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u78 Z1543 78),Z5297,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,⟨(R Z3233 u64 64),(R Z7845 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,Z4504,Z970,Z970⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨Z2658,(R Z7125 u74 74),Z2658,Z2658⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,Z4724,Z1161,Z1161⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u117 Z2843 117),(R Z7462 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4142,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5188,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2274,(R Z6332 u80 80),Z2274,Z2274⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7715,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4302,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1700 65),Z5337,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6847 u64 64),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3301⟩,⟨⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,Z5571,Z1939,Z1939⟩,⟨(R u114 Z2696 114),Z7212,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3808,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1206 u32 32),Z5070,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2164 106),Z5850,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2894,Z7510,Z2894,Z2894⟩⟩,⟨⟨Z493,Z4186,Z493,Z493⟩,⟨(R u96 Z1433 96),Z5227,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2318,Z6512,Z2318,Z2318⟩,⟨Z3096,(R Z7762 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z814 1),Z4389,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u39 39),Z5388,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2478 u64 64),Z6947,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3331⟩,⟨⟨(R u117 Z1065 117),Z4634,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z5678,Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z7284,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3587⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31418 ok31418)
