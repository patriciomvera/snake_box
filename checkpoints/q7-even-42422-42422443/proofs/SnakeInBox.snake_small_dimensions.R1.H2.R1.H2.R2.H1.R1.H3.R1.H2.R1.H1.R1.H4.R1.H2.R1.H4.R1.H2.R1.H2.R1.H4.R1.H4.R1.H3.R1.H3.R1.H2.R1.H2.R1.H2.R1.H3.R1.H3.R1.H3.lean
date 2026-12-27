import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s16432 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412697181293080428596) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 103365099356196) (lf 59926403915789) (lf 59926403915789)) (lf 123159866572952) (lf 3227975)) (node (node (lf 11476770955) (lf 8265123241897275113548) (lf 11476770955) (lf 11476770955)) (lf 94905178115550791936065562) (lf 1013430876934635680) (lf 95666571690028)) (node (node (lf 12416393365) (lf 1135030259722010720) (lf 12416393365) (lf 12416393365)) (lf 55531042086981) (lf 16980484325) (lf 1008908580172857402)) (node (node (lf 11476967587) (lf 8117450179329202356244) (lf 11476967587) (lf 11476967587)) (lf 8707800064226900869260) (lf 3162371) (lf 138546921832455))) (node (node (node (lf 1597587) (lf 5772050486) (lf 1597587) (lf 1597587)) (node (lf 8781442908838841073806) (lf 7231979457584931782704) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 68725718605901) (lf 3277145)) (node (node (lf 783705509597364358) (lf 1135020364117229646) (lf 783705509597364358) (lf 783705509597364358)) (lf 8389107765) (lf 129757943210180) (lf 131950321729580)) (node (node (lf 14832328853) (lf 7674566187574735667212) (lf 14832328853) (lf 14832328853)) (lf 4899528773) (lf 1974385) (lf 112158642372615)) (node (node (lf 810740302977712260) (lf 7231979443291280621590) (lf 810740302977712260) (lf 810740302977712260)) (lf 936862535504150670) (lf 3326221) (lf 981896874993221676))) (node (node (node (lf 1171591) (lf 918836587021303866) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 108864268189756) (lf 3959857203) (lf 3959857203)) (lf 16980353229) (lf 3424615)) (node (node (lf 14027071633) (lf 1135030259721961556) (lf 14027071633) (lf 14027071633)) (lf 516143) (lf 16175145129) (lf 1080959577006932014)) (node (node (lf 990895282450497676) (lf 5903633721598635327502) (lf 990895282450497676) (lf 990895282450497676)) (lf 15638012101) (lf 1085497268139327664) (lf 8456404999)) (node (node (lf 7046766631) (lf 103364428267546) (lf 7046766631) (lf 7046766631)) (lf 123709085573265) (lf 3440941) (lf 1135026961187029036))) (node (node (node (lf 1253509) (lf 1026922978078392378) (lf 1253509) (lf 1253509)) (node (lf 103366241058964) (lf 120960238452816) (lf 103366241058964) (lf 103366241058964)) (lf 1040471) (lf 3449251)) (node (node (lf 5838921751) (lf 1135039055815114838) (lf 5838921751) (lf 5838921751)) (lf 4094107697) (lf 1663147) (lf 98964502642695)) (node (node (lf 221199) (lf 104463134605326) (lf 221199) (lf 221199)) (lf 44535388921869) (lf 1040507) (lf 123154228822112)) (node (node (lf 15637881001) (lf 7969930276531855818784) (lf 15637881001) (lf 15637881001)) (lf 48933972254741) (lf 3473723) (lf 1026916381008625710)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281033994292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 107763145932836) (lf 1433647) (lf 1433647)) (lf 121510733373595) (lf 3211601)) (node (node (lf 13624270987) (lf 981896877409255500) (lf 13624270987) (lf 13624270987)) (lf 104466222637210) (lf 1013430876934635680) (lf 102263507337260)) (node (node (lf 14564139161) (lf 1080989263351119972) (lf 14564139161) (lf 14564139161)) (lf 918844288368394372) (lf 1957999) (lf 1080966174210916410)) (node (node (lf 55528894275619) (lf 5903651740395191353366) (lf 55528894275619) (lf 55528894275619)) (lf 1695823) (lf 3514795) (lf 981883680853491756))) (node (node (node (lf 106501) (lf 119852807929910) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 108863462883376) (lf 7583703087) (lf 7583703087)) (lf 68725718556749) (lf 3473755)) (node (node (lf 2214731791) (lf 981897976920883278) (lf 2214731791) (lf 2214731791)) (lf 139100906021045) (lf 129757741613220) (lf 8456077317)) (node (node (lf 10805747853) (lf 90169349013516) (lf 10805747853) (lf 10805747853)) (lf 5436416069) (lf 13577312605488510795824) (lf 9060401236)) (node (node (lf 1026919682362613892) (lf 7674728322658879438870) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1071970524325265550) (lf 3277077) (lf 113258154016812))) (node (node (node (lf 335879) (lf 102263037788218) (lf 335879) (lf 335879)) (node (lf 1482805) (lf 127555966140476) (lf 1482805) (lf 1482805)) (lf 794715) (lf 3391851)) (node (node (lf 1812127763) (lf 138546921832532) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 892971) (lf 837768495663366196)) (node (node (lf 4228128795) (lf 5903651735997144842254) (lf 4228128795) (lf 4228128795)) (lf 1663051) (lf 13651140117477859147826) (lf 8926511190)) (node (node (lf 3825606697) (lf 90170691190816) (lf 3825606697) (lf 3825606697)) (lf 132506252353681) (lf 3457327) (lf 123153758814252))) (node (node (node (lf 1384593) (lf 927853679196356684) (lf 1384593) (lf 1384593)) (lf 11437260579666835947542) (lf 6510321745) (lf 3391869)) (node (node (lf 10134634630) (lf 9298167939321234718810) (lf 10134634630) (lf 10134634630)) (lf 1441185969646010416) (lf 8389533805) (lf 8926167094)) (node (node (lf 516119) (lf 118756785979406) (lf 516119) (lf 516119)) (lf 51132727140365) (lf 14020088513050675347548) (lf 1080989263820882020)) (node (node (lf 3959791659) (lf 120957017227296) (lf 3959791659) (lf 3959791659)) (lf 5973401671) (lf 3375425) (lf 837768495193604148)))) (node (node (node (node (lf 1597573) (lf 102260219002934) (lf 1597573) (lf 1597573)) (node (lf 105015240155307) (lf 103365233573926) (lf 105015240155307) (lf 105015240155307)) (lf 120960977551514) (lf 3375445)) (node (node (lf 9887652990688889487364) (lf 112158642585676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1548349) (lf 1876069) (lf 8926167084)) (node (node (lf 14698111115) (lf 1135039055949430896) (lf 14698111115) (lf 14698111115)) (lf 56630687948871) (lf 7584210991) (lf 102263642112058)) (node (node (lf 88253503491431971867082756) (lf 84672461881366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5302181903) (lf 3211529) (lf 927843783054671916))) (node (node (node (lf 1155205) (lf 119853613269046) (lf 1155205) (lf 1155205)) (node (lf 132503030849681) (lf 120958090969136) (lf 132503030849681) (lf 132503030849681)) (lf 139103322218715) (lf 3318163)) (node (node (lf 5436088337) (lf 123151745466452) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 1908841) (lf 95666437537838)) (node (node (lf 14832377997) (lf 8117423153333391573004) (lf 14832377997) (lf 14832377997)) (lf 7047094345) (lf 132507057856721) (lf 123154362794068)) (node (node (lf 783718705347707014) (lf 114359276273686) (lf 783718705347707014) (lf 783718705347707014)) (lf 62128917192781) (lf 3211543) (lf 8456405036))) (node (node (node (lf 598057) (lf 1080966172667199546) (lf 598057) (lf 598057)) (node (lf 33538661720085) (lf 8560262132181328658494) (lf 33538661720085) (lf 33538661720085)) (lf 1040481) (lf 3408241)) (node (node (lf 1220629) (lf 1080983764853276758) (lf 1220629) (lf 1220629)) (lf 8523341879) (lf 811051) (lf 1008905281503756340)) (node (node (lf 270359) (lf 8117288046444081840142) (lf 270359) (lf 270359)) (lf 13893214411) (lf 7852564565) (lf 1026940570734198874)) (node (node (lf 11879653543) (lf 101165807632416) (lf 11879653543) (lf 11879653543)) (lf 8855446076609772716176) (lf 3473717) (lf 138546921832492))) (node (node (node (lf 1646761) (lf 1008918473160163404) (lf 1646761) (lf 1646761)) (lf 3825639449) (lf 6510223393) (lf 3539325)) (node (node (lf 2214797333) (lf 1080983764853375066) (lf 2214797333) (lf 2214797333)) (lf 1597507) (lf 7315693645) (lf 131950321729590)) (node (node (lf 270353) (lf 7010483405318030360596) (lf 270353) (lf 270353)) (lf 114912724082885) (lf 114852565098911132447113276) (lf 131950321729638)) (node (node (lf 12550758563) (lf 7010555471708161441828) (lf 12550758563) (lf 12550758563)) (lf 1777753) (lf 3547567) (lf 927840487741177908)))) (node (node (node (node (lf 1597575) (lf 112155958018102) (lf 1597575) (lf 1597575)) (node (lf 131403519221903) (lf 101166881374256) (lf 131403519221903) (lf 131403519221903)) (lf 53332555817037) (lf 3539285)) (node (node (lf 13758505101) (lf 113258154065998) (lf 13758505101) (lf 13758505101)) (lf 33539064504365) (lf 107598678076771388835266596) (lf 123154362794028)) (node (node (lf 12684894363) (lf 7674521151578461880332) (lf 12684894363) (lf 12684894363)) (lf 927851487757353094) (lf 8523735087) (lf 1080976069681348684)) (node (node (lf 88255274414894044227608580) (lf 6789140491931134230550) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 114912858267791) (lf 3195149) (lf 1008908577555300396))) (node (node (node (lf 122887) (lf 8456552502) (lf 122887) (lf 122887)) (node (lf 131953275027600) (lf 8117450199120411656248) (lf 131953275027600) (lf 131953275027600)) (lf 16980353243) (lf 3424613)) (node (node (lf 14026940559) (lf 1008926169741606996) (lf 14026940559) (lf 14026940559)) (lf 8523341883) (lf 16175145189) (lf 95666437799982)) (node (node (lf 14832607373) (lf 5534689832924518449166) (lf 14832607373) (lf 14832607373)) (lf 14564270279) (lf 1085498367919587536) (lf 138547391594580)) (node (node (lf 1384489) (lf 8117288053041151606810) (lf 1384489) (lf 1384489)) (lf 132505178595533) (lf 3260709) (lf 6845808684))) (node (node (node (lf 1253511) (lf 8855419042361449857082) (lf 1253511) (lf 1253511)) (node (lf 101716973625493) (lf 114362497499206) (lf 101716973625493) (lf 101716973625493)) (lf 745551) (lf 3391859)) (node (node (lf 10182981044251920580612) (lf 1080987063388209238) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1564846) (lf 1941707) (lf 1135006071070359604)) (node (node (lf 1812127759) (lf 96766553096206) (lf 1812127759) (lf 1812127759)) (lf 14698537163) (lf 1777849) (lf 119855693938778)) (node (node (lf 12416524453) (lf 104464342564896) (lf 12416524453) (lf 12416524453)) (lf 51132995625029) (lf 3473719) (lf 95665968021550))) (node (node (node (lf 2885787659) (lf 1008918473160179788) (lf 2885787659) (lf 2885787659)) (lf 1531963) (lf 123709890961569) (lf 3441023)) (node (node (lf 10268893333) (lf 1080983765792981082) (lf 10268893333) (lf 10268893333)) (lf 13624713411) (lf 7315497005) (lf 927843786880041018)) (node (node (lf 123156108083344) (lf 7674638249566820237332) (lf 123156108083344) (lf 123156108083344)) (lf 130306960662733) (lf 16980345020) (lf 8926511206)) (node (node (lf 33538393350181) (lf 96768029491236) (lf 33538393350181) (lf 33538393350181)) (lf 12691792317210438467608) (lf 3260741) (lf 98964502904884))))) (node (node (node (node (node (lf 155659) (lf 8855419039062914973748) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 7231979450987862016036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1794139) (lf 3440973)) (node (node (lf 13624254603) (lf 8412697194487219961932) (lf 13624254603) (lf 13624254603)) (lf 105016045559963) (lf 123709823844512) (lf 98964972404780)) (node (node (lf 14563877013) (lf 123153758863456) (lf 14563877013) (lf 14563877013)) (lf 97926090784102505085681668) (lf 15906676941) (lf 1026922978548154426)) (node (node (lf 11476983971) (lf 107762072190996) (lf 11476983971) (lf 11476983971)) (lf 8707854109071898132620) (lf 3227907) (lf 1008901980485435436))) (node (node (node (lf 1597603) (lf 119852807913526) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 104465416306736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332555767885) (lf 3342681)) (node (node (lf 927820697673220230) (lf 113258154082382) (lf 927820697673220230) (lf 927820697673220230)) (lf 8389107757) (lf 129757943210148) (lf 131950455947308)) (node (node (lf 12684845197) (lf 8117288045344570212364) (lf 12684845197) (lf 12684845197)) (lf 5436416071) (lf 62129856913489) (lf 113258758062158)) (node (node (lf 1026913085091496068) (lf 8117423158830949711894) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8781587041621250719886) (lf 3178773) (lf 1080976068271767596))) (node (node (node (lf 1237127) (lf 8043708259921224646714) (lf 1237127) (lf 1237127)) (node (lf 3557187619) (lf 114361826410556) (lf 3557187619) (lf 3557187619)) (lf 1135030266232520908) (lf 3457383)) (node (node (lf 14027202705) (lf 123153758814292) (lf 14027202705) (lf 14027202705)) (lf 8523341871) (lf 909421) (lf 1135002772535476270)) (node (node (lf 990895282853150860) (lf 6936651389728249266190) (lf 990895282853150860) (lf 990895282853150860)) (lf 14564335817) (lf 958515) (lf 119855827861590)) (node (node (lf 3288670245) (lf 104463939911706) (lf 3288670245) (lf 3288670245)) (lf 132505178595473) (lf 3457325) (lf 119855223881772))) (node (node (node (lf 1384581) (lf 102263037935674) (lf 1384581) (lf 1384581)) (node (lf 31339772698647) (lf 120960775323736) (lf 31339772698647) (lf 31339772698647)) (lf 1040463) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 131949851967574) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094107681) (lf 130857723052202) (lf 102263507337270)) (node (node (lf 516123) (lf 107761669537806) (lf 516123) (lf 516123)) (lf 42336231399437) (lf 1007707) (lf 123153758814215)) (node (node (lf 1400875) (lf 8117504229121800667168) (lf 1400875) (lf 1400875)) (lf 51132995510293) (lf 3506491) (lf 9298239972726016966702)))) (node (node (node (node (lf 1138821) (lf 1026919679543509044) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 120957285662756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14765744330) (lf 3244369)) (node (node (lf 11476885643) (lf 9298167931624653324364) (lf 11476885643) (lf 11476885643)) (lf 855787295844155546) (lf 827491) (lf 102263641554988)) (node (node (lf 1269787) (lf 1135032458879664228) (lf 1269787) (lf 1269787)) (lf 8412634141899923931268) (lf 7584211047) (lf 1135009369605242938)) (node (node (lf 55528357437477) (lf 6936669408524805292054) (lf 55528357437477) (lf 55528357437477)) (lf 5436465223) (lf 3547567) (lf 1135006070465789996))) (node (node (node (lf 172037) (lf 123151745466422) (lf 172037) (lf 172037)) (node (lf 62125695672361) (lf 114361021104176) (lf 62125695672361) (lf 62125695672361)) (lf 12839366271999406669900) (lf 3490139)) (node (node (lf 2214731789) (lf 1008919574685155406) (lf 2214731789) (lf 2214731789)) (lf 16980091067) (lf 61029942616135) (lf 8926511148)) (node (node (lf 12684894357) (lf 7674638245168773726220) (lf 12684894357) (lf 12684894357)) (lf 5973286981) (lf 132507192074449) (lf 119855693643860)) (node (node (lf 1368103) (lf 8117450180428713984022) (lf 1368103) (lf 1368103)) (lf 1712209) (lf 3293461) (lf 5772050476))) (node (node (node (lf 335889) (lf 981886979388653626) (lf 335889) (lf 335889)) (node (lf 29140480991253) (lf 8117450202418946539582) (lf 29140480991253) (lf 29140480991253)) (lf 8523620439) (lf 3457387)) (node (node (lf 10134659219) (lf 1008926169741606998) (lf 10134659219) (lf 10134659219)) (lf 8523341883) (lf 909411) (lf 918833288956182580)) (node (node (lf 270363) (lf 7010456380421731205134) (lf 270363) (lf 270363)) (lf 6107537483) (lf 8389566565) (lf 8456421383)) (node (node (lf 7046832169) (lf 7969786161343779700768) (lf 7046832169) (lf 7046832169)) (lf 8265082710607389065360) (lf 3375413) (lf 125352782102572))) (node (node (node (lf 1646737) (lf 927853681880711244) (lf 1646737) (lf 1646737)) (lf 11437260579116744491030) (lf 6510321697) (lf 3416479)) (node (node (lf 1677910037) (lf 1008926171754922074) (lf 1677910037) (lf 1677910037)) (lf 1441185969646010400) (lf 7584194637) (lf 119855693643830)) (node (node (lf 516111) (lf 120955809267726) (lf 516111) (lf 516111)) (lf 51132458639373) (lf 14020088513050675347516) (lf 1135032459349426276)) (node (node (lf 3959808043) (lf 7010510435711887654948) (lf 3959808043) (lf 3959808043)) (lf 5973401623) (lf 3408193) (lf 918833285802065972)))) (node (node (node (node (lf 1138823) (lf 981886979388424246) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 7231979452087373643814) (lf 97318524510351) (lf 97318524510351)) (lf 14698496154) (lf 3424597)) (node (node (lf 9887797105876965343236) (lf 1080976069211586636) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 4094124085) (lf 57731139018789) (lf 8926183468)) (node (node (lf 14698373275) (lf 11811971120) (lf 14698373275) (lf 14698373275)) (lf 98530627489893313900199942) (lf 8523735143) (lf 112159112200268)) (node (node (lf 88255274378863047984037892) (lf 7010483406417541988374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912858300615) (lf 3227913) (lf 102260219002924))) (node (node (node (lf 1220741) (lf 119855223881782) (lf 1220741) (lf 1220741)) (node (lf 97318457376912) (lf 127555160834096) (lf 97318457376912) (lf 97318457376912)) (lf 15101305051) (lf 3514795)) (node (node (lf 9731956877) (lf 131948912230484) (lf 9731956877) (lf 9731956877)) (lf 4228341815) (lf 62129454243941) (lf 837765197128482862)) (node (node (lf 14832607393) (lf 107761535320076) (lf 14832607393) (lf 14832607393)) (lf 7047159881) (lf 132507057856689) (lf 125353251864660)) (node (node (lf 783718705347707014) (lf 118757322850326) (lf 783718705347707014) (lf 783718705347707014)) (lf 101553310987325458780586000) (lf 3178789) (lf 119852807929900))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369000951866) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93091568025198314593337380) (lf 120959030493246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8523571287) (lf 3457393)) (node (node (lf 46732801122323) (lf 1135026961187029078) (lf 46732801122323) (lf 46732801122323)) (lf 12819316910) (lf 614443) (lf 1026919680013271092)) (node (node (lf 4228128783) (lf 87970459942926) (lf 4228128783) (lf 4228128783)) (lf 13758980291) (lf 7852564533) (lf 1026940570868416602)) (node (node (lf 12416524455) (lf 7010609512704666730528) (lf 12416524455) (lf 12416524455)) (lf 5839167571) (lf 3522869) (lf 810743598894448686))) (node (node (node (lf 7379454317793767374980) (lf 1135019264605585484) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12416622761) (lf 53332555800609) (lf 3359103)) (node (node (lf 3825410069) (lf 1135026961187127386) (lf 3825410069) (lf 3825410069)) (lf 4765294659) (lf 7315693613) (lf 138547391594550)) (node (node (lf 794657) (lf 87970862596116) (lf 794657) (lf 794657)) (lf 121510062301381) (lf 14020088509751603462204) (lf 131950455947366)) (node (node (lf 12550758539) (lf 7231916400593078714404) (lf 12550758539) (lf 12550758539)) (lf 53332287348821) (lf 3359043) (lf 98961818550324)))) (node (node (node (node (lf 1335435) (lf 112158642372662) (lf 1335435) (lf 1335435)) (node (lf 105015105904783) (lf 7010609521500759752752) (lf 105015105904783) (lf 105015105904783)) (lf 68725987057755) (lf 3178841)) (node (node (lf 918813498284261508) (lf 981897974504931406) (lf 918813498284261508) (lf 918813498284261508)) (lf 68723570860085) (lf 130307766132933) (lf 125353251864620)) (node (node (lf 14832378011) (lf 8117243009348296425484) (lf 14832378011) (lf 14832378011)) (lf 109964519030918) (lf 16175194319) (lf 1135019265209892940)) (node (node (lf 99517145063587) (lf 96767089967126) (lf 99517145063587) (lf 99517145063587)) (lf 131405666967695) (lf 3244301) (lf 1135009369000722476))) (node (node (node (lf 188423) (lf 131949851967542) (lf 188423) (lf 188423)) (node (lf 1080961229026295952) (lf 120958627840056) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 139103322218701) (lf 3457381)) (node (node (lf 11879456909) (lf 1080983764853276756) (lf 11879456909) (lf 11879456909)) (lf 4228309039) (lf 132506789388489) (lf 981880385204600878)) (node (node (lf 990879889287708812) (lf 7010429358823966933006) (lf 990879889287708812) (lf 990879889287708812)) (lf 15638012103) (lf 1085498367919587504) (lf 138547525812308)) (node (node (lf 2751782949) (lf 87971265249306) (lf 2751782949) (lf 2751782949)) (lf 123709085573321) (lf 3309861) (lf 138546787303468))) (node (node (node (lf 1384583) (lf 981886981804605498) (lf 1384583) (lf 1384583)) (node (lf 103366442524836) (lf 118760544075846) (lf 103366442524836) (lf 103366442524836)) (lf 1040475) (lf 3424627)) (node (node (lf 10182981059645284720644) (lf 1135030259721961558) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4228325425) (lf 1941675) (lf 1135006071204577332)) (node (node (lf 4228079639) (lf 101164599672846) (lf 4228079639) (lf 4228079639)) (lf 13893197963) (lf 15638143161) (lf 1026943869269082208)) (node (node (lf 15637749925) (lf 7674728328156437577760) (lf 15637749925) (lf 15637749925)) (lf 51132995624981) (lf 3359035) (lf 981880384734838830))) (node (node (node (lf 1812062219) (lf 1080976068271849548) (lf 1812062219) (lf 1812062219)) (lf 94905178124558541550665770) (lf 123709890896033) (lf 3473791)) (node (node (lf 10805780631) (lf 1135026961321525338) (lf 10805780631) (lf 10805780631)) (lf 13624729795) (lf 16175177957) (lf 102263507550266)) (node (node (lf 2617548835) (lf 96766955749396) (lf 2617548835) (lf 2617548835)) (lf 121510062301325) (lf 139104060407996) (lf 1135039056419192944)) (node (node (lf 26941055082509) (lf 7231952429390097743908) (lf 26941055082509) (lf 26941055082509)) (lf 12691792317210304249880) (lf 3342661) (lf 981883680853770292))))) (node (node (node (node (node (lf 286731) (lf 9298140896832749518900) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651596) (lf 8117423166527531106340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6241869851) (lf 3457357)) (node (node (lf 10403045515) (lf 8855419052257054507084) (lf 10403045515) (lf 10403045515)) (lf 105015911211163) (lf 123709823778976) (lf 98965106622508)) (node (node (lf 12416458905) (lf 1080987064327864416) (lf 12416458905) (lf 12416458905)) (lf 97926681115941660810297348) (lf 16980484301) (lf 102263507697722)) (node (node (lf 93469629776035) (lf 108861583835156) (lf 93469629776035) (lf 93469629776035)) (lf 8707854107422429315212) (lf 3260675) (lf 1135002771930857516))) (node (node (node (lf 7158066364012550996100) (lf 6845792310) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 7674728336952530599984) (lf 1450033) (lf 1450033)) (lf 68725987057749) (lf 3359067)) (node (node (lf 927837190414786694) (lf 8265123242996786741326) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723570810925) (lf 1062977070777794724) (lf 138547391594540)) (node (node (lf 14832328845) (lf 87970325725196) (lf 14832328845) (lf 14832328845)) (lf 5973286983) (lf 13577312605488510992464) (lf 1135020364721520718)) (node (node (lf 8412526037914533249156) (lf 8560145016600784257046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1071971074416656526) (lf 3195157) (lf 112158642372652))) (node (node (node (lf 1368199) (lf 981886979388637242) (lf 1368199) (lf 1368199)) (node (lf 3557187603) (lf 118759872987196) (lf 3557187603) (lf 3557187603)) (lf 6510305359) (lf 3260777)) (node (node (lf 1543675923) (lf 125352782102612) (lf 1543675923) (lf 1543675923)) (lf 1040447) (lf 893027) (lf 95666438127662)) (node (node (lf 2214813719) (lf 7010438366023221690382) (lf 2214813719) (lf 2214813719)) (lf 15638077641) (lf 811059) (lf 138547391594582)) (node (node (lf 3825541157) (lf 120956614574106) (lf 3825541157) (lf 3825541157)) (lf 132506252353741) (lf 3522861) (lf 1080987063388209196))) (node (node (node (lf 1646725) (lf 1080966173606936634) (lf 1646725) (lf 1646725)) (lf 34638307581975) (lf 1843297) (lf 3219847)) (node (node (lf 83573018345606) (lf 138546921832534) (lf 83573018345606) (lf 83573018345606)) (lf 4094042145) (lf 1941613) (lf 112159112134710)) (node (node (lf 4228046863) (lf 108861181181966) (lf 4228046863) (lf 4228046863)) (lf 51132727140421) (lf 1007675) (lf 123154363039840)) (node (node (lf 3154485291) (lf 114359947362336) (lf 3154485291) (lf 3154485291)) (lf 102762974726248130400632900) (lf 3522875) (lf 98964502659124)))) (node (node (node (node (lf 1204357) (lf 1080962875072053300) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 96768163708966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14765744282) (lf 3260753)) (node (node (lf 13624369291) (lf 1008918475173527628) (lf 13624369291) (lf 13624369291)) (lf 103366643761306) (lf 843875) (lf 112159112134700)) (node (node (lf 6107389979) (lf 131949851967590) (lf 6107389979) (lf 6107389979)) (lf 1026930679425286276) (lf 8523751535) (lf 1135009369739460666)) (node (node (lf 55528894308389) (lf 7010456384819777716246) (lf 55528894308389) (lf 55528894308389)) (lf 7449747535) (lf 3383707) (lf 98964502642732))) (node (node (node (lf 303109) (lf 131948912230454) (lf 303109) (lf 303109)) (node (lf 7583703085) (lf 8117540266714912718896) (lf 7583703085) (lf 7583703085)) (lf 12839492374438441861204) (lf 3539291)) (node (node (lf 3288473613) (lf 1135020364251758670) (lf 3288473613) (lf 3288473613)) (lf 16980091061) (lf 57731273252903) (lf 8456077319)) (node (node (lf 14832378005) (lf 96766418878476) (lf 14832378005) (lf 14832378005)) (lf 7047028805) (lf 132507192074417) (lf 119855827861588)) (node (node (lf 56628540203047) (lf 108861718052886) (lf 56628540203047) (lf 56628540203047)) (lf 62127843434573) (lf 3326229) (lf 119852807913516))) (node (node (node (lf 598033) (lf 1008908577555529786) (lf 598033) (lf 598033)) (node (lf 33538930286613) (lf 8560181067388035842110) (lf 33538930286613) (lf 33538930286613)) (lf 794711) (lf 3285391)) (node (node (lf 10403094675) (lf 1026940568519524438) (lf 10403094675) (lf 10403094675)) (lf 4228309039) (lf 909387) (lf 98964972666932)) (node (node (lf 2214780943) (lf 84671925010446) (lf 2214780943) (lf 2214780943)) (lf 6107553867) (lf 8389566549) (lf 9060728918)) (node (node (lf 7046897705) (lf 8117360113933724549152) (lf 7046897705) (lf 7046897705)) (lf 8855378520966094717072) (lf 3391797) (lf 1135039055815114796))) (node (node (node (lf 1384601) (lf 112155958083660) (lf 1384601) (lf 1384601)) (lf 1515577) (lf 6510288977) (lf 3441021)) (node (node (lf 2214797335) (lf 1026940568653824090) (lf 2214797335) (lf 2214797335)) (lf 1441185969645944864) (lf 7584194605) (lf 125353251864630)) (node (node (lf 1318945) (lf 127552879132686) (lf 1318945) (lf 1318945)) (lf 100344827939109294114947140) (lf 14020088513050675216444) (lf 125353252077668)) (node (node (lf 11745452195) (lf 91270471270436) (lf 11745452195) (lf 11745452195)) (lf 48934106488855) (lf 3473729) (lf 918833288486420532)))) (node (node (node (node (lf 1204359) (lf 1008908577555300406) (lf 1204359) (lf 1204359)) (node (lf 105015240155279) (lf 104464745218086) (lf 105015240155279) (lf 105015240155279)) (lf 1810525) (lf 3473749)) (node (node (lf 9887797121270128132100) (lf 1135019264740130892) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 4094124077) (lf 107598678076773038304280644) (lf 119855693643820)) (node (node (lf 10805797013) (lf 78074720927756) (lf 10805797013) (lf 10805797013)) (lf 98531217821735768226848774) (lf 7449927727) (lf 981896877879017548)) (node (node (lf 88255274414891845003001860) (lf 8117288050842128351254) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 114912858300559) (lf 3260681) (lf 102260353220652))) (node (node (node (lf 1351813) (lf 1135030259721961526) (lf 1351813) (lf 1351813)) (node (lf 131953275027624) (lf 103366441533496) (lf 131953275027624) (lf 131953275027624)) (lf 139103053766861) (lf 3375461)) (node (node (lf 10805715087) (lf 138546787303508) (lf 10805715087) (lf 10805715087)) (lf 4228341807) (lf 57731273498697) (lf 918829990421299246)) (node (node (lf 12684796045) (lf 114358605185036) (lf 12684796045) (lf 12684796045)) (lf 13490512069) (lf 132507057660081) (lf 8926314580)) (node (node (lf 92370185240710) (lf 120956346138646) (lf 92370185240710) (lf 92370185240710)) (lf 101553901350691461298454544) (lf 3195173) (lf 123151745466412))) (node (node (node (lf 1106053) (lf 102263037804602) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337364) (lf 114362363281476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 745559) (lf 3482023)) (node (node (lf 46732801155093) (lf 119855223881814) (lf 46732801155093) (lf 46732801155093)) (lf 1564858) (lf 109412288176133264657432618) (lf 98964972814388)) (node (node (lf 270351) (lf 90169483231246) (lf 270351) (lf 270351)) (lf 14698520779) (lf 7852433461) (lf 119855693742170)) (node (node (lf 15637749927) (lf 103364830920736) (lf 15637749927) (lf 15637749927)) (lf 6107603027) (lf 3408183) (lf 837765193974366254))) (node (node (node (lf 1006739467) (lf 112158642438220) (lf 1006739467) (lf 1006739467)) (lf 12416622745) (lf 53332287299617) (lf 3383707)) (node (node (lf 5972893717) (lf 119855223980122) (lf 5972893717) (lf 5972893717)) (lf 97322144410151951708749891) (lf 8389501005) (lf 8926511158)) (node (node (lf 15100813465) (lf 6789140490831622602772) (lf 15100813465) (lf 15100813465)) (lf 130306155323589) (lf 16980476124) (lf 138547391594598)) (node (node (lf 26941055131661) (lf 7674638258362913259556) (lf 26941055131661) (lf 26941055131661)) (lf 103971162662587912732344344) (lf 3490115) (lf 1026919677798547508)))) (node (node (node (node (lf 1597579) (lf 113255335444534) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 7231970450385677025328) (lf 105015105872015) (lf 105015105872015)) (lf 51133398294605) (lf 3211609)) (node (node (lf 5301985295) (lf 1008919572671807566) (lf 5301985295) (lf 5301985295)) (lf 68723570860077) (lf 128108474179749) (lf 8926314540)) (node (node (lf 10403094669) (lf 82472767504396) (lf 10403094669) (lf 10403094669)) (lf 113263121064070) (lf 16175194287) (lf 112158642372613)) (node (node (lf 125906229436579) (lf 7010609507207108591638) (lf 125906229436579) (lf 125906229436579)) (lf 113813078204559) (lf 3260685) (lf 102263037575212))) (node (node (node (lf 319495) (lf 138546921832502) (lf 319495) (lf 319495)) (node (lf 131953274978448) (lf 104466221613116) (lf 131953274978448) (lf 131953274978448)) (lf 15101305037) (lf 3506533)) (node (node (lf 14026940557) (lf 1135026961187029076) (lf 14026940557) (lf 14026940557)) (lf 516151) (lf 132506789388457) (lf 1026916381478387758)) (node (node (lf 990895282853200020) (lf 81373390077966) (lf 990895282853200020) (lf 990895282853200020)) (lf 14027399365) (lf 1085498367919390896) (lf 8456404997)) (node (node (lf 3288670247) (lf 96767358402586) (lf 3288670247) (lf 3288670247)) (lf 132505178595529) (lf 3162407) (lf 8456421420))) (node (node (node (lf 1646727) (lf 9298167921729048674362) (lf 1646727) (lf 1646727)) (node (lf 103366442524820) (lf 120959567364166) (lf 103366442524820) (lf 103366442524820)) (lf 8523538511) (lf 3539315)) (node (node (lf 810731505810817156) (lf 123153758814294) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228325409) (lf 1958091) (lf 98964502642693)) (node (node (lf 221207) (lf 103363622961166) (lf 221207) (lf 221207)) (lf 14698504387) (lf 15571026104) (lf 1135030260326170720)) (node (node (lf 12416589993) (lf 8117450185926272122912) (lf 12416589993) (lf 12416589993)) (lf 46734814781461) (lf 3391803) (lf 9298167915131978907694))) (node (node (node (lf 9597722763) (lf 1135019264605601868) (lf 9597722763) (lf 9597722763)) (lf 94905178124558541550665754) (lf 123709622460577) (lf 3539327)) (node (node (lf 12416393367) (lf 8855464099248444571744) (lf 12416393367) (lf 12416393367)) (lf 1613893) (lf 16980517101) (lf 102263641767994)) (node (node (lf 2885984291) (lf 103364025614356) (lf 2885984291) (lf 2885984291)) (lf 8707854109071898132676) (lf 139104060407996) (lf 131950321844336)) (node (node (lf 33538393350157) (lf 101166076067876) (lf 33538393350157) (lf 33538393350157)) (lf 15101272265) (lf 3162439) (lf 1008905279020646452))))) (node (node (node (node (node (lf 548875) (lf 981883683269722164) (lf 548875) (lf 548875)) (node (lf 90673421238057828838834188) (lf 104464611000356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 104576584816600607743361050) (lf 3490125)) (node (node (lf 11476787339) (lf 9298140910026889052236) (lf 11476787339) (lf 11476787339)) (lf 104466222637226) (lf 123709555343520) (lf 8925921324)) (node (node (lf 14563942553) (lf 1135030259856408672) (lf 14563942553) (lf 14563942553)) (lf 125907571876035) (lf 1135039063399366860) (lf 1080966174076698682)) (node (node (lf 1351717) (lf 120956211920916) (lf 1351717) (lf 1351717)) (lf 8707854109071898083468) (lf 3416479) (lf 837768490630152236))) (node (node (node (lf 1089541) (lf 8456405046) (lf 1089541) (lf 1089541)) (node (lf 3288719405) (lf 107763951239216) (lf 3288719405) (lf 3288719405)) (lf 68725987057741) (lf 3440987)) (node (node (lf 1140973581) (lf 9298140911126400680014) (lf 1140973581) (lf 1140973581)) (lf 12685107381) (lf 127558718357668) (lf 138547525812268)) (node (node (lf 14832607387) (lf 7010501415318493364236) (lf 14832607387) (lf 14832607387)) (lf 7047028807) (lf 13577312605488510992432) (lf 113258758389838)) (node (node (lf 1026919682161262724) (lf 104463671476246) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1071971074416623758) (lf 3227925) (lf 981897974504865836))) (node (node (node (lf 1630343) (lf 1135009369000935482) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 120958896275516) (lf 3959873587) (lf 3959873587)) (lf 8523620443) (lf 3359083)) (node (node (lf 1812111379) (lf 131949851967572) (lf 1812111379) (lf 1812111379)) (lf 69823216705591) (lf 1007725) (lf 98964972421172)) (node (node (lf 2214813711) (lf 82472901722126) (lf 2214813711) (lf 2214813711)) (lf 15638143177) (lf 679987) (lf 138547525812310)) (node (node (lf 7046766629) (lf 7010501426313609642016) (lf 7046766629) (lf 7046766629)) (lf 132506252353737) (lf 3440943) (lf 1135030259721961516))) (node (node (node (lf 1253521) (lf 1135009369135480890) (lf 1253521) (lf 1253521)) (lf 11437260579666835947558) (lf 6510321753) (lf 3375485)) (node (node (lf 10201784454) (lf 8855446081551400173658) (lf 10201784454) (lf 10201784454)) (lf 3825606689) (lf 7584194661) (lf 113258623778870)) (node (node (lf 188431) (lf 114358739402766) (lf 188431) (lf 188431)) (lf 44535388872717) (lf 2072701) (lf 125353251881060)) (node (node (lf 3020251171) (lf 118757993938976) (lf 3020251171) (lf 3020251171)) (lf 102762974726246480931749908) (lf 3350935) (lf 9297996781644673400884)))) (node (node (node (node (lf 1335429) (lf 1135006070600597556) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 101166210285606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 120960977551514) (lf 3342673)) (node (node (lf 1155085) (lf 1026932873683042380) (lf 1155085) (lf 1155085)) (lf 104466155389082) (lf 811075) (lf 113258623778860)) (node (node (lf 14698111123) (lf 138546921832550) (lf 14698111123) (lf 14698111123)) (lf 1026932878649892996) (lf 7584211023) (lf 102263507894330)) (node (node (lf 55528894341157) (lf 8117261029244364079126) (lf 55528894341157) (lf 55528894341157)) (lf 5436465167) (lf 3178761) (lf 8456159276))) (node (node (node (lf 565253) (lf 8456421430) (lf 565253) (lf 565253)) (node (lf 132503030849705) (lf 118759067680816) (lf 132503030849705) (lf 132503030849705)) (lf 123709890977997) (lf 3342685)) (node (node (lf 5435957261) (lf 119852807929940) (lf 5435957261) (lf 5435957261)) (lf 138551150198964) (lf 13208364209916567371814) (lf 810743599364210734)) (node (node (lf 12684894349) (lf 103363488743436) (lf 12684894349) (lf 12684894349)) (lf 5973352521) (lf 132507191877809) (lf 123154228576340)) (node (node (lf 88858040197222780681601030) (lf 8117504223624242528278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 62127843434569) (lf 3162391) (lf 138546787287084))) (node (node (node (lf 598041) (lf 102261427191866) (lf 598041) (lf 598041)) (node (lf 31339638464533) (lf 8117504245614475083838) (lf 31339638464533) (lf 31339638464533)) (lf 794703) (lf 3375473)) (node (node (lf 10403111059) (lf 119853613269078) (lf 10403111059) (lf 10403111059)) (lf 69823216672815) (lf 909355) (lf 981883683739484212)) (node (node (lf 4228128791) (lf 7010483402019495477262) (lf 4228128791) (lf 4228128791)) (lf 6107521035) (lf 8389566517) (lf 1008926172358901850)) (node (node (lf 11342766245) (lf 96767761055776) (lf 11342766245) (lf 11342766245)) (lf 8855446076609906933904) (lf 3424565) (lf 131949851967532))) (node (node (node (lf 1646745) (lf 981896874993287244) (lf 1646745) (lf 1646745)) (lf 3825655861) (lf 6510288929) (lf 3473789)) (node (node (lf 3825410071) (lf 1026940570264436826) (lf 3825410071) (lf 3825410071)) (lf 1441184869865881632) (lf 8389501029) (lf 8926314550)) (node (node (lf 270361) (lf 7010438369321756573716) (lf 270361) (lf 270361)) (lf 100344827939107644646129676) (lf 14020088513050138345532) (lf 125353386295396)) (node (node (lf 12550791339) (lf 6936768495413189017636) (lf 12550791339) (lf 12550791339)) (lf 5839052823) (lf 3522881) (lf 927840484922605620)))) (node (node (node (node (lf 1335431) (lf 102263037575222) (lf 1335431) (lf 1335431)) (node (lf 131404458762415) (lf 107763280150566) (lf 131404458762415) (lf 131404458762415)) (lf 53332555817045) (lf 3490133)) (node (node (lf 9887797121270329483268) (lf 1135020364117213262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8389107771) (lf 107598678076773038304280612) (lf 123154228576300)) (node (node (lf 10805797005) (lf 7231799293808627335180) (lf 10805797005) (lf 10805797005)) (lf 927851487757353094) (lf 8523735119) (lf 1026932874152804428)) (node (node (lf 88255274414894044026257412) (lf 87970996813846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 131405666967751) (lf 3326217) (lf 981886979388424236))) (node (node (node (lf 1613957) (lf 123153758814262) (lf 1613957) (lf 1613957)) (node (lf 1080961229026295952) (lf 104465953177656) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832853197) (lf 3391845)) (node (node (lf 11879456911) (lf 8456421460) (lf 11879456911) (lf 11879456911)) (lf 516155) (lf 108807456308923179341512744) (lf 95666437783598)) (node (node (lf 14832607381) (lf 120955675049996) (lf 14832607381) (lf 14832607381)) (lf 14027399367) (lf 132506789224625) (lf 131950321729620)) (node (node (lf 95668787273862) (lf 7010483408616565243930) (lf 95668787273862) (lf 95668787273862)) (lf 123709085573325) (lf 3227941) (lf 125351037157420))) (node (node (node (lf 1187975) (lf 8412697184591615311930) (lf 1187975) (lf 1187975)) (node (lf 93091568025196665124454420) (lf 120959433146436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8523571279) (lf 3359091)) (node (node (lf 10182836929063844724740) (lf 123152148201558) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12819316910) (lf 1958125) (lf 1080962875541815348)) (node (node (lf 516129) (lf 91268994875406) (lf 516129) (lf 516129)) (lf 13893198019) (lf 1908921) (lf 1135026961925505114)) (node (node (lf 11879653541) (lf 7231979448788838760480) (lf 11879653541) (lf 11879653541)) (lf 6107619411) (lf 3424567) (lf 837765196658720814))) (node (node (node (lf 1812045835) (lf 981896874993303628) (lf 1812045835) (lf 1812045835)) (lf 101716906541208) (lf 123709890961617) (lf 3408255)) (node (node (lf 5973155865) (lf 9298239996915272777818) (lf 5973155865) (lf 5973155865)) (lf 13356277955) (lf 8389500973) (lf 918836587625283642)) (node (node (lf 15100813457) (lf 6936768486617095995412) (lf 15100813457) (lf 15100813457)) (lf 114912724033677) (lf 16980476092) (lf 138547525812326)) (node (node (lf 24741897609229) (lf 8560081973902582349860) (lf 24741897609229) (lf 24741897609229)) (lf 12691760790363645214744) (lf 3227973) (lf 98962892292148)))) (node (node (node (node (lf 1335443) (lf 981897974504865846) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651750) (lf 103365904662576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 68725718605909) (lf 3227993)) (node (node (lf 113811198713999) (lf 1080977167783477326) (lf 113811198713999) (lf 113811198713999)) (lf 4094074925) (lf 130307497435301) (lf 9060532268)) (node (node (lf 12684845205) (lf 7231844329804901122060) (lf 12684845205) (lf 12684845205)) (lf 1646665) (lf 16040714415) (lf 112159112544332)) (node (node (lf 125906229469349) (lf 103364159832086) (lf 125906229469349) (lf 125906229469349)) (lf 1071971074416656582) (lf 3293453) (lf 112155958018092))) (node (node (node (lf 581639) (lf 918836584336949306) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 107764756545596) (lf 3691421747) (lf 3691421747)) (lf 16980386013) (lf 3539301)) (node (node (lf 11879587985) (lf 119855223881812) (lf 11879587985) (lf 11879587985)) (lf 8523341879) (lf 16175145161) (lf 95666437931054)) (node (node (lf 990895282853200012) (lf 5682272792713718054926) (lf 990895282853200012) (lf 990895282853200012)) (lf 14564270277) (lf 1085498367650955440) (lf 8926511188)) (node (node (lf 3825541159) (lf 7010609509406131847194) (lf 3825541159) (lf 3825541159)) (lf 132506252353743) (lf 3375405) (lf 1080983764853276716))) (node (node (node (lf 1187973) (lf 1008908579568877626) (lf 1187973) (lf 1187973)) (node (lf 101167217803412) (lf 118761215164496) (lf 101167217803412) (lf 101167217803412)) (lf 712783) (lf 3252619)) (node (node (lf 3691175955) (lf 125352782102614) (lf 3691175955) (lf 3691175955)) (lf 4228259873) (lf 1958059) (lf 98964973010996)) (node (node (lf 4228079631) (lf 7231979438893234110478) (lf 4228079631) (lf 4228079631)) (lf 1679437) (lf 1024123) (lf 1135030260460388448)) (node (node (lf 15637815465) (lf 107762877497376) (lf 15637815465) (lf 15637815465)) (lf 51133264076821) (lf 3440955) (lf 1008901982499110958))) (node (node (node (lf 10403029131) (lf 112158642454604) (lf 10403029131) (lf 10403029131)) (lf 94905178124558541550600218) (lf 123709823844560) (lf 95666437472300)) (node (node (lf 14563877015) (lf 1026943868799320160) (lf 14563877015) (lf 14563877015)) (lf 55531042054213) (lf 16175177933) (lf 102263641784378)) (node (node (lf 11208532131) (lf 8560145015501272629268) (lf 11208532131) (lf 11208532131)) (lf 8117504253868195217548) (lf 1720444884832075838) (lf 138547391611004)) (node (node (lf 33538124849165) (lf 8117414159328276348964) (lf 33538124849165) (lf 33538124849165)) (lf 15101272217) (lf 3211591) (lf 98964502921268))))))
set_option maxRecDepth 524288 in
private def p16432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac44e3800d00c2015407280350eb21bd4355874904de063c0708998938f1db4582869a8eb3153c27782a10c8200d434e87591611249e0198035140225f41278a348eb309bc0c789fc8ce719cc16280350d561d640c789270ec2190c38f84211415190e01880370c85249e0b989c88ce713bc150854f006a19cc3208a07031e1a72339c031006a00dc355818f138e249c5018a0502e60dac3b0871f0c870f141c3457f85220a8c5868682801f027401b84a1141e27ac3218055001e018c57b81b105a628542bf86bd0d661afc277854b052e19022bfc57f052e1c140d686e28aff14642af8a13035a15fc3b3867309de2b023aec51b0a75190e4f580370942190c15f82c30d61190e02a8063001e06c432186bd0d7e1abc277854b161a0a4432046438abe00cc01a86430daa2c3412f829104da29b434e46438a322abc33d86550c861d74586829115c91d7636986c7035a1d72586c033006a0982572caaf0cf619543218519142606b43ae8a11054e1b4a509c6ed0a962c224f5cacd006e128402a8063001e06c401a80370dea1b143b6877905a61c3c15d848b0a2a06b450989eb052e07ac2498ac915ca12ba580c033006a2c043634acd806600d458086de941f027401b84a1159a0184124806304ee0154031800f0362153c1508a0f0d7a1ac435f84ef16170afc3204a0f8542153c2af82c3161209bc5368a0f035a1a72584c6ed0dde13bc320456d8abe15b253bc1eb14ed2b3601b84a1159a1db2583c4f70c812c1627b8aff8c821d9a57dc51b077e14f2566c05f00c608cc01a86c50d56089c0c789f8953315ac54c8acc95ef0b0c15c86b2957f2afc2ed47458ce2162c17446418abe19042b541ab8356087a2e3c18f0b8d027601b84a10ed602743528745096200d457d86f315fe1b645828af70e160acc5034b05806e12843b5874509621a9457d86f315fe1b6416a8b03806600d4580c2a704c12bfe279848b0aa60a7c11f826f092e2bf6129863b8c7619542e84afb8e8a00dc250876b0d4a063c36c8033006a155c12f4af783de0a9c1434a8583d20a5456445c78aa6122c279822703ca0a7c24b820304cf18e433085c0836708fc1378266813b171c04e81b28e4b137c29e409d8d8600dc250876b00621ce4180871b013a1c941c045c78d862bdc3a28775096200dc250876b09161bcc2e382270d4902761a8809c942f2a142a441b380c6015400781b30d861dd401b8a1715f306b437947258772027604e87248b8f14540d685c7041d2bde161877e95eb084c10a828e9103014c440809695e7146c1df853895e3017c031823294130c0450447458e8a1dfa4f6ca810bd11d762458035006e27b42578493142d1d163a287250a3614e41df84510eb91d1622e8744894312e42504adf8caa18ea2c9c65f0b26014a56cc3b515b2014a2dac0530b6a0642474c6390cc219b22d7c6630b5d23061ff80729173041456f46598cd619642a445958b2a014a332c61d0b4b19942d2488b80a60244440c5990b2121c620d887090e722e4214888090e3108420f8870883323a420c888b083a230220cc417083221ca474c8e9110e108c45e4aef86360ea2576c3ff15d70f240394ae984d219e42ebc6610bad2b9e2a9865b8cc2196c2a445cd8cd61732572cacf0bc12b8e30485998cca1662570c10715bf02fc0394add818201ca3a9c7530ea201ca2dac5b50b212b6e2ee85d48b2b165406c864d0b512b6656c85928c3f187c56cc65f0c1516de32f85b68edf1db43b7807294d729ac1744109821201ca56bc1e9053a09fa316c5e50be218b256aca6515a702fc0bc4ad18be21792567c6550c852a7e2b282c7153d0836113820c959b19cc5514acb9502199a564c56505662a7a2a3c565056e0434537827d09a6151a537c2b714dd2b1e05b80a2958b0ee41d14ac3868201ca334c66905192a5e54b80528cd31384208458d8b1a16fa325c4ff0a71135632584d48b0f161c3344ac18a962afe2c686670ad52af60f784e28c4b19d43124abb8abe13dc15182270ade2ae61768ab78cd219ac2f540e9819e03a211cc1df046508d611c806904692ad627a8ab0956714642b082cf0afd2ac62b085690c831904557c5610a2615fa2b9c4f50a9a15ca323c58d0c8e1352315c4d50cce19d432345898b1218aa556c4ed0ce616343278aab845a149a302c6550c092aa6334866b0ca12a9e534864e954b1434551c5610afd2a8611685288c832a6433945c7895e171c33086408c93192426a4a9f848e09ea54ec0ff01c92a6e3128a998cea199a2e4c6550b912a5e3268594952b00cc080807280470cec011400782fe068a000c00700020f8c1814023808a008a549c35509c5008e0da802306352a46023833b00e516d633285b4951b073c5464a8f820a05e2546c04502fe06d22fec6630bf9151e2a3840695170d140394a898cce16342ed865704f613442a44a87898a13242a4827b150b196c33085de9507019c2004a818cea176a53ac48b0aa613cc53a4a7f84de0baa2f7c62507aa0c042c6861107c9162e2c585ee94fb0d642054a7b8a9e13dc152856a94f319dc2eec66b0bb929de120827a94eb063c24c4a738ac214640f28a718afe135433b86498cd61922537c563021a09fa536c2270a320b0c174857f14d717a4534c6750ce5299e27b82a30add2996033806d0479) (ReplayFast.packedGroup 6 0x181c31e4b6186820c3a5afc50d057229c25aec22d05d106c60f4827a82ff05fc0d8462f8c5e19423f3c1070bdb03040bc449b8a9e0a6c04e4387870e13641bf41f183e20a32181c32105e603642f6830286eb126c1ba830a8a63041405a87e68a570d141e883a78a6214ac27143a187420e9a5adc07100da10025a2c10702f117ee26b84dd070517b62fd85ac8b7713a42a782a1013916ae17785270c4617b22cfc01900e501460598b44809f013c0268051032216ec2d5859f0007035c001809096b316ec2cf4b578b6e166c0484b55893a0c325a9c37306112d462d280d8969f16ec2d54b4d80fa02cc0514b4b94d22a8a538c56514e215162a28b49954629e653c827a968f08fc137825295871534212856c8fcf00dc561478b8fce0a543c5479b853e0a4c3cd4b4580fa026a5a1c09f05ad2d063cc82a310b92cfe4748494967b0f7c06c43d787ae0f4c45f4b3b89ee153404e4657866a195a59cc17b0321214e10a80b704651eee42982950f751e1e151829705421e1a59bc03700620e0259ac4f70add2cce07d80e6966302d405245b181ae16942d8494f82b2253a590c2bd16412cbe11f8b1a964b13c4592427d84820a4c13e4b2d86960dba590c0e104d12aee1608aba84d309bc11f826894cf07bc5908a669657063c2a98496965315342b64b27831e094a592c30109312c8e1538b05054e0a2253fc2a114fd2c86093828e963b153c27b8b1c963f06b41054b1d854a15c258dc48d0cb507ce0f9828a963307a414e8ac8962f03fc0734b158ba61522589c1d3036d2c4603383d0961f03ec0724b0b822619a213fc29503d209fa584c51f09c52c1e14182d4959b0adc5664b05851a07bc16c4aef8cee161c2b44aed89de152c2b4467586aa19d2572c4f70546027256bc5550cb52b3604e8acb04f92b1e18083e506da28163028614887710ec5024ac1828a269a55fc43f0ae92a7621f847e953314042ba4085810a0282543c0cf14f703f40724a77854e0a32536c1dd04ed299e0f782868cbf13c432f4a13953615c2507c0e30b5e1612505c2ab140f10fc2bc4a058a0a15d2501c085014527f620584d90ae927ae1db8351073d272624a89c787ca185c31e48c189ea15a2335c3590cd522e622085050af5220628284410ae919d6217840a8cd710cc205466392a6053c4a34661819e039232fc3010929197605b80a4874313741d0465785ee0c6a32ac0291101022602080888ca7004c460464d878e2bb2263c4c7150d19162b08a6c872712341c946398aca29da31bc1dd117118ce2b28ad68c63157c533427f8aca09fa24ac48b0929035e01580d6832f00b40cb4193805a064a0cac02d032906460168190860700bc1814305805e0c1204ac029012902460148090812700a404940978052025a071c03b01c506be01e81ae81b700ac06d4199805a066206cc02b01b10c4e01f8312862b00fc18a462f8cd618da2cbc6750b2d164633a85908013193400445f98c9a17e22dcc64d0b711676326859c8c1b193432246018c9a18322c1c65f0b0517de32f85f68b4f197c2d345f18cbe18022e9c5f10ba517162f885c485eb18cc17a46178c66185a303c6330c0d135632a84d48c47195432945cf8cc2173a309c6610c25183e33086388bcf179c31745fb8bce17ea2fac5e70c4517ce2f3860e8b7718c42dd45818cc616022dec6630b79152632e85488b2f195c2a442f58bea0bd22c8c5f305e9014e2cb80528b1f164402945858b1e014a004c5850011160e2c1800884f7159413d427d8aca09f2140c565050115a62af85688ae3157c2b8456f8abe15ba203c563080d125e24584968933122c24c42fb808e0bea494c043153920b60208ac68bcb0ee42f245db89fe176a321c4ff0c8503a602180e8800f073c003402383aa008a0d8c045036106d602281b48637011c18d4317808e0c5a18ec047063906de02281b6834700d40d140e78086039a052c0410149028602080a081470104051409b8062026a06ec03301b9039602180e4834300d40d041a9806a06a20d3c035034d0c2e01b830a861300dc184430d806e0c32187c037061d1f8e2af8a7a8633010418c41a5806a0692250c4fb094107e60fe81f9125116062c080088f9b20b4230883a81130284043808909c51e163e68229045a1e123e6c7e3044e1f32257c9d5146a0b9c50f407f828604f403f809a8727144c257431981720e544e342fb87260bec18c49c78112028a450c46308c22282493c4f3031e080a460c01d06b62bba3acc4890e0b0ff446045e58a360d441d241a580b6005c0d245db8a360ee429e42c98a960b2428c858d8abe2a622bfc58d0bb515ae2a584ef013b157c2b5400f813a00dc250800f0eb215fc38287030d3607a415c86ed153e17942f8867d155e1d9a382c09d0afe003c01b84a10e0a0afc15c86e28e0b1d642af84ef0a9615ac33386750bb619043ac8a130d3a2a14382457f813a003c2bf475985460a5c344457f8abe00dc250870f0eda1aac37a829709de152c55f8a84801f2c0c04e800f159a15fc01b84a10da619ce277854b0daa2c2c363400f813a0a84124806100c6003c1578277124d170e32a85c2801f0274150854f0492003c01b84a100c2018c0f782770eb20a1c14781130232049c339876d0dda1a6c3b382bf160d266615f86868eb30a842a780370942)) (q (ReplayFast.packedGroup 6 0x309e5a48b3896d713b4550489d8a322a8a2cfc11316991526230889c89a314342cf448f891e152432d8ad10cf22daa247c4d1091d2296613846308b62292613c8eb08b222aa612c95d02aa275255ec51d1579308e5228a3f07c225f2610c4f70546163260fc5e50bb5307614b82950f8d306e2828c1a8cd30a9c3344c1b88823066155857a972f25740b3899e898f0f4c2634b3780ca00dc018805f172e2cda5f0c4ff07722f821c0c3b906a20e025ebc22917ad305e19f830e97cb00dc01a84a8804b00945f24c15878a13fc2178c1386aa0e0a608c11303de29da102c4f715ca089c0f282050cdd303e3368ae4981b147416c4c0b8b4e182a544c429083e2222263c2970abe0acc12384c71512027258dc54d0abe0f4c58d4ae386622b8a604c83305761f6a5e7c41f179d2b8e0578ae301251ea628f83a4841f1ef422f87a8807300f401c820e980f0a8c3e14c0595962b922a3c2970a9a107c2b686671502189414b854698070274600cbef0ccd151e20f854695c72b8c1d94bff857a2d765728ab716b92ff6089840c97f7031c06b4bf9805600bc1f34bf782960bb25aec2a316b92fd60a582ea94df07a45374bf3856e09ea5f8c10b081f0d64207462d856e04345ec862d04f918be2a884eb0c5e197a50bc565048e285c542452386021544245834b083a13ac56f860509aa197c291836c96c72d8c5964bef8c4a2a042a34b2d883a2cb2102c5c304092fb606680dc97d70cfc1844bd9883a2f625f4c0f517592f9e11682ec86c30d842944be58952128c1a0830897c70edc5f0c35107052a4e27f8a928933107424c4bdf8176026a5eec1dd046525464a881671329250e0a8815512852f6e0f7828a89331544180849917b30f541a584068c5f18bc2934b658b2e18d224ccb6509312f5e2888526833b050c05d807e804b067401242f985f20c22582cb0505112f5602985f307652f4e08180dc96e3139c2598b710c5e2caa5e8c3ab070d2f3e1ea8406905b030c11e421f843e20b41114bcd89da081232cc56307aa19625e5c541051d2f2615f8aa49023204415c82b3104d204642482bf10212b262588526899f29a45408aa3099e2b2224bc4ef0a96125a5e3c433178d132e28884ca978f0d74087840c86bb0d742054bc58a360e925e1c29309ce2ddc2bf81b09777143414f822d10e12e9e14f822703ca249a5c6c29703d615ac5658ac896ef063c0f48b6896730a5c04e866715020ae456484cf0b192bbe2198b0a8b8b17143384aeb8aba11f429f4adb878e2baa0d8c241053206c2554c4e915dd167e274858c8b2300dc2cf454581ea2e9a04ac1bb01290fee19283fa8a6313a455444cb89d22eea247c4cb0a8903de19980f686170cf4185437580862b6a19dc1bb171903c607880d883c307842984337891e164217ac48f05e90c5e1a2837481f30cec18b40cb81f2032a0dac1d50369073e0dd8b388167075c0d1407d816601f20bfc1cf02fd008601c802085f70cdc17d4007806a001a54fc2c716ee2a7a577caef1545199607a8664969b0d5421b840e9693130c2648b4882130774084407d80fa2d3428f80a080d701c403582330a3a08f25e0c4d90749167e1e283c90b3e0c2259ec0c701ea2cf21fdc3e908da0fe207bc0f707f52ec605b808495170064186430b806e02f41bb807300320c2a1cbc0bd176102360ef8a8a8117023404584e2862f0e5c18b4bbf89fe138a56ec4f5069610841b64adb81f62b72135c24704d62b6c13d45e589fe0d442f28bbd843202dc0444aa9845a2b945548528977708a42934bb99772228c22c88d49773117c22a88a88afb1234285864686ff14042be41d386fe0e0c28181d2976f02d45014bb586122e8c17c839e976716645cf4bb186ee026a034c06d00d205e25d7c33707320c5a5d6ca970c420fe25d4c0b917512eae1af830897530e640514ba787ee2d4430e4ba586820c325d1c2f7066a0c225d0c0af06ce024a5cfc07701252e760f0807296b3041c05a817881cb13641d440cb81960392548c1db1521004e005801300e5020e1b580928103020404184e296ab0d045aa4b4b80d201c404d801d06111656015859495e70a4c15a863890e70ae45a54871857e09bc5358aa2883321c420c486f89f62bca20cc41910e61094213886e90e321c420c4219842608642714095812a2d6459c466581b219941fa4b9b819e24a2541c06b15052e660dd817b03292e5e1e783cb172b13fc1c24a8b81862a2a5a9c33d16a52e4e41b82b310bd205615f881497230d9c0578096971f093407980d6971b094459c4b8b815616d603b80908b4b05ec2da40038b26163c2cd85a50005172e54085ca939313c418089c897130cf4185489d88c62272087c111021e0092010c03b0042251a0e9c2f70619008601f896503a603fc19c80e500420c6a5c3c3590749074e01e8957007e259401181d301fa15720e9c0e50046007c2ae81d3036919a608984370cd12e1605a8084970714d429784e297030d54217840e8a83138420944958602125229fc54109ae14fa5bfc4ff078a14e25becae515522aaa5bdc0fd01cd2de62c3809c96ef2b4433e8aa296eb0d641cf4b73857e2a8a5b8c4b30a162aaa5b7c1d704652db6070899c96d72a8c267827a96d308b41014aab89da2aaa5b3cb47047e2c525b2cadf0c51125624a836d16c7) (ReplayFast.packedGroup 6 0xe1c39b83ab0d22143429848c18ad60a44277854b006600c4460872b0282044c59c86fa95db1cfc2ba84fd0d221cdc6268bbb0d992b9e39a872f082a2bb421f87388e5f1cbc39f47358cce29a439f86e916e61cfc2898734941f00c401b8355086e2e52252c4fb09491b2615f8c3c870b14140188037070910d615586c8870b0d5421a8384932700ec5074497831e125a4a7c48b15cd1d860ae89408e9326dc4a789928e7f1d24220c7610e7e1aac623876d0dbe017c01a8063031e11043be8a7d847a08b44fc4441988e1db401a803709fa15d42208a090e3d1de60f78b7e8e931cfc3b086df0aaa1dfc2af86ab054a1de43b6848b031e1d241e98b670de91de636f86ab0aaa00d401b84a1094e1df42588a7d0ef11d8602f806300ca32943bf8c710d56313461984410ec213f438f877d047a0f4411683b11455329637a873f0a9a1aac5428b030e1d328e1548b0c99431c0c623870a993f1bb462386f2993b13bc27b869a939315444e446cf8dbe1b4422386ce9937140c5f24c3996560a6461c4c99860229d2397c4510e5d325e2748ab08e4711842318722992b118422d874299270b1415b87d6892b13c424a4c9185e60c4a647c323152d32361938a96810b02dc0424bb39766163a2cac0c70b29322e290823c8c3f0cbc1d9861f07e9322659182d4859313cc14e82c8990f16740484c8581f605e2641c4ef0a961902640c0fb0cc131fe03a8090810b08540424c7d800a024263dc1ff039d06be0df8263035d2eb602d81a280e301bc038827694bb0fb45d64909921229744064c35965630d40d847e985420a5c3f44c798fa20a544334bdd8bfa0c4a3f3c47d0fcd2f06212842710e9126e3f1849b0f391d163a2856a85df05cc1774b1b95ca17145d3425384820a6c1294ac587621f2253ec50b16f929760c787ce8f2b02fc5ee4791858608a4511447593d2298c23a8a608e23135c5e046ff844e08b4360434186822ed237ec2970add1be637e86f90f211bf637e8a7d0f2d1bf622d879c8df3117c3ca46f7897e130403940e58dee2b14380804700821bfc07286f908ba1c42072c3a108ee15d426b80e48def01040238ac50e021bdc37e86f908be1bfa37ec3b707411bde38686f70e22118c56287010082011c37c83a108ee1bf252cc96b136a05344f446fd808e010c37e86ff085229744da439192ce0e4452c4ac588ca2a4602e80590801239e28d804700820d4456248518e02109437e433986720d0c1cf4453806a2a42225c8510896114c473485191b2111c468420d83ca08320d9c2bf036515064288541163630a423088e0963730a44884ab58e6e153438c8ab50ee115064288541163631d6230845111b12c6e42881130a8231d42308463113d15060898541118e2d3453b88930f9e10a43e6880d163a19b4463823f121a2c6c471485190ca11844284c77822631d6219840e97970d441bb82f707452bce0898bca8aff2bcc2bf8ba6959705cc56548c1884223020f9c0a1010a07ca3d4c3510f5131ce2a1809c84d70384135448f87a6123a638c2ad0af12b5e1ea8ad697d302bc5f4462b891613bc315856a98df30b44748b249673152c59c4a7983d20a7415c858d1546150c53c4c6d89d20272635c4fd0aed2ade55b87e295970af453f46338b9e2d1a2d2c0350066097a01ec03d0b4910be14e8633159615aa1bec355085e0df2630cc610cbd31a6513849313f1319e22c88fa9153113c4544c6585a23082631c29705721632630c8e9185922be22d8461115d317e28d839e8473081c05682028177192c5f085db017608e20fbc4d303ed3176576866d0c2619bc30283d506022b7423683e487cf0f54180841d07cd16c606280eb0b612d8e1808b631649316e0858c2a957705cc55d4c3182162a6e5ec8a9b185930ae6158c3098b314cc2714863897214fa0fbc1f706dd213e427846110c5315e25c853898ab0ce418d4c53817e08f25cec345173929761f78a5c8b4b06ec2d24a37945e25ec1f08a2685bf0b7c51b4c518cbe0c045b14c4587e20f846224c0586a20ee41be464b8772146c3254b0983de2c2224bc49711d22bb2542cc05150913561a584d4966f190c59b4b258aa22c92616c54d18590e0627f83808cbf154432f4b2b89e62caa0f0c04103c12dfe155811305192bf62798b2b031e2bf21a9c3c507060e1c2fd8353174a2dfa627c3ab0705310e27b8c42989b0ab45034c4b887e2a62502ca0506dd31261ea83d311a9311e2808be48847108c44a4c4586da0eac2434c278bba07ac13d4c1f887e15ea5efc3b109d614a2292c50d0a49104e1ac841286b701445ef835b07492bee23088d2930713f457d42c7848e0b1c61343d987b60f644c14bd389b2137429d40cd819a2f4a012c4fb0049037628d8c1e802b005406e4c43853a2c645658570988310a461e4b3789fe00dc0188381166d30fe274856881bb016406e4a9583ba2a5254fc1e9153d30f62868aa8987707a414e8c31159609ea61cc267124d172e12081e9031e0a042e58256986f0b2c0d84c35950218d2619c2ad0aed30c614e8b3a985f02d40514c2d885223025c9c2b9172516fe43985be98572b2c319402597ca009258fc1e5044e2c7a614c1130872103260eca8103612276161889c919711844654987930e298c1f08a56968330745a04b0582262c12247c561091d))) (q (q (ReplayFast.packedGroup 6 0x289c49689130c8a071410080a700ea03cc53983630126166c2d385b70b26036c17f8b9885932be43ba42a98022009414f82c30a42003444e867b0cee170c2ee8ba70c72328439a8055855631aa012c025001a31ac3524025801a1a94156868305220044161869d155e19dc2ee863905561a22008c00d03561b0c0128c6b001a06ac36182ad0021009600883d90356003436186c10a1a19fc02a82a9004901565868010804b1ac454f86b2802306ac3578011053e19fa008c1ab001a1b0c62386bd006e004435b8a3f060222e435a40118356003436182ab03561abc00686c3188e1af42a986b304821adc57b848f0d71003600882cf001a0094164868704520152167c54d0a96326c39942c9801a009428682c318410156008800d09d21434018803715660b3c33d8c3d0c4610545e88528804b003428681ab0d6e1ac433f854d18c9004602a82c3001a004458685a5052209b4012854d0dd2111c348402589a20032008c2c9001a00942a7845706aa12a420a801109a112a616480250a9e30f40064457801a108461e4355801a1434395842915510b26006850d0e2615342688aa90522105420f8b0d00221c5202ac00d03561ad435b8c2d0cce29a41628aa4804b0034366854d188100461488033006205040898786801b115c01b84a106aa06ac35b83550d2200341aa85070e660a8c0f2851909520d542b0856b0c5619bc56f820506c629d4366400d89520d7c1aa800b160606ac35b86910e660b2437d400b80aa003400580110049141e2a786cc895312a41aa869089530d54254871319361ccc0d586b70546089c161874504da1692254c4f706aa06ac35b86cd0a32153c15282c30b19115e39b835588ae0d542a681ab0d620b0c28c803709421bb437784ef1906318c1508b010dc5115e378835583560d543608519059e153461086a086ab0d542a681ab0d7e144c15f8c210cfd0d5622b8037156619dc2c38c2d095212841aa85070d950d5601b84a10a9a0d5459b8415193a15a2283c033006a1c5c2b5829104c112a655986790bae1464167850709de12a40d681b28a0f1534150858c895300dc250876688af15340d582bf08b61aec28c8c210d290e4e11f894e870b0c0421488c087031a94623869a83570e040d585310e7e0e142a8854d193e0f641c98ca119461cd42d2826d088d0e4e0d583d90e7e327c15f8a9f099e144c32783930ecd0f661488b0c870b0e041c281ab0e7e2c3414883d916060ab43858a9f0a261dd2223c2bf045a29ac5e443d983560ab4379438583562b9415186670ce2162c1c283d9088e30443714447835616941368a810e7e0ae45fa827e87b31cfc15f8a8505460e1427b8641035630444274385870a0a8c27b873f0dd60afc3208754870b116c39f4381835614c439f8687057e0e04352854d161a0a4426883d90e5d0b1e14b82c687031cfc0d586870a6215842b38c4719461a6c344848b0aa2091c1c084570d422f2433c865b07a61a4a1c0c5070e7e111c21f8696835714c439f81ab091615441c2838109521a0c3528687057e08fc21c86950cb219dc557869c8a0f10e434a44a983560e1439f868305421a1c15f83d999061a721c0c3850a6206ac0308033006e018c1ec84a907021a0c1808c6f085226041278277147112a60d5838507b212a435084b30d3912a627785310aa21cfc6308683054202743378623070200c401b868d0d420e1c1d58524870300c401b868d0702190c59b868f0d2e0d54222869487b30e14341838508ae1a841c2853103561544245873f0ac20184019803700c609dc34382bf047e09bc55286790cb60f6451d44578d4a0f7627e8574870b06ac1c2829f0952063c298855109161cfc030806304ee0f7428384570dc9141e2988035006e282222bc031006e0e0450786e708ae1baa1eec5310e7e15840198035006e0f72254c385053e06ac0c784a90a621544245873f0ac201840198035006e018c13b86f107bb09bc5b3897507ba27ea254c05f006a018c2908a7c870b06ac02f806309521b64283823d0dae08b433986cb070a10ec36746738a6200dc2bbc301144d141e25486d909fa15dc148873f0d8e1b542898a9f086912a60d5873f054619ca0d5c5310e7e00d401b81ab0da6311c25084a70db21b5c25886830a9a14345be41ab83561a6c29885550e7e00d401b8c470952140c397868d0d3a1a942148999192d06ae39f81ab0a0e311c39a8bbb0de5141e39f85070ca2177461b81ab0ed61c0c38c8a0b0eb51c660d5876b0e7e141c32885dd186e1c0c38c87790ea11c66223873e8a0f06ac1c9876b0a0e1cfc030805f00c601942ba84390ea6111c21f875a8a0f139427e85050e2e1cfc02f8031006e018c11e87690a1a08b42948a2706ce24b21c9c73f006a00dc62384a70e6a12c447441ab806a00dc3f1866f159e188c39c83930952140c2b385310e7e00d401b85070356129c21484b111d21c6239cc03709420e4e39c86ec8357136c26b85670e7e017c01a803700c608f428384a7096223a455a8771056206ac1c948e98a1a2aaa460cb1d11d229d239cc2a30e7e0afc27b854f15fd1cd601b876b09421dea397c0370d36128435045318a621cfc01a80370dd21ccc2508737094e12c4348850d15562a9c5e445318e7e00c401b87350e5e1ba45738aed0e72152c46087130c86) (ReplayFast.packedGroup 6 0x249c1338b248b7f276c1b589208b5702dc03945a58b4a16ac46e845511d5075602281d500e50f062a885ef17b10eee1e083bb00e5135e26c84d70082011c1d445558aa2155440545ab88b6232a2d3c0330c7629d202fc7f90f62017c42445a588a2113422488d488e311c42378a5e889f113c22688a28a9311442a4421b84360c6427145958a362e1a2bfc57f0f95164660086fc8b1b0efc243457f88c21eda01cc241007115de2598b2a8ac31f3c56287a48a770f541a58301164a14cc31e846d0c0e0db2299c301138e2c92298c43f0f910d8628681e9045a0ae414a8873099629c4327836085e70afc14b824705e62d2433386fc891f1554120848e8a4b01bc588452393620d9c48e4519924a277c1b389e485530f0c118809f055214f2288c4f91541141e120894e89cb00a40568a9689ab02bc5cf44cf83ae096a265c1e90a1a08b42df8bcc8103020404d44a98ac6135213bc1d904ed00be014802f083a0d2c2758a050951132625c886e89530f545fc44a78a9a107c1ea8bf90c2a1814014802f09ea2cb219dc33b04a216e42d480d68017002c37b44a580162f1a0cec00b0339128e0058ada86eb002c1ba410980160422087c00b021d0236005808c80ff002c03f449b80161d6224cc00b0e09124e0058ae088af002c31b444780161932039c00b00e50a1608a8284804f0dac01342df86ce246a142c11905be02fc05a8c0d05b20b541428261151a088216fc11904c2097413a8a8f0236002c0ec855908fe2b6c16f80170942068a220c92f03f628020dbc1b7162607542ae44358cc605940a9899686ef0ddc5a5441b8aa23172167c03f059d0f9e2b18ad6807b00b401e41f7899207da1ecc55107cd0f3e2788c50874713c45b1430585320c121c0c4f10931035e07580d6818f031c5c74363864232421a9c4ff06a50d561538b04865b146c2f243058aa6172a181c4ed16d10bfe2b1852285e70afc26742df878e1642169c00b068e077c57040d7818a035a167c0b1191d0b264da815912d50ad615a841b082e1cea15ac72d084a1d5a154c4d709b20e8a129c3e3018a03ac18142379246278c1b389dc841b245c1b489a880fb0edc4f583a100fa17ea052c0b5151d021e18c80a501460f3c1e580870a3a2efa105c00b173908160148bb283570bcc190830480cb002c046853714c9018e0ff809480bf23141208039053207a4462818f09e612c402f857f0fb2018c2e885c304062ddc11288c709fa147429d4063918a154c030cb47104d017e46284f3119209e43a0849b053207a4120818f0aa613cc337866d0cce2b7c2e185cf150229d4101823904a6095c140832d039203cc2ca40398aa60a640f48c3915fa0b6c61a403783d20a545f94035806a276416d89d0806b0b9c16f403189f612e4251400f949e24c41b38a4a801b153420f8a13179d002e1028031001e00340d58035006e1b143878297056a017c1af86ab044e082c3b6800b094e1df4258851100722df43288543184d017e006806100be018c032871f19361dbc105c031040a003438781ab0d8a2e3437a42059606003a018c031001a1dfa007c00d001e1df4018877f03561b1410285bb0cde188c26584b1006a00dc10584a70ed9082e00681ab0d8a00c43bf85bb0cde170c5d386aa840b003436f400f841a00c410586d90abe06ac357803709421b4c00786d50a9613fc29985150d961a0c0f28227054608143158363144d0836105820d03561abc5788683044e28ca106c20b03561abc01a8037096208343698af10d06089c634420d806a00dc252420b806200343bf8037094200340d5806100be018c03286c50ede1aac2a78b1a8403287c49681ff13f100ce2a98b2680630034220402589fa2afa008c51b077e2dd2006c03104f200441068229058606ac02f8063004a08ec1008c470a32003401a803705a627c451080330c9e08dc34d820b193d08de273849317ad00ce01880110a3221ca018c011041a08a416181ab00be018c012823b040214640068035006e00c46518ca10d120b4c37189f114422acc2498aac806300c4008820d045206ac02f8063004a08ec1008519001a00dc1c086830d1208dc019843b0d2215dc34640338d2e0aac2738033006a00dc4f78977143a093c24981730b5508de02f8033006a019414888b90d1a281c34b83d1076225e412889f4806300441068229040206ac02f8063004a08ec11b8291053e22e450386cb00be00c401a80650da20f441d8892b03fe27d211bc1ab00be018c012823b002208341148a1f04020034154823705563282154c435040108de1068011045206ac02f8063004a08ec01a803718d2171a106c1ab00be018c012823b0402311c0088035006e1da4106870719461b5c35085c70dfe31a2106c0250022146435086f104170a5454f4201840200940d5805f006a018c105823b13f1082e00680250ef608a40084201801a00943bd80110452003410586d904021a92105c1ab00be018c012823b002200343bd879116060b4a100c00d004a1dec00885190ac206ac02f8031006e018c0f284ed031e08dc3b58a27125a244c01c8c9b0ca21c6c1b18648807300d401b8be5094e1394564402786d22892012c00d00220aa4161802503ca1464113889d0cf6172410582c9007208340d58af1006600c40138035006e31ac14889f912f6)) (q (ReplayFast.packedGroup 6 0x105444488bf0f8623bc15183850ae6201c3378b23054e2b7c0908261164914a627b84f50f411446604852914290bce41182f310890816153825c81d310fc219820501d223dc47d86310cf6188c21e88870a1a121c1d585110f8118c61628aaf11e50eee31886770b0e30fc2a683ba8c632f2435d40e981d20814219843d082a18c444288bb09ea15341628ab111e118c6074820508661054318854d187e1b243338a690d7518c620a83bb90462f2433b85870c621eb2074c20501d210cc42d88bf0a9a10544198c430f8503a62198205117e10f44448c2d0cda175c2438433106623545908807054e2c8c09080e904ba055413a827307761af2102c45b087a081422a887e840b10cc21f86b50d8213d41a58a9b185a042c0a5866f0c6e279c30280cb040a25ca360c455116d1afe1198b828d43118c35046bd8172280a35dc831058a2aba35ccbef1091164614b859089b7136c26f853884c3061c13046b78bda1ad6472845511f51a86230889a8bdb116c57d44d18a9a13422a8c3f10bd911d62a984748a77105c29d4525811e1492265c29509950dc61b886a08a77154429d45c7864a171a299c5510a650d0e06286648213030c1a181088d671e1c3cd878a8d63017402b83d08a5b14b462c403f838200fa357c3bf08fd1aae26d87248a7b146c388853c857f0afc5748b728d4b13ec62b4683806223ba2fdc041008e1a0a294c7db11ea06b441942bb91a21ecc3fd8bbb1051089e15d8515163d079611381e504050e0e1e284ff07050d265af8529011e0d2462743878bf60e1c32b89ea8d2b0afc409468d948a0fac4cf423383de08ca26ec4e10309136626c84dd0a7117b6233868c8a4b02a40538952897b14942f644bb83b206820f9cbdb03e511c625d84710d2912ee23889e6830312f425d80728167060405946a1867a0be203dc07700f6245234ec3190a6a14bc5de469b81822a3a108c21105ad1a5e5d4801d175d1a5623689e48a93152446e845f11551a3e5c9881510bd1a36516846f1399108e5e0842311911a262a6854b0a9e1fd22bdc57b112d066e0cd825a883713dc20d457b88ba22d209ec13d0b4915963e4850788c21ed209ec13d0af613642054475891615941208b6514e911ce2b28506884b0adc40b413d8b4a2c2c2128b410d1211cc42f87c9056e04f434744738d122d0409e84610d1a213209ec9d50216051409e80cb133d10962d28b0b08e605cc4f4847505460a5c212879288eb05cc4f3847507e61eea23ac7af052a211a239c473148d02f605e84748d27144c348c4f714f11a3e61588c28d1b0adc23087b5185622c2344c8db08c2241a343c84d08c2217a0ccc5dd0b0e066233fc2750cfd11a634389e908de298a05ec46708d611a44f04081817a020210cc4bf04311a1e233846b13cd11ce522847313a9021e05c80868d07146c1d4468188b622f2117c22f046201ca33fc27300e513ae22488f8883713bc2bf421989722a2c005421786a208643d442118422085c271416b82d205ac4a3415992c2269c0ac89c283f7108420d40ad815a07ea170c4ef05c1113e228844e878310741e042a98a3a0aa21b0c4eb06c1038e07580e2840b0f7c62240ab815608120a3c96b13d2051c4e2467392a2055c0a889a28ba327a40a889b482ab055433945cb914a11442e845bf8582324a15ac2b50e621d7c20f874e85bb0cfc5da4035806a0b7211bc2370b9616fa329c653029605444c74653937205744ca46378c6e26ec0ae89968c6f052c31b4391823e056a04dc0510ca6026a0aac15502a2251a100c201072119ce4cb816712a5022610d80888cc702b40578a2a8cb30d2c006463782a226422e5c36906ca247a24fc94313a90b262e5849f09c50a0e1418434815302a40558914844b0b244e2415b844a18da0a4c1491376265c0ad89d8829305244e1814f132105260a48ac08c9b28c44bd83e3144d0ca6194864d129a05344c8464d828e05144a346498a9a310a03fc28300fd11061ac835108850d5e5418b4482bf077c220415382a6057a0b2c3a507420d5c18d415f8e92057c4a481651311191600e831a8c8701140e880728c7702d464246398cc226f221ac43512c227640a689a68bef02bc0538966816302c42fb45ab926a31fc4b340759722024403a8962888301042d540138026026a0a9c15f0882054c0a7893e8c6f273c50f82e3143118ae202842a8bef02a44b345ef8bee17bc49c44af83ae077412f42e5867a0b921cbc17502ee01ca16eca19139e0b7451142e5817a0e5a170c56b0a962cfa112c225095e0b9417089d08c172a3413041fb83f6025a071c0c501c517de0a6815312dd08a611682290d010e5e0098396807f00fc646420b8172082a0bfc21d02fd17be0a7893a8bcb13fc60245d1889222a2159c85b056620ca220c98d136e05344a5415f8882057c0a4815b128111063a48147028a2512194c32902c21d82194c94902ce262213dc27b065224dc1b2893286530d9c1b48a5684f7295449a836b14c108061c7838b12c907e610081f90881082e19e83d083330a740f484f718e609ea0cbc48308fe020e08280c10415012e06b85a90b3a16e40cc8197009631f2000c365065202bc1d9860b0c1217dc2cc80010105172e0c081a0800700ac0014537818614dc1a283cc800f127400345c787da03142a24267831e) (ReplayFast.packedGroup 6 0x258c1848b55174a0d7c4aa8491006202b2064c0f3008a010c4ab894701de033c06482e3129a047c4ae41a18086251c08a816182ba253209ac129026a254c171895c82a3092400b805b002a24f412780fb8342255207bc015127903ce023896500860fbc4a340ad808a255c0bd8043128e015c02d834701e624f400a8249173216cc2db85bd0b3606bc05682090476009a079c24f01b716c407140cf837e098c4c940a587c2156c4b4408b84a2035a025c1ff04a2012a03ec4d918bd009e06789cf0116009c1c1899a804f033c4e78335019e273c045899b02ce256405a839112f601f401383df168a28ba013c0cf139e022c4cd816712b20e444bd80c500fa05a451180a514322e1410e8a0d04c603bc08b892d176e03642d185ad0b5e179c07183ef089a1154514842b0cae0e6401340c7950e056a053cb510bfd022e07d863900fa18ec063407d811601f44cd80cb16f625ec0798a188117022c517807d162e266a045c07d1336022c065897a8117022c03e8b7b1335022e0458a3107be28640538b3d137a054406d824d0232287a053c1511432029c496807d1336022c51883df0b5a179c64089bd011628c4232862b06be0144063c16112b1029e0458a3107be11942d685f501ee179c2d485b90b3a031c0e7804d014e0e7c4ac869707d228a20e7ca33068a022c518808f00fa266c23280cf139e03ec0608375039e07540ed89bd141a10144fc862b0b6a10b41278b9906d607fc17041cf868a03ec060837503aa076c50689f9049e073c08c81f8818f16a42ce83f1011628c403e899b145612241b480fb09aa18e2045c07d133610f406789cf08f611e408d8131025a04cc5158a2f137a24b44bd8a1f00ee03d404585a90b5a16742fa8ba1144e2e8c1fd8a288117031c5bd8a1880fb05441c1834300fa022c5158465022e2edc4968389022a198c4bd80eb018a074c514832305fa0cd608d8a3085fb0da41d98c0b01b1074e08b8bb7073a0bf451383350116046c0e98ba280fb0bf4513808b022a25ec08d8a3107be28bc19f8343022e2e145db851f176a0d440e9807c8687059c4ac42fd85fa04541a18a3708f219321a1c11512f603ac0458a2b068611941b38117125a198c0008a3108f20df4517436787122edc1c7895886870d9c1a1408b88ca11f423d8a2f1462022c513832b07510d0e08b892c811711f4517847b146211941e282f7072225ec0ae8343137a0ccc519831701f2022c0b38ba912b10f16232847d145e11ec5188a29064a0ea61a1839112f50d0e1f583df06850e4608a838382ba26f20a8c9cf019f033c0a8899a819f05b41c1814b137a033c53d8391019e29ec517846f02da25ec0ad81271462120c1ef82be870703fc0a5863886fb0fac30f40758bee16ac2fb807486a710a42b942d185a20d4c22a87fe85a30d4c04c80f106a60a84253841f08ca15cc35a84c908aa1d2c16888de81e3115407843538a9a157c04c8a891892222440384f5054215c433688f5165e20ca10cc6b9117d026621e8099078a11fa04cc35307060f1427f83ff07520df404c821887530d4c1c184c10752026424c43a991ce16321a9c383097210f41a9438387520f1426c843d0706192c08b84110b190ea61e2843d09090e7e1ef83f4868f255c131894684c30984241420389ee0d1c2e2820285a319b4309866f0c0a2b7c1ea842909ea15341808b250cbe0f6456e8b2d07ca071c1988be884170ea4105839e857f09ac461419f833e00c2135c461116109a609b825e836711840c9c1b301e221f4135819301e221f41358269004a21ea134c83f052621fc286879f153e20620d9c0f110fa282c1354193989a1faa078c87f01bf116c43b826b0866037c41f82cb08c621a4207886d18b61e7a06fc26b08c621a422d8c7710ed0276168855f0a9e08fc150826f090209a4572856b013a15b426184c515460afc33c867d01be173c2eb865b0b162d1c12a81b314fe070c0bd819307b62d3c078426985a219b433885d70b1609a40a88a7e890309bc150854f10e20ba42618b790bd50f5e074848087770a540f5426b90f2114443f41eb82e62f9a0d6c1eb035a09aa1a3c4f701390ce61518ae5045a2ae2110c6ab044105961a384d9067104964cf80e182a2275200ec433003a03a4318847707e2105458b8165087a0eec07088b711aa21fc618863681c30f5c0708455082a222445f854d187e18dc33681250a450eee22d83ba82cb059441784551065059622d81648a47184c29183e48c63007421985ed8bda234422d88e28bdb118422a88f882cb1184414415f93b205444d3401d84c20ffc1fe8477086617b4117858d0a36059405b815f0142136400e8c5518bd17b613084770a7e0ffc219800b0ab6163429e809f05b200d22c6cbb90d6a1a8212ec0cb16f609720c0c4fb030214e2294c2a105461e22130c43f04c214a421988fb01d211642c688ac8a530984219843f0bd91446151879685f313d4277888285e70ae434a426181d210cc21e841504c218c429482f905e6153416285690cce29a45408aa30a2e121c1df881f10862c643d342f9917e20cc3e1864910b509860748433087a121c1df83c70c62144417c86a104c1144631880e908660b6424383bf036e1a8428846318c6203a235ac45b17710be627d84a105f22af2318c45b090e0efc2198bb884c3)))) (q (q (q (ReplayFast.packedGroup 6 0x203440784fd0a3614e20bdc7f910120fcc3ff417983d209041808c9904ce169c31a82db183905861ea81e904820c1414085e10bc62b7c2c48a7507c6101a0a8c80907621fb20a1c14314160afa0a1c4490211027e1e180e48047002c1e1809f0552008c110408b8a4208b404541358fae11843ea413188ca112c275412d8366224a016c2b702e6043c19c85eb0a8600b2044c0b9011104860d98874823b0a740f48202821f0adc1dd4109915e22fa029c5e700a5022e11a80268027004c04540fb80260f5a07bc01304c103ce009818081d3004c074401d80260072077c0130211020e009808281db004c54a40e5802619fa06fc013045d036e0098396819b004c0cb40a580260b4a032c01300c9002e009800a811b004c25240738026128a02ec013021d016e009808c80b3004c24d405780261262023c0130925010e00984568083004c223401980e6004e06680ed0026036c020804300ae1ca43a3801908f608940238429169a037a02bc0ed01b610fc07740458a0a011200cc04100860ca200ac3dd026631aa009c01900b203cc009870101ca005420a80db00ae016c02e83dd07a21c2445c882d0d16046411680a480b300640798015082a036c02b805d18320f7428283d080330054079801902260ad200cc01301e60054428870c802703ec00982b9002a105408580f700b22b4433e811d0a0a00645578773008a1a7a00cc01901ed047607b80f301b6006435840fb802a105463880f780260ae4079810b01ee03ec34c8c2b04d503ee228801281ef0ae4353827f15a219f4557877681e7005420a80f301de036a079c015019a03cc06d83b70e8e037c214872881bf037c00940f38e46004a066c4610025016613e827f0d09011e3a180cd0e8d00661ee812718d5005602080430032296400a8c950025006600980db00b2015c00c805d022a046c3f3817908c21c8c1db8309130e1ca200ac0db00ae0174219843708120f2c2fd86b08027004c020801480271d34023804300260fa41f589ac81df015c02e83dd0aea10ec26b83cc8027010400980ef01b6010c23e8167136501d6278807481df1d94226874c81db016402b8041008605e40aa40db808e01041d082010e461c9a067c429057d033620f87288193145c34840b186b2102c08d8412815b04fc06681428153118c63340a58aa228b423589ca812f195c1054095876e0e1a045c67f033501ee134825a80eb0f541a58ac680c70aac60f40458a1a13b411681e910e60a54265864f069100fe0b1815d133900f60e481cd0a4d00b62ee803680432d1c2e78c0e802f13d432c4013802625740218947002a04640b0401580860552009c021052e00841518017005a254c00a813112d604a449e8117008e2594021894700b2015c02d805d00261a2c1af8a7704a608cc0f78963004e08a417286ab0d4500860168953002a04a449e8043128e005c0988c7112d6045c023896500b2015c02d805d00260d7c129896305ca00843868a7704661aac0f78785004d008614a802d12a6005400b813118e21a9a00bc02d12a60054094893d008a255c0218947002e016c010833b01f500860168953002a04a449e8291015a256c02c8057002e016c02e84bb0026255445c825105461b6a00ac021002a24540168953004204b44b5803d12c60dac08a894d00f602b44ad804512ae092412c806312a900f60168953004204544a6807b122a02b44ad804512ae006402e803d049209644aa830903fe0d7c04a403d802a008648a80ad12b601144ab8043128e016449e803f12aa00f413b801900ba0c3449e8043128e092406b85a90c1a01144ab803f12aa03ac0168953008e259402d8021092212744b681c1095a0c9c27284b7004e012e2908c52807b010c4a3804512ae245401f8955005a254c02b801700b600f4124804b03fa068c01384a1047900f60218947008a255c01f8955007a0692025c04712ca258c1908043128e03ac48a80d70b5216b42ce85f500ea012c4b483ed07c20fda025c47d152100fe0ff833a807b010c4a3801700b6124402580fa805b005c02d803d01f600f4021894701da011c4b2804512ae016402d802d037600fc4b18097002a24f404585a905ca0b3c4b34097808a255c01e8043128e24540ff833b01ed00fe0228957037600b4021894701da011c4b28021064200fc48a80a903fe19542c7833b06d6166449e896b171604844a6403f807e24f401e8014807f01144ab81bb005a010c4a380ed008e259402c805700b6017404585a900260b3c1af809712cd00f602389650086251c02c805700b6017401e893d007e02a405882e5014a004a04bc37b012d02961af837b12c6025e129896a807f09240218947007a24f406b85a90bf200ac07680ad12b6011c4b2804512ae006401f896d012e25545aa89630192124405281aa8193005c5d640978492010c4a3803d127a035c2d485b9005603b40238965008a255c02c805b004206ec0bd8c7b032a0b3c54b89150922259c190830b12c500f61248043128e03b4056895b008e259402289570032017412c8955019e032448a81ff18f600f42db83210b36258c5d580968193010c0b680c8819f05b402180a90193047419440ad808a010c4a3834701e6054405680db127902b609a8915005203cc0238965003201740d089530a4a0324193832112da) (ReplayFast.packedGroup 6 0x267c5db8b850736086c0b48a3c818f01dc0ae899e812701e408a809180ee018c4cf4079824a01de59989d5184a055c0a58a3d13820214063407587322902003ca35038a280451a81bf039a28440038a4880c705744e040618236270202fc3250656290417b8a3e808f075c023405585ee03e418b81b503060bec271404f83a2011a01cc5ef12e100be075802b00760c9452e400585461342001c03b038a093c00180d7009e16a40028c868053218454c88668043002401080990012008406e84030b950086010802918360022014c02f005221943ce8b71109d0086017802107aa12442aa848b0ac600e448887d1107a08fc4878b650aed00e62b18491004215541ea802f0072107c58e866d0cde2b7c02a82a5031e18cc41c40558aee2cbc41d403987aa158c3e7878f0b760e4c336402f807200bc01080090876203c20f84910aaa10ec21e878d0fca203c40682a3045a0af452380270672294c583816d042a051a01cc449101100be3c6808b101900a60108009005200bc02a822d0fa210ec116803880ab0024010802900aa203c02f843b1011017e02a878d001200840178417052a2fbc2f4810e80ab0024010802900aa1f4402f826f0f1d017e149843b0f92017c2f482ee80bf105c5f74055801200840178049856e2f0a017c0290806244421d8131120900a620f82790fd212442aa84ef180500862488403002e008442487f9053613bc1208553021a2b32010c7f9104e100c0a188c90f620a940c785530041005e02488c88013002403a85530922122c2b1801700be0f5401487210e3a1e9442084f3031e090414c81e900aa01844938239039600bc06a8b1504ad01861ea8060805f07a414c818f09e60f542c9859b005e081c030c4730b8100be017809280ab12d4448402f853201dc1a781608053124400b805f07aa01d41a584f106021074014802f031e0e1464c85330c7a0fc4303836d00aa0eac54e405588ea219a017c0170f3a01d4248862d00bd00a601c84f1031e14ec42f829902f1005e00b80090052225402a889309662242014c7a500ea0a7c0c788750aa6107c58e866d0b9e2d1c40d401780ea154c20180170f62050c464818f054a108458e866d0b9e018200bc4f1001201d401486a90d5a005c3e882ab00c600bc03c853b140e1f2203cc41d060213c41a5825107b21854302836d00aa282c2b040638d5a1aa420e830109e20d2c2a9849117b20e041e086290c4e063419986050c260dbc1b680f5015e163c2cc809100f2015417f8908805f00a403a80090d521ab400b87d1055610742788491021607c40d3802f0a7614c44ff402f883a0c04278834b091600bc1b786030c260f6412583e6805f042c35486ad002e1f44155841d060213c41a5808f005e0db4301861307b203440a0843f007311243e4402f80ee06340c4810b06020f54278834b0aa6122c2b18331015e02442cd85f10b2609c406a80f50c2218642e98255048a0a342c181e3066e115422c864709560c5200bc41d060213c41a58553054215c400b866f0cda2b7c3028613164a0dbc56e80f5031a01dc19880af111500a627880750aa60e140c78c99053e14ec1c083a30c7a18fc085808f0c2e174c1ec8b4701a220f41558141087e20da004c00900ea21d401788410072225450580288073107c07d402f80721e92004c45500ea0024031856307aa0f3c20e89c90aa60d2c24a80af07620cbc32f86350c4a2f6431e861707b203d418080d300ee0eb4017848b07f2186c30e85fd0b3202442cb824302a20c5417a874b0b01054632f863509ce142c2be81f50c5d018e03a8403092201240a8400980ea0024090806302a3232421084970f61018e0048491080601260a1805e80130124004889300ea100c03182d11129018e44984fd00c61e9401c884081f7125c3d24049801200a6224888c80130f5403a85530916158c1a58301083a13c41e7865f1392125431a863d065e11b4312861717b20f6407a807701a600a43b180090c4205ea014c0750cbe18f430b83cf083a0f542a980f50c1e19b44e4834b092a11b41d5832f07e202bc014804901f62c7454e878108b22b6207dc65f079e18d43128bd9083a0f542a989c906961254236832f015e16d42d085f302f901262b1848b07aa0d2c18084f1079e01d42a9841d092a197c31a863d13920cbc23686170c4a2f6403b83d901a60124004862101ea05ea004c0af005218042ce83b501220e341c5864705ea079c004407589221fb437086dd0ff20d2c180841d0aaa0f5403a846502a20f3c32f89c9092a02bc31a863d07e20cbc1d586250c2e2f641ec80f500ee2fec2d486010b3a2a5c04881b9031606a407d817d88b20ed207dc1b90a4208ac07d8c5313ee2d844f941518fda01d423287f907aa12442aa841d0602054430a862907b20f9407a8bd906662fec2d685f502f711541fc415189621fe4278841d06020d2c56f8605164a0db459681c7015e0cc40bd807903ee2d5c0a8417b8ff20c042788605165a0d2c20e836d015e0eac56f8b2508ca12442aa86dd0dc2122c25482ff0a120e3440683b515b205ec304880f0b3203d430886130c4a19b45e7857103fe16d207ac3d5083a0c041ec80f507c905ee27e853882a305f40fb819080eb1fe40bd87ed101211143f883d50922155420e807513920eac0a884b103f6)) (q (ReplayFast.packedGroup 6 0x22140bc885880e701cc403407580ea200203ec43113f901e65908816808b0d8402281b2800b118422d800480ef032c09d40758afe215c15b81b115a219f44768aaf11dd01ce42d80490f8501c605488a708b622b2035c2d9051607cc26f84e10749018e0b48157132d0186210859080b3143c5b54057874e0154295404f809e02dc4298233050d013e0ee84ce808f030c5b74043801614fa001c0030ab901062148421021100e60d980f1111100562a085ec8027064c22f886a8013002444740038026000c07b810502ee002c536853f17a611ec0424013800603dc0828177001609cc039853f002a10cc02c8b31036e0b6400940158b1a000e07b8b3301ee0efc0828177001601f426c853f0cd6005435b805b0d5e2f14151811b02660854001401381ee04140ee807309b6010c3ca806b0445004600c841507ba004c4648019002610541ee86810026006420a83dd119200442bd401380262dec00c8099024210840848415002200e402b83c707920394027831d0082011c04180f6808f2f4c031841102260b544088a51149a26942e3897e80830f1c00c809902421084084804f008603da009c057078e0f2420a80190132048421081090022011c29b855d07fe01043f38075011a10340098bed0339011e00c8099024210840848415008e015c1e380610982010407b406181b613045754057882a015c25f84c101b6121202cc53f03ba136c26c80110a3a08c402c80db00e21044142811102320454305821e807312c401c8057882a136400c8099024210842058108807312c400c809902421084084841507920f1c01c83ff00ae0234023840b0c86075c26e404f879203bc03b4039882a006404c81210842042400883c7063a0f24258855d01ca018c5bd8039116e117c44c4039809e018401c8825013a1fda030c81d013a1fba01cc3110071013e410809d0fe500e622e8985135a296c06283330a8900461df851b00221abc1ae81650635006604083fd003200e423e80db098214fa01cc081082a00e403a8484808f2f4c2054039803202042ac815a803302041ff83fd0072006423e80a500c1006600c808107fe0ff406f841501320674065804705b210d2023c051176204fa01cc01901020ffc1fe80df082a026401c8bfd008e0b5c0ce80cb0869011e1fe847d008e0294027808d09b6061201cc65d1762103a00cc08100ea0ffc1fe80df082a00e400c865c80c301842c6403981020ffc1fe80df007210541ee82af00ea0b6403c801987fa0ffc242801900c101e6579858c807302041ff83fd01be01e404c8c17054e0b5c2df8b17007204640ac403982a6021c08f83e30071020620a847f09060f1c044840b010211fc1e38483019a010c5e94089882a1abc2c64063820203b45f68062810f26844af814d13ad0206040855c810b102c2c640818982036a03ec7950a7d01e604c84a1006212e420a8079060e01f404084850082067c1bb807501590206018847d008e218a03ec4830aba076406d407997d60c2419e847e80eb017c1ff809907920efc03980750b1a01de1ff800b17a6017c20540758fce0f7429a852f0d3a020403a813b01960ca203ac11f173612bc14182ae80c72f4c208405f804a017a030c53f09b201f406f8bc5016e1914050405f88f2007421986b6800b233c02f86b70b1a169400283bf0a3601840bb817501e623342a588d5058a144c610805a80c300742424005800a17b4013822d00b5001646a85a5000a234c21f802518e20aea002c8d5058a16342d280050bda0cb4264819302120be42a684291562233a002c8d5058a0424002805a80bf16342d2805f0bda0efc4c1851b09fa037429c8193068210fc1ad827a80bf169421d819311aa016c1b08a0b1095016e02d845b08c21eca02dc7c308aa1ef202ac47708f603a2026c2af0d66000201fc2cd035900ee0ef800b047900be16481a88057242c01088fa8033029402d847e800f269c0ae89c2800700fc4df81691315000603b899f01c2000403b868d000601340008a4500ee267c049897d018a024408d8a4707be119c332400381a6000c2328001148a11b45218007063e0c9403a8086800f0004522800308da290c05c8467148e11bc4ea80770d1a11944cf809312fa03ac015803b0032308c19e837316a6001c0438ba305e216141c48bdd148100660008a45000611b4521831908ce291c23789d500ee1a34232899f00320e241cc839b148200bc189836305e228fc1b980971712057427d80d1138100be03b899f012625f406280eb014d006603b899f176e018a003c33d0372001c082801880070004522805f1482024c4be8077133e01544ea81451382127c0a78a3d010a009c001802e80ab0004522809312fa01e402a83df148e031c030405f80f2024c00080550cae308a02ac001148a01dc4cf809312fa0314075866501b20cbc1958333064a017c2d18a43147e292452083170b5e03e40718055142209941318a3d146a0224041849e80f3000403b868c8003000403c4003837a070c508817f1401000606a846500ee267c049897d01d600ac01d810708fa11e45218a47172e05740b480b5138228f45c28117176e021410e892f0712009c50880af06d200040de8bd5147e0c8c1988a41149207842298a35140207e400140d580ee267c0708b5901a701dc5cb40d180ee) (ReplayFast.packedGroup 6 0x2dc3358455014d004e0d980af0072006c0d980130fda223440d8acb156e1e92009c01301f2005a009c1930366004c04688890cd61134446408d8a8e0482034c55d04be04940598152809701a4025407788fa006c1fe858d01e6047c5da809b04f5007e4f48147138a051402880771369006e04b808d003e2c3c0518aef012e19ac046801b185e0b5405040a3812e10cc08c840c814305ac4b08167134d025e046801b086619ac04b80a301721212009c0130325025e0aa8433011a007c49484828047008c08a80de812b109c067408b82ea002c001407d8b4a02c4041407981ca024c52c405580fa01e402a8559090501e603c808b02aa17441ca840b01c9022e03c863701ee0b5203cc55906a2022c1bc8078811718dc583813c80fb0b54064869b020e156431b8b0701ee04f202dc0d70892029a01dc187006223fa012c08b045a009c08880250cc200ec583811900b500ee026808b045a009c012811301f6000414f809708b60282012c04d03de04445368af5051a00942ae80e706522b4c3f38133025e0252012c111007602fc012401580fa0052031c06300290086010801480e301c400a41578eba0052008c0110029010e02180148007000c00a405f80be005202ac52100a9008e0118014805700ac00a41538a5a00520a8c6a5002905362ca80148287148425e41418d3a005206fc0df002904fe2f280148277132400a403180620052005c00b002902ee05d80148133026400a40dd81ba0052098cbe1002904b654980148257128400a41298bb60052092c4b90029048e29a8014823f146c00a411b89fe005208bc4fb0029045625f801482231484532410f87860052084c3bd0029041e1dc801481930efc00a40c587920052061c7e1031e1f4a04bc529012d02b604f86408057030c35f4015802a22cc00a8461118d005600a845111c6113400ac01508c2031200ac015018a116c4684015802a031423080ad005610cc00c80c5059600ac0648c2b17e2227a080c691003103162f680c5015a10cc5fe40c5921a21943e6802b091a238c1e9854d142e0062060c09f16760062056c8d908c22412015c0ad08c20312010c03700422314168802a816f03bc05b845f019902d620d856880d702d4035401388c2004a05ac20d06d60d9448c407d818202fc05a853c80c7004451d802705ce27a40ba817700162baa02dc06302bd006602d801908c21eaa02dc7b10033016c04f854d00fa2b0c1a98c6d00321f243d287cf182a00040918b808033027c03e8353165215346368101020e00643d1410780b619d4080c09f00fa2b0c283407d820201f408081070f9101961738065004d041e080820f0cd6016a080c66714d20b1455784610f7103ee04f800081f303d404fc2a300b6027c1488b04813f0a8c14b80fb0f3203e414b82a30f3a116c04f40fb852e0a8c228879c81f310cc37c40f78226024a065c6230b8608b426984cd069a0d3c5e68b6b15c62aaa01bc0cb10b620cc1238037014e1f0c61d810881eb0a9c00040cb81ea201c15380cb014d03d63e180f70cda173c07a80a711f21f0c2a7883304de2ffa07ac7c301ea20ca07bc7e3014d03d605382a10a9e08fc1378b470066061c34140cb980e0002035c9af05be26aa003c00702ee2a0a003c129168a0454065812b08f2103423e8095000e0b5c035858c800f0a242df8006812b10342c680950a3e03cc16e827a81d703ac44680cf01ad03ce01c80ec813f0a5c2884071877a027a004c00900e100ae004802a81e3002422040ef80122282076c0090d6d03ae004842281d3002463c40e580121062071c00911910386004883481b3002448040d78012241a06ac0091079034e004885c81a300243ee40cd80122392063c00910cd031600488e0816f002445640af80122252056c009122102a600487d0814f002447d40a580120aba050c009101d025e004880481270024221409180121f02044c0090f8d0136004804c810f00240428907089a2392042c00908a2118446d4045852a29ba004c0090b4a01140048083889e1522040c2bd058a109203cc2d916120b52022c439008901ce40484610ff901160228c2900121a1c61484510093113442a4045808a00242b2844d08a21ef2022c3dd052a30a4024800900e608b40228079055a0b5412e8081106e23743478b6c8103002415b817314362b544e9407980121ffc226880880e7012415b8295185201cc40688e3055a1f3416a825d16d901ce0048c74809310e41ee80490012220454c8579025a0a44039810b0a8201e43e288fd02f20afa03cc2b704fa177c2eb87cd1642114447140738872103a024c43900e601e400480810f92012454c88fe810301cc03c8241005201f622687bc80f310e4022845105720a4c00487b5091e0afa039c07d185221541ac80730bb201e2039c62315be30a4039884e80fb30a4004845100eb1184426407398521e74116800910be10e42bb850b10c22dac5ef850106fe0eac00b8c130246104201bc2f3056500a601b89ed021d00960738328802f06cc4204009804a10ec00b8c4b189a116c0044017989a00946258567002e01cc010880b087e282c316802880e7116c0124017804a313462584030ace116c00b402580fa312c50381090522282c0128c4d087601d40408c4b00fa31345058075000a01ca040c7bf1006))) (q (q (ReplayFast.packedGroup 5 0x2b7c2e18809193200ec01340258a2a008c04f802511ba217c01f8836804b2a8c33b858701820afa011c0d701a20b0c06c8aaf0cf61724044822701c1008601082d502262c5c31b40218042008c2d2866b07fe03240028b430085008e01180c90049008e0108129162e01e4011811305a9008e58b83288043008c5ad80dd10a60082011c66b07fe0ff400280df05ad00860108b17029a01e2010cb170192041c091814116b601e41ac802b0421005601c8086801f008c2ae400782ee022a002c00d0b1a003c2ac800706ae081409d80050041003e00a858d001a00a45cd85a50132004402f80c90276004c3398c1700a201ac11b814f001d00a600a8b170291009e27c81e4802b16340068027020e043c08480c9002a00a420080e5020603fc03f86528053163400680270192041c0494027802a00342d2802580be121200ac00d0b1a037400a8b4500be01da00fc00d024a00c408b811f02ae011c0a84017822a0ff4001400d801a0094014801f002e0094014800d08b6024421984510111005e5fe8016804b00a401c822d003e009c016811100960a440738025009e0552016c0f50049007e006850d005a040400f800d006e021400640378cd603ba016c029003e0034228801b01a500a600f800d013e1144162801b09a20afa00fc0050019005e22d8090801b023400b809f001a00041538019045a009c02580290a9a00b40758037056e30ac08e8b5d0216061c136807b003d00de024885e805b005c046809f001a000400c82a700522cec338858b005a217c04081ea805b005c046809f001a000400c82a700520adc615854702162d3401b4029857e00b4424400d802e023407c800d06be005c00c822d013e13a4014856f0cde199c33885c30c462a042c5803d10921d0410c82b703d209fc33582e905da0c0c5e6889902de071402c83af015500f600b809f09d200a42b786670c4a19bc006835f003211942a6801b006e032c5e7816302960ce2014c0170052107c00d80368053003421e835f002e00641168465013e212439e8741056e07a401488990cd600dc0868045085e178446285c30a062f340478be2805308b404f82b7033217ac176817102de0ba432884e90a1e116402c83af007a014c215400d811a005c00c822d002603e400d8017013e13a401b8041069601842b788490ce200342c58096802f005c01c808d005219a402d40298072035c06a80c7048e00a4054408d811a009400c409782c62fda046c0250151005e00b808d00260ec4232809702e6297c0a189e6812f03341f980e2811b005c23280a9045a2d6c5418c8b004d005e00b80d68073006c0764017819a) (ReplayFast.packedGroup 4 0x7c00c8abb01861f6463787e0801f008c228800d0b4a00bc0118015005a0d541ac8b09022e009c338858b03de044c08f809f02e60004099828f05620084175802904da003a018c5bf05ae294a017c5a5005e044c0118015005a0b540408a52805f103c2d2402b801a047c21b802a805b003408f8415084e004c015c12d025204fc09880bb042607b45e5805d081d00a6011802b005e03ac016807d005202f44f48065147500a603680290056008c037802f002600b403e8031061e019c07881370272049c01980a503de015c0b98518806700340348c89006900c609e8031004a0002018c1ef01ee0a32017c00d0236041c10b8128805b155c015c0230aba09d4082847101fa04140118469009a01545334029801a047c018812b024a05442ae837100e200ba013c6890169009604f80e88047009c043809f004600a440488dd0a9e2c842ea85cd004a0062014c087004602740394023810e0afc2d2802318221534013802910be131c46e40298b4a008c60882c700e9009e41b846110550096137823f001a00cc01d8b468047008c481846111ad008e011809f0b4a00943ef82c5155e19dc2c38027026a167c00c8013012a2cd2013c02500461f7c3498782804b0b04011809f0b4a0034012859f0032004c15f84f706a60d542a6866f015a)) (q (ReplayFast.packedGroup 2 0x4400b8003000a156402f806301be00c2001c00d0002000c00380c50015001e000800d000e121a004c00107fe0034000817500da121c009801b0192003c004401389060002007c00d0002005c06d801c8003020c2d28413001e00bc011812700021144012400f8b4a0054011800f08a20d540158013005a) (ReplayFast.packedGroup 0 0x2006c000800d0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16432 : (runProg 6 (evenMask 217) (s16432,get4 s16432 0) p16432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h96 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16432 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5391,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R (R Z7530 u64 64) u128 128),Z1095,Z1095⟩,(R (R Z2290 u106 106) u107 107),Z3645⟩,⟨⟨(R u65 Z207 65),Z5680,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1472,(R Z2502 u111 111),(R Z4124 u86 86)⟩,⟨⟨(R u68 Z586 68),(R Z5845 u115 115),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1729,(R u117 Z2784 117),Z4396⟩,⟨⟨(R u65 Z843 65),Z7148,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1973,Z3317,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z7652,Z1178,Z1178⟩,Z2356,Z3729⟩,⟨⟨(R Z328 u79 79),(R Z5723 u107 107),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u32 Z1513 32),(R (R Z2607 u113 113) u122 122),(R Z4174 u86 86)⟩,⟨⟨(R u78 Z685 78),Z6787,(R u78 Z685 78),(R u78 Z685 78)⟩,(R u4 Z1822 4),Z2859,(R Z4511 u127 127)⟩,⟨⟨(R Z911 u86 86),Z7257,(R Z911 u86 86),(R Z911 u86 86)⟩,(R Z2025 u111 111),Z3380,(R Z5130 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5531 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z7753 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u78 Z2394 78),Z3787⟩,⟨⟨(R u68 Z378 68),(R Z5772 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 (R u15 Z1561 15) 32),(R u124 Z2710 124),Z4238⟩,⟨⟨(R u78 Z703 78),Z6902,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u68 Z1860 68),(R Z2911 u128 128),(R (R Z4587 u106 106) u127 127)⟩,⟨⟨(R u4 Z980 4),(R (R Z7361 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2065,Z3530,(R Z5170 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5576 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z7839 u64 64) u128 128),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u47 (R u15 Z2420 15) 47),Z3861⟩,⟨⟨(R u15 Z512 15),(R Z5812 u107 107),(R u15 Z512 15),(R u15 Z512 15)⟩,(R u32 Z1617 32),(R u117 Z2751 117),(R Z4311 u127 127)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z7008 u64 64) u128 128),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,Z1928,(R u57 (R u53 Z3116 53) 57),(R Z4670 u127 127)⟩,⟨⟨(R u68 Z1016 68),Z7474,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2151,Z3594,(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5402 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z7545 u64 64) u128 128),Z1129,Z1129⟩,Z2330,Z3690⟩,⟨⟨(R u65 Z214 65),(R Z5686 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z1496 u89 89) u125 125),(R Z2506 u128 128),(R Z4134 u86 86)⟩,⟨⟨(R u68 Z592 68),(R Z5859 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1760 u106 106),Z2806,Z4408⟩,⟨⟨Z873,Z7173,Z873,Z873⟩,Z1977,Z3337,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5473 u91 91) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z7672 u64 64) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2365,Z3738⟩,⟨⟨(R u4 Z339 4),(R Z5731 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1533,(R (R Z2611 u113 113) u122 122),(R (R Z4185 u86 86) u127 127)⟩,⟨⟨(R u78 Z689 78),(R (R Z6805 u64 64) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u4 Z1831 4),(R Z2883 u64 64),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R Z916 u86 86),Z7266,(R Z916 u86 86),(R Z916 u86 86)⟩,(R Z2029 u111 111),Z3417,(R (R Z5147 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5550 u106 106) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1288,(R (R Z7768 u64 64) u128 128),Z1288,Z1288⟩,(R u47 (R u15 Z2405 15) 47),Z3803⟩,⟨⟨(R u1 Z398 1),(R (R Z5788 u106 106) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1568,(R u53 Z2725 53),Z4258⟩,⟨⟨(R u15 Z708 15),Z6917,(R u15 Z708 15),(R u15 Z708 15)⟩,Z1871,(R (R u57 Z2929 57) u59 59),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u4 Z987 4),(R (R Z7410 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2076,Z3540,(R (R Z5177 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5654 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1364 u59 59),(R u47 Z2456 47),Z3874⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z5821,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,(R (R u32 Z1628 32) u64 64),(R u53 Z2755 53),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z7030 u64 64) u128 128),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,Z1939,(R Z3179 u64 64),Z4678⟩,⟨⟨(R u53 Z1032 53),(R (R Z7485 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u47 Z2194 47),Z3614,(R Z5339 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5421 u91 91) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1157,(R (R Z7596 u64 64) u128 128),Z1157,Z1157⟩,(R (R Z2346 u105 105) u125 125),Z3707⟩,⟨⟨(R Z249 u14 14),(R (R Z5701 u115 115) u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1500,Z2560,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u78 Z634 78),(R Z5871 u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,Z1782,(R u53 Z2810 53),(R Z4420 u127 127)⟩,⟨⟨Z885,(R (R Z7187 u64 64) u128 128),Z885,Z885⟩,(R u47 Z1995 47),Z3352,(R Z5104 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5483 u91 91) u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1218,(R (R Z7684 u64 64) u128 128),Z1218,Z1218⟩,Z2377,Z3756⟩,⟨⟨(R u4 Z352 4),(R (R Z5754 u106 106) u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1553,Z2666,(R Z4194 u91 91)⟩,⟨⟨(R u78 Z693 78),Z6852,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u4 Z1837 4),Z2897,(R Z4564 u106 106)⟩,⟨⟨(R Z964 u91 91),(R (R Z7282 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2044,Z3424,(R (R (R Z5156 u86 86) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5555 u107 107),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1305,Z7789,Z1305,Z1305⟩,(R u47 (R u15 Z2411 15) 47),Z3827⟩,⟨⟨Z440,(R Z5792 u107 107),Z440,Z440⟩,(R u15 Z1572 15),(R u53 Z2732 53),Z4286⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z6942,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,(R u117 Z1900 117),(R u57 Z2954 57),Z4626⟩,⟨⟨(R u68 Z1002 68),(R (R Z7443 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2082,Z3568,(R (R Z5192 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5665 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u32 Z1406 32),(R u47 Z2463 47),Z3879⟩,⟨⟨(R u4 Z557 4),(R Z5828 u115 115),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1659,(R u53 Z2759 53),(R Z4354 u91 91)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z7073,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z1951,Z3183,(R Z4694 u115 115)⟩,⟨⟨(R u117 Z1067 117),Z7503,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2242,Z3620,(R Z5372 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5445 u91 91) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,(R (R Z7642 u64 64) u128 128),Z1165,Z1165⟩,Z2350,Z3715⟩,⟨⟨(R u78 Z269 78),(R (R Z5716 u106 106) u127 127),(R u78 Z269 78),(R u78 Z269 78)⟩,Z1505,Z2585,(R Z4164 u86 86)⟩,⟨⟨(R u78 Z681 78),Z6758,(R u78 Z681 78),(R u78 Z681 78)⟩,(R Z1814 u115 115),(R u53 Z2821 53),Z4498⟩,⟨⟨Z890,Z7204,Z890,Z890⟩,Z2010,Z3373,(R Z5108 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5502 u91 91) u115 115) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1232 u86 86) u96 96),Z7708,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u78 Z2384 78),Z3778⟩,⟨⟨(R u68 Z367 68),(R Z5761 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1557 32),(R u124 Z2703 124),(R Z4218 u107 107)⟩,⟨⟨(R u78 Z698 78),Z6884,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u68 Z1853 68),(R Z2906 u128 128),(R Z4582 u106 106)⟩,⟨⟨Z970,Z7303,Z970,Z970⟩,Z2059,Z3493,(R (R (R Z5160 u86 86) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5562,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1328,(R (R Z7822 u64 64) u128 128),Z1328,Z1328⟩,(R u47 (R u15 Z2416 15) 47),Z3835⟩,⟨⟨(R Z462 u14 14),(R Z5798 u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R u117 Z2740 117),Z4306⟩,⟨⟨(R u15 Z716 15),(R (R Z6981 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u117 Z1911 117),(R u124 (R u123 Z3088 123) 124),(R Z4646 u127 127)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7460 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2141,Z3577,(R (R Z5276 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5673 u107 107),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1447,Z2493,Z3883⟩,⟨⟨(R u68 Z574 68),(R Z5834 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u65 Z1692 65),(R u53 Z2763 53),Z4380⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z7112,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z1964,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4706 u115 115) u127 127)⟩,⟨⟨Z1087,(R (R Z7511 u64 64) u128 128),Z1087,Z1087⟩,(R Z2267 u60 60),Z3637,(R (R Z5381 u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5393,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,Z7531,Z1098,Z1098⟩,Z2295,Z3674⟩,⟨⟨(R u65 Z208 65),Z5681,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1476,(R (R Z2503 u111 111) u128 128),(R Z4126 u86 86)⟩,⟨⟨(R u68 Z587 68),(R (R Z5846 u115 115) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1734,(R u117 Z2785 117),Z4398⟩,⟨⟨(R u65 Z849 65),(R (R Z7151 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1974,Z3321,(R Z5066 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5465 u91 91) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,(R (R Z7659 u64 64) u128 128),Z1181,Z1181⟩,Z2359,Z3732⟩,⟨⟨(R Z329 u79 79),(R (R Z5724 u107 107) u127 127),(R Z329 u79 79),(R Z329 u79 79)⟩,(R u32 Z1515 32),(R (R Z2608 u113 113) u122 122),(R Z4176 u86 86)⟩,⟨⟨(R u78 Z686 78),Z6789,(R u78 Z686 78),(R u78 Z686 78)⟩,(R u4 Z1825 4),Z2865,(R Z4520 u107 107)⟩,⟨⟨(R Z913 u86 86),Z7261,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2026,Z3412,(R Z5134 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5534,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1244 57),(R (R Z7758 u64 64) u128 128),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2395 u106 106),Z3789⟩,⟨⟨(R u68 Z379 68),(R (R Z5773 u106 106) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1562 32),(R u53 Z2721 53),Z4246⟩,⟨⟨(R u78 Z704 78),Z6907,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u68 Z1862 68),(R u57 Z2918 57),(R Z4592 u107 107)⟩,⟨⟨(R u4 Z982 4),(R (R Z7369 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2066,Z3531,(R (R Z5171 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5580 u115 115) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1349,(R (R Z7845 u64 64) u128 128),Z1349,Z1349⟩,(R u47 (R u15 Z2421 15) 47),Z3866⟩,⟨⟨Z517,(R (R Z5813 u107 107) u127 127),Z517,Z517⟩,(R u32 Z1618 32),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4314 u91 91)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z7015 u64 64) u128 128),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,Z1931,(R u57 (R u53 Z3122 53) 57),(R Z4671 u127 127)⟩,⟨⟨Z1023,Z7475,Z1023,Z1023⟩,Z2154,Z3595,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5407 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,(R (R Z7563 u64 64) u128 128),Z1151,Z1151⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3691⟩,⟨⟨(R u65 Z218 65),Z5691,(R u65 Z218 65),(R u65 Z218 65)⟩,(R Z1497 u125 125),(R u57 (R u53 Z2512 53) 57),(R Z4136 u86 86)⟩,⟨⟨Z599,(R Z5862 u127 127),Z599,Z599⟩,Z1761,(R u53 Z2807 53),Z4414⟩,⟨⟨Z877,Z7178,Z877,Z877⟩,(R u47 Z1982 47),Z3339,(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5474 u91 91) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1195,(R (R Z7677 u64 64) u128 128),Z1195,Z1195⟩,(R Z2370 u14 14),Z3739⟩,⟨⟨(R u4 Z345 4),(R Z5737 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u78 Z1536 78),Z2619,(R (R Z4186 u86 86) u127 127)⟩,⟨⟨(R u78 Z690 78),Z6823,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u4 Z1833 4),Z2891,(R Z4558 u106 106)⟩,⟨⟨Z917,Z7268,Z917,Z917⟩,Z2030,Z3418,(R (R (R Z5148 u86 86) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5551 u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1296,Z7772,Z1296,Z1296⟩,(R u47 Z2407 47),Z3806⟩,⟨⟨(R u65 Z415 65),(R Z5789 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u15 Z1569 15),(R u53 Z2726 53),Z4266⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z6923,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,(R u53 Z1879 53),(R u57 Z2951 57),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u4 Z989 4),Z7429,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2078,Z3563,(R (R Z5182 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5662 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1367 u59 59),(R u47 Z2458 47),Z3875⟩,⟨⟨(R u4 Z548 4),(R Z5822 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R u32 Z1629 32) u64 64),(R u53 Z2756 53),(R Z4338 u91 91)⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z7033 u64 64) u128 128),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,Z1942,(R Z3180 u64 64),Z4686⟩,⟨⟨(R u53 Z1038 53),Z7492,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u47 Z2196 47),Z3615,(R Z5354 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5423 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z7597,Z1158,Z1158⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3710⟩,⟨⟨(R Z250 u14 14),(R Z5704 u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u32 Z1501 32),Z2576,(R (R Z4154 u86 86) u107 107)⟩,⟨⟨(R u78 Z635 78),(R (R Z6489 u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1787,(R u53 Z2817 53),(R Z4474 u106 106)⟩,⟨⟨Z887,Z7193,Z887,Z887⟩,Z2004,Z3353,(R (R Z5105 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5487 u91 91) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z7687 u64 64) u128 128),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u78 Z2378 78),Z3763⟩,⟨⟨(R u68 Z361 68),(R (R Z5757 u106 106) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1554 32),Z2667,Z4198⟩,⟨⟨(R u78 Z694 78),(R (R Z6862 u64 64) u128 128),(R u78 Z694 78),(R u78 Z694 78)⟩,(R u4 Z1838 4),Z2898,(R Z4566 u106 106)⟩,⟨⟨(R Z966 u115 115),(R (R Z7286 u64 64) u128 128),(R Z966 u115 115),(R Z966 u115 115)⟩,Z2052,Z3488,(R (R Z5157 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5557 u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1310,(R (R Z7793 u64 64) u128 128),Z1310,Z1310⟩,(R u47 Z2413 47),Z3829⟩,⟨⟨Z450,(R Z5794 u107 107),Z450,Z450⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u53 Z2735 53),Z4290⟩,⟨⟨(R u15 Z713 15),(R (R Z6945 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,(R u117 Z1903 117),(R u57 Z2955 57),Z4628⟩,⟨⟨(R u68 Z1004 68),Z7444,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u57 Z2086 57),Z3570,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5670 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u124 Z1435 124),Z2467,Z3880⟩,⟨⟨(R u4 Z560 4),(R Z5830 u115 115),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u1 Z1663 1),(R u53 Z2760 53),(R Z4362 u91 91)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z7081 u64 64) u128 128),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z1961,(R Z3184 u64 64),(R Z4696 u115 115)⟩,⟨⟨(R u117 Z1069 117),Z7504,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2243,Z3621,(R (R Z5373 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5453 u91 91) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1169,Z7643,Z1169,Z1169⟩,Z2351,Z3725⟩,⟨⟨(R Z277 u86 86),(R Z5717 u107 107),(R Z277 u86 86),(R Z277 u86 86)⟩,Z1507,Z2598,(R Z4166 u86 86)⟩,⟨⟨(R u78 Z682 78),Z6760,(R u78 Z682 78),(R u78 Z682 78)⟩,(R (R Z1815 u107 107) u115 115),(R u117 Z2835 117),Z4506⟩,⟨⟨Z892,(R (R Z7237 u64 64) u128 128),Z892,Z892⟩,Z2013,Z3375,(R Z5113 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5505 u91 91) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1233 u96 96),(R (R Z7729 u64 64) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2388,Z3780⟩,⟨⟨(R u68 Z372 68),(R Z5764 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 Z1558 32),Z2704,Z4222⟩,⟨⟨(R u78 Z700 78),Z6892,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u68 Z1854 68),(R Z2907 u128 128),(R Z4584 u106 106)⟩,⟨⟨(R u4 Z973 4),(R (R Z7306 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2061,Z3495,(R (R Z5163 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5565 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z7826 u64 64) u128 128),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u47 (R u15 Z2417 15) 47),Z3837⟩,⟨⟨(R Z466 u14 14),(R Z5800 u107 107),(R Z466 u14 14),(R Z466 u14 14)⟩,(R u32 Z1611 32),(R u117 Z2741 117),Z4308⟩,⟨⟨(R u15 Z717 15),(R (R Z6991 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,(R u117 Z1913 117),(R u124 Z3098 124),Z4650⟩,⟨⟨(R u68 Z1012 68),Z7462,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2143,Z3589,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5676 u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1469,Z2495,Z3884⟩,⟨⟨(R u68 Z577 68),(R Z5837 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u65 Z1698 65),(R u117 Z2780 117),(R Z4382 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z7117 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1965,(R (R Z3208 u125 125) u128 128),Z4714⟩,⟨⟨Z1088,Z7514,Z1088,Z1088⟩,(R Z2268 u60 60),Z3641,(R Z5382 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5395,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1100,Z7535,Z1100,Z1100⟩,(R u47 Z2299 47),Z3675⟩,⟨⟨(R u65 Z212 65),Z5683,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1487,(R (R Z2504 u111 111) u128 128),(R Z4128 u86 86)⟩,⟨⟨(R u68 Z589 68),(R Z5849 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1736,(R u117 Z2787 117),(R Z4402 u115 115)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7157 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1975,Z3323,(R Z5071 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5468 u91 91) u106 106) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,Z7661,Z1182,Z1182⟩,Z2360,Z3733⟩,⟨⟨(R Z332 u79 79),Z5725,(R Z332 u79 79),(R Z332 u79 79)⟩,Z1518,(R Z2609 u113 113),(R Z4182 u86 86)⟩,⟨⟨(R u78 Z687 78),(R (R Z6792 u64 64) u128 128),(R u78 Z687 78),(R u78 Z687 78)⟩,(R u4 Z1827 4),(R Z2880 u64 64),Z4546⟩,⟨⟨Z914,Z7263,Z914,Z914⟩,(R Z2027 u111 111),Z3413,(R (R Z5137 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5543 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1245 57),(R (R Z7762 u64 64) u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u47 Z2403 47),Z3797⟩,⟨⟨(R u1 Z389 1),(R (R Z5778 u106 106) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 (R u15 Z1563 15) 32),(R u53 Z2722 53),(R Z4250 u127 127)⟩,⟨⟨(R u15 Z706 15),Z6908,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u68 Z1863 68),(R u57 Z2927 57),(R Z4614 u107 107)⟩,⟨⟨(R u4 Z984 4),(R (R Z7394 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2070,Z3534,(R Z5174 u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5583 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1358,Z2454,Z3868⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5816 u107 107) u127 127),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u32 Z1620 32),Z2753,(R Z4322 u91 91)⟩,⟨⟨(R u15 Z722 15),(R (R Z7021 u64 64) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,Z1935,(R u57 (R u53 Z3123 53) 57),(R Z4672 u127 127)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7478 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2157,Z3596,(R (R Z5326 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5414 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,(R (R Z7577 u64 64) u128 128),Z1153,Z1153⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3692⟩,⟨⟨(R u65 Z219 65),(R Z5692 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,(R (R Z1498 u89 89) u125 125),(R u57 (R u53 Z2518 53) 57),(R Z4142 u86 86)⟩,⟨⟨(R u15 Z615 15),(R (R Z5865 u115 115) u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,(R Z1762 u106 106),(R u53 Z2808 53),Z4416⟩,⟨⟨Z879,Z7179,Z879,Z879⟩,(R u47 Z1985 47),Z3341,(R (R Z5087 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5477 u91 91) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1197 32),Z7678,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2371 u14 14),Z3741⟩,⟨⟨(R u4 Z346 4),(R Z5752 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u78 Z1545 78),Z2623,(R (R Z4187 u86 86) u127 127)⟩,⟨⟨(R u78 Z691 78),(R (R Z6828 u64 64) u128 128),(R u78 Z691 78),(R u78 Z691 78)⟩,(R u4 Z1834 4),Z2892,(R Z4560 u106 106)⟩,⟨⟨Z935,(R (R Z7277 u64 64) u128 128),Z935,Z935⟩,Z2033,Z3420,(R (R Z5149 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5552 u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1300,Z7780,Z1300,Z1300⟩,(R u47 (R u15 Z2408 15) 47),Z3823⟩,⟨⟨(R u65 Z418 65),(R Z5790 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u15 Z1570 15),(R u53 Z2728 53),(R Z4274 u106 106)⟩,⟨⟨(R u15 Z710 15),(R (R Z6931 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R u53 Z1885 53),(R u57 Z2952 57),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u4 Z990 4),Z7430,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2079,Z3564,(R Z5188 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5663 u106 106) u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1394,(R u47 Z2459 47),Z3876⟩,⟨⟨(R u4 Z551 4),(R Z5823 u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R u32 Z1630 32) u64 64),(R u53 Z2757 53),(R Z4346 u91 91)⟩,⟨⟨Z758,(R (R Z7036 u64 64) u128 128),Z758,Z758⟩,Z1945,(R Z3181 u64 64),(R Z4690 u127 127)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7500 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2198,Z3617,(R Z5362 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5424 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,(R (R Z7604 u64 64) u128 128),Z1163,Z1163⟩,Z2348,Z3712⟩,⟨⟨(R Z253 u14 14),(R Z5707 u127 127),(R Z253 u14 14),(R Z253 u14 14)⟩,(R u32 Z1502 32),Z2581,(R Z4158 u86 86)⟩,⟨⟨(R u78 Z679 78),(R (R Z6730 u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1790,(R u53 Z2819 53),Z4482⟩,⟨⟨Z888,Z7198,Z888,Z888⟩,Z2007,Z3355,(R (R Z5106 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5492 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z7696 u64 64) u128 128),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,Z2382,Z3775⟩,⟨⟨(R u68 Z365 68),(R (R Z5759 u106 106) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1555 32),Z2669,Z4206⟩,⟨⟨(R u78 Z695 78),(R (R Z6873 u64 64) u128 128),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u68 Z1848 68),Z2901,(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z7289 u64 64) u128 128),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2055,Z3489,(R (R Z5158 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5558 u107 107) u127 127),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1311,(R (R Z7807 u64 64) u128 128),Z1311,Z1311⟩,(R u47 (R u15 Z2414 15) 47),Z3830⟩,⟨⟨Z456,(R (R Z5795 u107 107) u127 127),Z456,Z456⟩,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R u53 Z2736 53),(R Z4294 u115 115)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z6958 u64 64) u128 128),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,(R u117 Z1905 117),(R u57 Z2956 57),(R Z4630 u115 115)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7452 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u57 Z2089 57),Z3574,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5671 u106 106) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u124 Z1436 124),Z2472,Z3881⟩,⟨⟨(R u4 Z561 4),(R (R Z5831 u115 115) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1680,(R u53 Z2761 53),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u78 Z797 78),Z7084,(R u78 Z797 78),(R u78 Z797 78)⟩,Z1962,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4702 u115 115)⟩,⟨⟨Z1079,Z7506,Z1079,Z1079⟩,Z2264,Z3629,(R Z5376 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5454 u91 91) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,Z7644,Z1172,Z1172⟩,Z2353,Z3726⟩,⟨⟨(R u15 Z301 15),(R Z5718 u107 107),(R u15 Z301 15),(R u15 Z301 15)⟩,Z1509,Z2602,(R (R Z4170 u86 86) u115 115)⟩,⟨⟨(R u78 Z683 78),(R (R Z6763 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,(R (R Z1816 u107 107) u115 115),(R u117 Z2836 117),(R Z4509 u127 127)⟩,⟨⟨Z899,Z7248,Z899,Z899⟩,Z2016,Z3376,(R (R Z5114 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5508 u91 91) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z7740 u64 64) u128 128),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,(R u78 Z2389 78),Z3782⟩,⟨⟨(R u68 Z373 68),(R Z5766 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 (R u15 Z1559 15) 32),Z2705,Z4230⟩,⟨⟨(R u78 Z701 78),(R (R Z6900 u64 64) u128 128),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u68 Z1857 68),(R Z2909 u128 128),(R (R Z4585 u106 106) u127 127)⟩,⟨⟨(R u4 Z976 4),(R (R Z7342 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2062,Z3498,(R (R (R Z5164 u86 86) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5570,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z7829 u64 64) u128 128),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u47 Z2418 47),Z3841⟩,⟨⟨(R Z490 u106 106),(R (R Z5801 u107 107) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u32 Z1612 32),(R u117 Z2744 117),(R Z4309 u127 127)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z7000 u64 64) u128 128),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,(R u117 Z1914 117),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4666⟩,⟨⟨(R u68 Z1013 68),Z7464,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2145,Z3591,Z5296⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5678 u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1470,Z2498,Z3886⟩,⟨⟨(R u68 Z580 68),Z5839,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1712,(R u117 Z2781 117),(R Z4384 u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z7136 u64 64) u128 128),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1971,(R (R Z3209 u122 122) u125 125),(R Z4718 u127 127)⟩,⟨⟨Z1090,(R (R Z7521 u64 64) u128 128),Z1090,Z1090⟩,(R u124 Z2285 124),Z3642,(R Z5383 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5396 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,(R (R Z7538 u64 64) u128 128),Z1101,Z1101⟩,Z2320,Z3677⟩,⟨⟨(R u65 Z213 65),Z5685,(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2505 u111 111) u128 128),(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u68 Z590 68),(R Z5852 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1741,(R Z2805 u86 86),Z4406⟩,⟨⟨Z864,(R (R Z7169 u64 64) u128 128),Z864,Z864⟩,Z1976,Z3331,(R Z5074 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5472 u91 91) u106 106) u127 127),Z35,Z35⟩,⟨(R u32 Z1184 32),(R (R Z7666 u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2362,Z3737⟩,⟨⟨(R u4 Z335 4),Z5730,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u78 Z1532 78),(R (R Z2610 u113 113) u122 122),(R Z4184 u86 86)⟩,⟨⟨(R u78 Z688 78),Z6797,(R u78 Z688 78),(R u78 Z688 78)⟩,(R u4 Z1828 4),(R Z2881 u64 64),(R Z4552 u127 127)⟩,⟨⟨(R Z915 u86 86),(R (R Z7264 u64 64) u128 128),(R Z915 u86 86),(R Z915 u86 86)⟩,(R Z2028 u111 111),Z3415,(R Z5140 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5549 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z7765 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u47 Z2404 47),Z3801⟩,⟨⟨(R u1 Z392 1),(R (R Z5785 u106 106) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1566,(R u53 Z2723 53),(R Z4254 u91 91)⟩,⟨⟨(R u15 Z707 15),(R (R Z6916 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u68 Z1864 68),(R u57 Z2928 57),(R Z4616 u107 107)⟩,⟨⟨(R u4 Z986 4),Z7402,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2073,Z3539,(R Z5176 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5586 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1363 u59 59),(R u47 Z2455 47),Z3873⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z5819,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,(R u32 Z1623 32),(R u53 Z2754 53),(R Z4326 u91 91)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z7026 u64 64) u128 128),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,Z1937,Z3158,(R Z4674 u115 115)⟩,⟨⟨(R u53 Z1030 53),(R (R Z7482 u64 64) u128 128),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2161,Z3613,Z5338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5417 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R (R Z7587 u64 64) u128 128),Z1154,Z1154⟩,(R (R Z2345 u111 111) u125 125),Z3696⟩,⟨⟨Z228,(R Z5697 u127 127),Z228,Z228⟩,(R (R Z1499 u89 89) u125 125),(R u57 (R u53 Z2524 53) 57),(R Z4146 u86 86)⟩,⟨⟨(R u78 Z632 78),(R (R Z5868 u115 115) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1764 u106 106),(R u53 Z2809 53),(R Z4418 u127 127)⟩,⟨⟨Z882,Z7184,Z882,Z882⟩,(R u47 Z1986 47),Z3351,(R (R (R Z5101 u86 86) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1215,(R (R Z7681 u64 64) u128 128),Z1215,Z1215⟩,Z2376,Z3749⟩,⟨⟨(R u4 Z347 4),(R (R Z5753 u106 106) u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R Z1548 u86 86) u96 96),(R Z2635 u59 59),Z4190⟩,⟨⟨(R u78 Z692 78),(R (R Z6847 u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u4 Z1836 4),Z2895,(R Z4562 u106 106)⟩,⟨⟨Z938,Z7279,Z938,Z938⟩,Z2036,Z3422,(R (R Z5155 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5554 u107 107) u115 115),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1302,Z7783,Z1302,Z1302⟩,(R u47 (R u15 Z2410 15) 47),Z3826⟩,⟨⟨(R u65 Z424 65),(R (R Z5791 u107 107) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1571,(R u53 Z2729 53),Z4282⟩,⟨⟨(R u15 Z711 15),Z6937,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u53 Z1891 53),(R u57 Z2953 57),Z4624⟩,⟨⟨(R u68 Z999 68),(R (R Z7433 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2081,Z3566,(R (R Z5189 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5664 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1395 32),(R u47 Z2461 47),Z3877⟩,⟨⟨(R u4 Z554 4),(R Z5827 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R u32 Z1632 32) u64 64),(R u53 Z2758 53),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z7044,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z1949,(R Z3182 u64 64),(R Z4692 u127 127)⟩,⟨⟨(R u117 Z1064 117),Z7502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u47 Z2207 47),Z3619,(R Z5363 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5430 u91 91) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R (R Z7611 u64 64) u128 128),Z1164,Z1164⟩,Z2349,Z3713⟩,⟨⟨(R Z254 u14 14),(R Z5715 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,(R u32 Z1504 32),Z2582,(R Z4162 u86 86)⟩,⟨⟨(R u78 Z680 78),Z6756,(R u78 Z680 78),(R u78 Z680 78)⟩,(R Z1813 u107 107),(R u53 Z2820 53),Z4490⟩,⟨⟨Z889,(R (R Z7201 u64 64) u128 128),Z889,Z889⟩,Z2009,Z3359,(R Z5107 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5493 u91 91) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1231 u86 86),(R (R Z7704 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R u78 Z2383 78),Z3776⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 (R u15 Z1556 15) 32),Z2689,(R Z4214 u106 106)⟩,⟨⟨(R u78 Z697 78),(R (R Z6880 u64 64) u128 128),(R u78 Z697 78),(R u78 Z697 78)⟩,(R u68 Z1851 68),Z2904,(R Z4574 u106 106)⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z7298,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2058,Z3491,(R (R Z5159 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5560,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1313,(R (R Z7814 u64 64) u128 128),Z1313,Z1313⟩,(R u47 Z2415 47),Z3833⟩,⟨⟨(R Z461 u14 14),(R (R Z5797 u107 107) u115 115),(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u117 Z2737 117),Z4298⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R (R Z6970 u64 64) u128 128),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,(R u117 Z1909 117),(R u124 (R u123 Z3087 123) 124),Z4644⟩,⟨⟨(R u68 Z1008 68),Z7453,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u57 Z2095 57),Z3575,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5672 u107 107),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1441 u91 91) u96 96),Z2491,Z3882⟩,⟨⟨(R u4 Z566 4),Z5833,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u65 Z1689 65),(R u53 Z2762 53),Z4376⟩,⟨⟨(R u78 Z799 78),Z7108,(R u78 Z799 78),(R u78 Z799 78)⟩,Z1963,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4704 u115 115)⟩,⟨⟨Z1082,Z7510,Z1082,Z1082⟩,(R Z2266 u60 60),Z3635,(R (R Z5377 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5456 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1177,(R (R Z7651 u64 64) u128 128),Z1177,Z1177⟩,Z2354,Z3727⟩,⟨⟨Z317,(R Z5721 u107 107),Z317,Z317⟩,(R u32 Z1511 32),Z2605,(R (R Z4172 u86 86) u115 115)⟩,⟨⟨(R u78 Z684 78),Z6785,(R u78 Z684 78),(R u78 Z684 78)⟩,Z1818,(R u117 Z2848 117),(R Z4510 u127 127)⟩,⟨⟨Z905,(R (R Z7256 u64 64) u128 128),Z905,Z905⟩,(R Z2024 u111 111),Z3378,(R (R Z5129 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5523 u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z7747 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u78 Z2390 78),Z3783⟩,⟨⟨(R u68 Z377 68),(R (R Z5767 u106 106) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 Z1560 32),(R u124 Z2709 124),(R Z4234 u115 115)⟩,⟨⟨(R u78 Z702 78),Z6901,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u68 Z1859 68),(R Z2910 u128 128),(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u4 Z978 4),Z7353,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2064,Z3527,(R Z5168 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5571 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z7836 u64 64) u128 128),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u47 (R u15 Z2419 15) 47),Z3854⟩,⟨⟨(R u15 Z505 15),(R (R Z5806 u107 107) u127 127),(R u15 Z505 15),(R u15 Z505 15)⟩,(R u32 Z1614 32),(R u117 Z2745 117),(R Z4310 u127 127)⟩,⟨⟨(R u15 Z719 15),Z7001,(R u15 Z719 15),(R u15 Z719 15)⟩,Z1924,(R u57 (R u53 Z3110 53) 57),Z4668⟩,⟨⟨(R u68 Z1015 68),(R (R Z7467 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2149,Z3593,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5679 u107 107) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1471,(R (R Z2501 u111 111) u128 128),(R Z4122 u86 86)⟩,⟨⟨(R u68 Z581 68),(R Z5842 u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1726,(R u117 Z2782 117),(R Z4388 u107 107)⟩,⟨⟨(R u65 Z840 65),Z7143,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1972,(R (R Z3233 u59 59) u64 64),(R Z4730 u127 127)⟩,⟨⟨Z1093,Z7527,Z1093,Z1093⟩,(R u124 Z2287 124),Z3644,(R (R Z5389 u107 107) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16432 ok16432)
