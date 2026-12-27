import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s39557 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293449) (lf 1153009475469443092) (lf 90119)) (node (lf 18144022421519) (lf 113258623778870) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150198964) (lf 9371756733043346669614) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 1022431474018287628) (lf 16980353229) (lf 16980353229))) (node (node (lf 1646761) (lf 3522871) (lf 1153040261929697302) (lf 1646761)) (node (lf 1368103) (lf 1035945571099918422) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 7896125296833490157620) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1022408385615937568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940559) (lf 3424633) (lf 1153042461624074272) (lf 14026940559)) (node (lf 34637770743823) (lf 837756396002263070) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301387) (lf 1035953265466703926) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718415) (lf 140752723607612) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 119855693643820) (lf 7010609525898806263864) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 918833285130780716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836805) (lf 9372081008709192351820) (lf 14832836805) (lf 14832836805)) (node (lf 8121147447) (lf 1153024868095590412) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335431) (lf 3227925) (lf 1153025968144105492) (lf 1335431)) (node (lf 88521357615255) (lf 139646432886791) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 837765196256067630) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523571231) (lf 1022424877082640398) (lf 8523571231) (lf 8523571231))) (node (node (lf 13624270987) (lf 3293509) (lf 7305766421785276301338) (lf 13624270987)) (node (lf 2751782949) (lf 1135032459349426276) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 8412697181293080428596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 1022421580024102948) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 3441023) (lf 1153025969217847332) (lf 10134659219)) (node (lf 131403384938639) (lf 837756400163045406) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 9298077849736501100602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153052362330144976) (lf 1022431477910601798) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10404369013426299748362) (lf 95666437537838) (lf 8560262128882793775160) (lf 10404369013426299748362)) (node (lf 3825655861) (lf 139646432886828) (lf 3825655861) (lf 3825655861)) (node (lf 5973401623) (lf 1135020364117508174) (lf 5973401623) (lf 5973401623)) (node (lf 13872496543863466033208) (lf 7231799294908138962958) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3227941) (lf 7674566193072293806102) (lf 1351813)) (node (lf 2214846481) (lf 102263642062906) (lf 2214846481) (lf 2214846481)) (node (lf 4228325409) (lf 963865985822670894) (lf 4228325409) (lf 4228325409)) (node (lf 827491) (lf 1022431474555158548) (lf 827491) (lf 827491))) (node (node (lf 43432789794827) (lf 3440987) (lf 7674638256163890004000) (lf 43432789794827)) (node (lf 15637749925) (lf 1144052852877934716) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 981886979388424246) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1022435873809694758) (lf 1859787) (lf 1859787))) (node (node (lf 12147925139) (lf 918821194328277022) (lf 1153025969352065062) (lf 12147925139)) (node (lf 11879702673) (lf 9298086841542593069086) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656526) (lf 981886981401952314) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023669) (lf 140753059471464) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868939) (lf 95666572296238) (lf 1153042463503122492) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 963883575726948396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 8486529214475047567450) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 8117288046444081840142) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598041) (lf 3457327) (lf 6936804516513626652694) (lf 598041)) (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 837768490630168628) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1022438071759241238) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842271574581174406) (lf 3391851) (lf 7674701306558673305632) (lf 7600842271574581174406)) (node (lf 837765199679471754) (lf 7527055295275178770462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197963) (lf 1026933971449659446) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1022421581366280248) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 1144001175697211422) (lf 1153024870511509552) (lf 7895918115861830975622)) (node (lf 1482805) (lf 9371972897029367824414) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 8043744298613848326220) (lf 5839151171) (lf 5839151171)) (node (lf 8389599349) (lf 6493974566855176880140) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832607393) (lf 1026919677798285319) (lf 1153040265822011472) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 1144034160575987756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820175514) (lf 9372081023002843512934) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1148555360443678910) (lf 8117423154432903200782) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 6936768486617095995412) (lf 286731)) (node (lf 2214846479) (lf 119855693643830) (lf 2214846479) (lf 2214846479)) (node (lf 4228341791) (lf 981880382318624814) (lf 4228341791) (lf 4228341791)) (node (lf 745503) (lf 140752723214348) (lf 745503) (lf 745503))) (node (node (lf 1812045835) (lf 3440955) (lf 6125039693076896153626) (lf 1812045835)) (node (lf 88858040197222780681601030) (lf 1144031962157006934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 1022421579755667488) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587985) (lf 3187075) (lf 6936768495413189017636) (lf 11879587985)) (node (lf 91277957943850287122169870) (lf 981871586225602590) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 126451891093558) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927441) (lf 1022431477373730878) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393365) (lf 125353386082348) (lf 1153024871048380472) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 1026919677798285356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449493) (lf 9298122896727891165262) (lf 16443449493) (lf 16443449493)) (node (lf 7986798679) (lf 1153042460281896972) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 3162391) (lf 5903651740395191353366) (lf 1597579)) (node (lf 105014166282391) (lf 927843786745823290) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911243935) (lf 8043699246124900122670) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523472927) (lf 1022438071222370318) (lf 8523472927) (lf 8523472927))) (node (node (lf 1155085) (lf 3227975) (lf 1153040262198132762) (lf 1155085)) (node (lf 3288670245) (lf 126452763656294) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 9371927873127721943092) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1022435873675477028) (lf 811051) (lf 811051))) (node (node (lf 14161207443) (lf 138547525812229) (lf 7969786164642314584102) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 7896125284738862252062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465167) (lf 8486430117691059191866) (lf 5436465167) (lf 5436465167)) (node (lf 1153052362061512880) (lf 140752723689542) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14698143899) (lf 837765197262700590) (lf 8117423179721670639676) (lf 14698143899)) (node (lf 66524279119897) (lf 981886979388424236) (lf 66524279119897) (lf 66524279119897)) (node (lf 5839052823) (lf 981902374564741206) (lf 5839052823) (lf 5839052823)) (node (lf 1040507) (lf 8559964868217642598414) (lf 1040507) (lf 1040507)))) (node (node (node (lf 188423) (lf 3211559) (lf 1153009475603660822) (lf 188423)) (node (lf 10805829785) (lf 1144016568389681159) (lf 10805829785) (lf 10805829785)) (node (lf 4094042145) (lf 981880384332185646) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 140752723279892) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 6936804522011184791584) (lf 81605370723237347941498886)) (node (lf 8560118009301034123428) (lf 918821190502809630) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 1135009369000722486) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 1022418282294476848) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1482901) (lf 963857190736281630) (lf 1153049059096592422) (lf 1482901)) (node (lf 3959857203) (lf 8486466131094915432478) (lf 3959857203) (lf 3959857203)) (node (lf 5436465229) (lf 9298185936127558189114) (lf 5436465229) (lf 5436465229)) (node (lf 2056439) (lf 6936615359831718608908) (lf 2056439) (lf 2056439))) (node (node (lf 12684894363) (lf 1144009971924451374) (lf 7969930293024530235454) (lf 12684894363)) (node (lf 94905178124557991190806554) (lf 1135020364117164076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 1035947769116541018) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 1153011674090078222) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1253511) (lf 3244337) (lf 8117396137233185439766) (lf 1253511)) (node (lf 55528894308389) (lf 1035941173053407310) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 1026919677798301748) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3539307) (lf 7305793446681575456800) (lf 2214731791)) (node (lf 33538393350157) (lf 9297942726354516951070) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1144027563506122806) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 990893079735795768) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 98964972404780) (lf 7305793455477668479024) (lf 1253401)) (node (lf 33538661720085) (lf 9372080983420424912926) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 9371909871923351961676) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 6789140486433576091660) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832607373) (lf 98965107179572) (lf 14832607373) (lf 14832607373)) (node (lf 8389107771) (lf 1144039658134208556) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 1022398488668962828) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 1153035863346249742) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 8117396136133673811988) (lf 548899)) (node (lf 2080595991) (lf 126452763508790) (lf 2080595991) (lf 2080595991)) (node (lf 8523341879) (lf 1135002771930923054) (lf 8523341879) (lf 8523341879)) (node (lf 1040463) (lf 1022401787338113038) (lf 1040463) (lf 1040463))) (node (node (lf 5033287691) (lf 3375425) (lf 6789140494130157486106) (lf 5033287691)) (node (lf 96218610196643) (lf 1135026961791287386) (lf 96218610196643) (lf 96218610196643)) (node (lf 118211393151171) (lf 8486430114392524308532) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257833) (lf 1022435873407041568) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 3416479) (lf 7010591500505180471332) (lf 1543675923)) (node (lf 105015240155303) (lf 1134993975837900830) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 139646433427510) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906709713) (lf 140752723623998) (lf 15906709713) (lf 15906709713))) (node (node (lf 14564139161) (lf 9060679724) (lf 7674728341350577111096) (lf 14564139161)) (node (lf 31339772698647) (lf 102258474139692) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679371776148) (lf 981897976518230094) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17114783959) (lf 7969660050658608447502) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 1153006177068728342) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 981886982274367546) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015844126878) (lf 7896134300734210031662) (lf 105015844126878) (lf 105015844126878)) (node (lf 729169) (lf 1022405086275698708) (lf 729169) (lf 729169))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 6789149504627947126816) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 1144040758250029158) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1035926878395613236) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731))) (node (node (lf 1220629) (lf 783713205641134110) (lf 7305739406784581795878) (lf 1220629)) (node (lf 1450033) (lf 918821193455861790) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 8043744288718243676218) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 140752723771472) (lf 958547) (lf 958547))) (node (node (lf 14698111115) (lf 963865986695086126) (lf 1153029269363392572) (lf 14698111115)) (node (lf 101716906541208) (lf 1135009369000722476) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441649815) (lf 9298185951520720978006) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 7010456380421731205134) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1237127) (lf 3326247) (lf 6789149499130388987926) (lf 1237127)) (node (lf 2617548835) (lf 981896878013235276) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969645944864) (lf 1026916380605972526) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280644) (lf 1022407285433204758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 113811198713999) (lf 3359079) (lf 7969822190140798730272) (lf 113811198713999)) (node (lf 3959808043) (lf 1026907583170314270) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 981896874993221686) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 1022431476434206768) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 1026907585385365534) (lf 7969822198936891752496) (lf 47832447049751)) (node (lf 3959840803) (lf 8412697169198452523038) (lf 3959840803) (lf 3959840803)) (node (lf 14027448525) (lf 9371981919621785370682) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419))) (node (node (lf 12684845197) (lf 918833288956182580) (lf 1153042463637340222) (lf 12684845197)) (node (lf 103916399648939) (lf 1035945568885194796) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869851) (lf 9372081016405773746266) (lf 6241869851) (lf 6241869851)) (node (lf 2089087) (lf 6936768483318561112078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253509) (lf 3391797) (lf 7305757412386998288406) (lf 1253509)) (node (lf 88255274414891845003001860) (lf 1135020364721520718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 1144013269854765108) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 1022421579353014298) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473613) (lf 3391859) (lf 8560181050895361425440) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 7600869293167915466782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 117655797940278) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 140752723574840) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 102263507337260) (lf 8560181059691454447664) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 963865983540641836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 9298140910026889052236) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 7231916387398939181068) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853200012) (lf 1144013270325116980) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094074925) (lf 138546787581996) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 1022407284762116108) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 7969669061156398088212) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 7969840197942238478356) (lf 1335429)) (node (lf 34636696838159) (lf 138547391594550) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 7896044228741662457902) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523571287) (lf 1022413881966198798) (lf 8523571287) (lf 8523571287))) (node (node (lf 11476770955) (lf 3547567) (lf 7010591495007622332442) (lf 11476770955)) (node (lf 1035920284480454790) (lf 1035953267547095140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 8043744285419708792884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1022408385884373028) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 3539325) (lf 8117396144929766834212) (lf 1812127763)) (node (lf 105015105904807) (lf 7896044219945569435678) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 8043699252721969889338) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248886993) (lf 1022435875822960708) (lf 17248886993) (lf 17248886993))) (node (node (lf 10404224882845061103626) (lf 139646903238700) (lf 7969930289725995352120) (lf 10404224882845061103626)) (node (lf 93696104703966975552176150) (lf 119852807667756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854576788) (lf 1026933972792016974) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306077785) (lf 6493929531958414721038) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 303109) (lf 3244315) (lf 6789122477532624715798) (lf 303109)) (node (lf 855771900802187406) (lf 1026922978682372154) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228358201) (lf 9371873826633658515502) (lf 4228358201) (lf 4228358201)) (node (lf 6241853473) (lf 1022418280415428628) (lf 6241853473) (lf 6241853473))) (node (node (lf 918813498284261508) (lf 3211601) (lf 6789194540624220913696) (lf 918813498284261508)) (node (lf 12416524455) (lf 139647037456504) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1022421580158320678) (lf 1958115) (lf 1958115))) (node (node (lf 1243022086067363844) (lf 86870344515614) (lf 7010609516003201613862) (lf 1243022086067363844)) (node (lf 3288703017) (lf 8043708244528061857822) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 9298122885732774887482) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007667) (lf 1044959922884509788) (lf 1007667) (lf 1007667))) (node (node (lf 102815008776331) (lf 1026916381478387758) (lf 8117504244514963456060) (lf 102815008776331)) (node (lf 12416516248) (lf 1026932871938015276) (lf 12416516248) (lf 12416516248)) (node (lf 1108004270019068054) (lf 9371981935014948159574) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 6936696425724523053070) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 204817) (lf 3457325) (lf 1153012774138593302) (lf 204817)) (node (lf 12013838499) (lf 1135019265344110668) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9371981913024715604014) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022424877619511318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198828687) (lf 3539303) (lf 7674692299359418548256) (lf 113811198828687)) (node (lf 12550791339) (lf 1144001175226777630) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1135019264605519926) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 140752723509296) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546408279848181766) (lf 1134993975837704197) (lf 7231970450385677025328) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 9371927861033094037534) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 7896134317226884448332) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 6936651388628737638412) (lf 1859763) (lf 1859763))) (node (node (lf 12684894357) (lf 963869285364187188) (lf 8560262136579375169606) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 1026940568519524396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 1144039658134372452) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061709118619886) (lf 7969822180245194080270) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1384593) (lf 3359031) (lf 7969849206241004863510) (lf 1384593)) (node (lf 1026913085091496068) (lf 981902375437156438) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15369576645) (lf 8486340042399976734772) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 1022438072027676698) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 3539315) (lf 8560226086891635212320) (lf 5436219409)) (node (lf 34637904994343) (lf 8486313008707584557086) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 1035947767908483126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958063) (lf 1022431477239513148) (lf 1958063) (lf 1958063))) (node (node (lf 3825475609) (lf 112159246352428) (lf 8560262124484747264048) (lf 3825475609)) (node (lf 103916265447589) (lf 1135002771930857516) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 9371972922318135263308) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7674674273965792755724) (lf 2023543) (lf 2023543))) (node (node (lf 18144022454295) (lf 102258474139655) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107381) (lf 7896017207143898185774) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1022420478901846028) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 6789122476433113088020) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 6789140490831622602772) (lf 155655)) (node (lf 34636831121431) (lf 113258757996598) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 837765192095285294) (lf 1564735) (lf 1564735)) (node (lf 745559) (lf 1022435872064864268) (lf 745559) (lf 745559))) (node (node (lf 7379454317793767374980) (lf 3178809) (lf 1153042460952985622) (lf 7379454317793767374980)) (node (lf 56628540153895) (lf 117656804851798) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151012419) (lf 8043699249423435006004) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755017) (lf 1022413883174158368) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 3449251) (lf 1153049058693939232) (lf 10805715085)) (node (lf 34637770711055) (lf 918821190502891550) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 125352379449398) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 140754334220348) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 119852807585799) (lf 7674692312553558081592) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 927840484519739436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482329) (lf 8043744299713359953998) (lf 16443482329) (lf 16443482329)) (node (lf 8523800679) (lf 8117423153333391573004) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1153029266679037972) (lf 1597575)) (node (lf 88521357615247) (lf 139647037456438) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638307647519) (lf 9297996778346138517550) (lf 34638307647519) (lf 34638307647519)) (node (lf 8523538511) (lf 1022425976594284558) (lf 8523538511) (lf 8523538511))) (node (node (lf 11476885643) (lf 3342661) (lf 7969849208440028119066) (lf 11476885643)) (node (lf 3288670247) (lf 1144039658604183652) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 8486484157588052852788) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1022424878559035428) (lf 909411) (lf 909411))) (node (node (lf 10403094675) (lf 3473791) (lf 1153042461892509732) (lf 10403094675)) (node (lf 131404458745999) (lf 9297996769550045495326) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 1153052362330144944) (lf 1022435875957178438) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671579283) (lf 95661135872007) (lf 1153040264211398712) (lf 10671579283)) (node (lf 66524279136309) (lf 918836583665713196) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 1144027563506466894) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 7305586271203111387150) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1613957) (lf 3260709) (lf 7969714098252183502870) (lf 1613957)) (node (lf 270367) (lf 1135009369605242938) (lf 270367) (lf 270367)) (node (lf 4228259873) (lf 9298122879135705120814) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 1022435872601735188) (lf 843875) (lf 843875))) (node (node (lf 43433863667727) (lf 3490139) (lf 7969786161343779700768) (lf 43433863667727)) (node (lf 12416589993) (lf 810734797835304990) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1026922976333217846) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1022438072832983078) (lf 1859755) (lf 1859755))) (node (node (lf 12147957909) (lf 927828393583034398) (lf 1153030367398641702) (lf 12147957909)) (node (lf 97318457376912) (lf 9371873817837565493278) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071971074416623758) (lf 9298140900131284402234) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007267) (lf 5534662810227242549260) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 1135002772535476270) (lf 1153049060572987452) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 981897974504865836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 1026940569861783642) (lf 8120901719) (lf 8120901719)) (node (lf 141304224719069) (lf 8560009904213916385294) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 598057) (lf 3522863) (lf 7010591492808599076886) (lf 598057)) (node (lf 1351717) (lf 981897977390645326) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 927840484519755828) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1044959918186889238) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574514024582) (lf 3441003) (lf 7969849211738563002400) (lf 7600842271574514024582)) (node (lf 24741897609229) (lf 7895990176750040891422) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1035941170838618166) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 1022424879901212728) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 1144001175831429150) (lf 7969849220534656024624) (lf 963853893275631750)) (node (lf 33538930286629) (lf 1035914783767707678) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151123) (lf 8412679180088710447180) (lf 5839151123) (lf 5839151123)) (node (lf 8121131109) (lf 6789122472035066576908) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684796045) (lf 1035926879268028468) (lf 1153042464845299792) (lf 12684796045)) (node (lf 1548349) (lf 1035953265466703916) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 1144052852273938552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067261) (lf 1153025967741452302) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 7969786154746709934100) (lf 548875)) (node (lf 4228128799) (lf 119852807667719) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 1026916379263418414) (lf 8523341883) (lf 8523341883)) (node (lf 712783) (lf 140754333827084) (lf 712783) (lf 712783))) (node (node (lf 2885787659) (lf 3473723) (lf 6789122479731647971354) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 1035947769988956250) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 1022424878290599968) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14027071633) (lf 3219847) (lf 7010555471708161441828) (lf 14027071633)) (node (lf 91277957943850287122137102) (lf 1026907583170396190) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 1135033558256894006) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936145) (lf 1022435875420307518) (lf 17248936145) (lf 17248936145))) (node (node (lf 14563877013) (lf 126452763508780) (lf 7969849224932702535736) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 98964099989548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482309) (lf 9371909873022863589454) (lf 16443482309) (lf 16443482309)) (node (lf 7986798647) (lf 5534689832924518449166) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335443) (lf 3211543) (lf 6789095455934860443670) (lf 1335443)) (node (lf 105014166282383) (lf 927843786880041018) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866543) (lf 918829989548884014) (lf 140200551866543) (lf 140200551866543)) (node (lf 761945) (lf 1044959917650018318) (lf 761945) (lf 761945))) (node (node (lf 42334217707533) (lf 3260743) (lf 1153042461221421082) (lf 42334217707533)) (node (lf 3825541157) (lf 126452897874022) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1026919679140855860) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1022438072698765348) (lf 614443) (lf 614443))) (node (node (lf 12013756563) (lf 139647037456389) (lf 1153018272770555942) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 8043699237328807100446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302181903) (lf 927843785873408058) (lf 5302181903) (lf 5302181903)) (node (lf 1153051262549885104) (lf 1022435876628267088) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12550627475) (lf 918829990421299246) (lf 1153025970828460092) (lf 12550627475)) (node (lf 8120639529) (lf 1026922976333217836) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 9298140915524447191126) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 1153003977508569102) (lf 1007707) (lf 1007707)))) (node (node (node (lf 319495) (lf 3227943) (lf 6789140491931134230550) (lf 319495)) (node (lf 10805829777) (lf 1144016568994218042) (lf 10805829777) (lf 10805829777)) (node (lf 3825606689) (lf 9298140893534214635566) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 140754333892628) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590043142) (lf 3391845) (lf 7010591498306157215776) (lf 81605370723245044590043142)) (node (lf 1400875) (lf 927828389891768350) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1144016568389681206) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1022420481317765168) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 981871589111578654) (lf 6936804530807277813808) (lf 1237015)) (node (lf 3557187603) (lf 963857189729648670) (lf 3557187603) (lf 3557187603)) (node (lf 5436448841) (lf 9371972912422530613306) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 1152999579327774732) (lf 2023651) (lf 2023651))) (node (node (lf 14832378011) (lf 98964972421172) (lf 1153035866567475262) (lf 14832378011)) (node (lf 105016045559987) (lf 1144027563506122796) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384921) (lf 9298194960918998990938) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 6936723447322287325198) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1384583) (lf 3260721) (lf 1153022669743390742) (lf 1384583)) (node (lf 55528894341157) (lf 113258624122958) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 1035926877187260468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3285391) (lf 7674728328156437577760) (lf 3288473615)) (node (lf 33538124849165) (lf 9371729702649489375262) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 981902372551442486) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 1022438074040942648) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 98965106622508) (lf 8117450194722365145136) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 810743593928343596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794259) (lf 8412697194487219961932) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 1153011673955860492) (lf 7852564533) (lf 7852564533))) (node (node (lf 846764701211852940) (lf 1135006071070359604) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064504365) (lf 126451891093548) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369947) (lf 1022399588180606988) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 1153040261392826382) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 1153022669609173012) (lf 77978150488493595035746308)) (node (lf 34636696870927) (lf 126452897726518) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 1144009971319881774) (lf 4228243487) (lf 4228243487)) (node (lf 647199) (lf 1022405085873045518) (lf 647199) (lf 647199))) (node (node (lf 2885902347) (lf 3408193) (lf 6789194537325686030362) (lf 2885902347)) (node (lf 127005338427555) (lf 1135026961925505114) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 927840487338524724) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 1022438072430329888) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812111379) (lf 3441021) (lf 7305739405685070168100) (lf 1812111379)) (node (lf 97318524477583) (lf 1144001175226859550) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1144052852273938486) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919761) (lf 140754334236734) (lf 17248919761) (lf 17248919761))) (node (node (lf 1269787) (lf 138547391594540) (lf 8117450199120411656248) (lf 1269787)) (node (lf 34638307581975) (lf 112155286749228) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854691476) (lf 9298140911126400680014) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577781975) (lf 1153002877996924942) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3326231) (lf 6051252714582900473878) (lf 1089541)) (node (lf 105014031999119) (lf 981886979388424199) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044462) (lf 8043708253324154880046) (lf 139650796044462) (lf 139650796044462)) (node (lf 729121) (lf 1022407285298987028) (lf 729121) (lf 729121))) (node (node (lf 9887797121270128132100) (lf 3490125) (lf 7010510433512864399392) (lf 9887797121270128132100)) (node (lf 7046897705) (lf 138547391594616) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 9371981916323250487348) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429))) (node (node (lf 1243006692703223812) (lf 810734797835190277) (lf 7969822193439333613606) (lf 1243006692703223812)) (node (lf 3288719405) (lf 9298077834343338311710) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 8412679170193105797178) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 1022438076188426328) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 963865986829303854) (lf 7969885255928744820796) (lf 14698373275)) (node (lf 12416614568) (lf 1144016568389681196) (lf 12416614568) (lf 12416614568)) (node (lf 135804250415255) (lf 9371972927815693402198) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 1153006176531857422) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1368199) (lf 3375405) (lf 6936723451720333836310) (lf 1368199)) (node (lf 2886000675) (lf 1026932874152804428) (lf 2886000675) (lf 2886000675)) (node (lf 1441185969377509408) (lf 9298185929530488422446) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280612) (lf 1022408384944848918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 96217938911371) (lf 3408231) (lf 8117396142730743578656) (lf 96217938911371)) (node (lf 3959775267) (lf 1035914782559272990) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 1026932871938015286) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 1022435874480783408) (lf 8389501005) (lf 8389501005))) (node (node (lf 84022336846697872777953286) (lf 1026907583170199559) (lf 8117396151526836600880) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 8486484145493424947230) (lf 3959840787) (lf 3959840787)) (node (lf 114912858316945) (lf 1135009369001230394) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 7969660049559096819724) (lf 2056403) (lf 2056403))) (node (node (lf 14832328845) (lf 918833289090400308) (lf 1153049060707205182) (lf 14832328845)) (node (lf 105015911276715) (lf 117655797940268) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398278171) (lf 9298194966416557129828) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544902529086) (lf 1153018271159943182) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384581) (lf 3424565) (lf 7969840199041750106134) (lf 1384581)) (node (lf 125905424130211) (lf 1135020364855738446) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758931139) (lf 7527109350565335220276) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 1022424877887946778) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3424627) (lf 1153030366995988512) (lf 5435957261)) (node (lf 90673421238057828838834188) (lf 7896017198347805163550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 1135024762163740726) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958119) (lf 1022421581634715708) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 102258474057735) (lf 1153030368069730352) (lf 2214797333)) (node (lf 103916265447603) (lf 981880382318559276) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 9371927886321861476428) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 1153018271025725452) (lf 2007269) (lf 2007269))) (node (node (lf 990895282450497676) (lf 1144013269854748679) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8389107765) (lf 139646433427500) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 1022408384273760268) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 5903651739295679725588) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 8560136008302017871892) (lf 1597573)) (node (lf 2080563215) (lf 138547525812278) (lf 2080563215) (lf 2080563215)) (node (lf 34638576148511) (lf 8043618181331607306286) (lf 34638576148511) (lf 34638576148511)) (node (lf 6107619359) (lf 1022418280012775438) (lf 6107619359) (lf 6107619359))) (node (node (lf 13624254603) (lf 3178821) (lf 8117396139432208695322) (lf 13624254603)) (node (lf 1035923583082487942) (lf 1035953267681312868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 963869284357554228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1022413883442593828) (lf 893027) (lf 893027))) (node (node (lf 3422740499) (lf 3359103) (lf 1153022670682914852) (lf 3422740499)) (node (lf 96218744414351) (lf 8043618172535514284062) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 8412634134196832010298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248886961) (lf 1022438074846249028) (lf 17248886961) (lf 17248886961))) (node (node (lf 10404368998033136959498) (lf 139646432804871) (lf 8117504242315940200504) (lf 10404368998033136959498)) (node (lf 93696104730989123407757334) (lf 125351036895276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 9298185947122674466894) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 6789077437138304417806) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3277083) (lf 6936696430122569564182) (lf 565253)) (node (lf 855771900802154638) (lf 1035930177802911802) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228358193) (lf 8043744282121173909550) (lf 4228358193) (lf 4228358193)) (node (lf 6241787937) (lf 1022420479438716948) (lf 6241787937) (lf 6241787937))) (node (node (lf 1171471) (lf 3342673) (lf 6936768493214165762080) (lf 1171471)) (node (lf 15637749927) (lf 1144052852273938437) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 918836583665713206) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 1022424878693253158) (lf 2056431) (lf 2056431))) (node (node (lf 10268876947) (lf 86870478733342) (lf 1153024869840420902) (lf 10268876947)) (node (lf 3288702993) (lf 8412643126002923978782) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656582) (lf 9371909862027747311674) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811059) (lf 140752253116508) (lf 811059) (lf 811059))) (node (node (lf 120407194820747) (lf 1035923580733145134) (lf 1153035866433257532) (lf 120407194820747)) (node (lf 101716906541208) (lf 112158239719468) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 1135024762164019286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 7231844330904412749838) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335889) (lf 3522861) (lf 6789194535126662774806) (lf 335889)) (node (lf 11476983971) (lf 1144026464464650316) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 1135002771931463726) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229124) (lf 1022425977131155478) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6420178585566483398790) (lf 3211625) (lf 7969840204539308245024) (lf 6420178585566483398790)) (node (lf 11745452171) (lf 6641611579735509680158) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1144026463994478646) (lf 13758980235) (lf 13758980235)) (node (lf 2072813) (lf 140754334122032) (lf 2072813) (lf 2072813))) (node (node (lf 118208171548823) (lf 1134993976442454046) (lf 7674692308155511570480) (lf 118208171548823)) (node (lf 12550824099) (lf 8486529181489698734110) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 8043708269816829296716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 1153003977374351372) (lf 1728691) (lf 1728691))) (node (node (lf 14832378005) (lf 981883683739484212) (lf 1153040265150922822) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 1035947767908483116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 9372081021903331885156) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106302) (lf 8117396132835138928654) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646737) (lf 3408183) (lf 8117423158830949711894) (lf 1646737)) (node (lf 8412526037914533249156) (lf 981902375571374166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 837768494790950964) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 140752723329050) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731956877) (lf 3252619) (lf 1153035864554209312) (lf 9731956877)) (node (lf 26941189316623) (lf 810734802398773278) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 119854821228598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 1022435875286089788) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 113258623778860) (lf 1153040263674527792) (lf 5972959257)) (node (lf 103916265447573) (lf 1144009971319816236) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836819) (lf 9298194953222417596492) (lf 14832836819) (lf 14832836819)) (node (lf 8523817079) (lf 7969822179145682452492) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022454287) (lf 102263641554998) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 8043591159733843034158) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 1022421578413490188) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548871) (lf 3178765) (lf 6936714443421567451156) (lf 548871)) (node (lf 2214846487) (lf 117656804573238) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 918829986595913774) (lf 4228341815) (lf 4228341815)) (node (lf 745551) (lf 1022438071088152588) (lf 745551) (lf 745551))) (node (node (lf 1138699) (lf 3359035) (lf 1153049058022850582) (lf 1138699)) (node (lf 56628540137507) (lf 1135024762768031830) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 8412634130898297126964) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 1022418281220735008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 3473785) (lf 6789149506826970382372) (lf 11879456909)) (node (lf 91276186993368266130636814) (lf 927828389891850270) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 1135032458745249846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 1022424880303865918) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 119855827861548) (lf 7969840217733447778360) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 963869282075574316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832836757) (lf 8412679181188222074958) (lf 14832836757) (lf 14832836757)) (node (lf 8523800663) (lf 1153025967607234572) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204363) (lf 3293461) (lf 1153040261795479572) (lf 1204363)) (node (lf 105014166282395) (lf 918836587491065914) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672815) (lf 9371783754641110941742) (lf 69823216672815) (lf 69823216672815)) (node (lf 5839118367) (lf 1022431474152505358) (lf 5839118367) (lf 5839118367))) (node (node (lf 13624369291) (lf 3162439) (lf 8117423161029972967450) (lf 13624369291)) (node (lf 3825541159) (lf 1144039658134208519) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 981883682867068980) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1022425978070679588) (lf 909387) (lf 909387))) (node (node (lf 10403111059) (lf 3539327) (lf 6789194543922755797030) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 9371783745845017919518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465223) (lf 7896134307331279798330) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469257216176) (lf 1022438074980466758) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10671579275) (lf 95666571755566) (lf 8560280143281303289912) (lf 10671579275)) (node (lf 8120639543) (lf 927843783054671916) (lf 8120639543) (lf 8120639543)) (node (lf 5839151127) (lf 9372081009808703979598) (lf 5839151127) (lf 5839151127)) (node (lf 13872496542763149099064) (lf 7969669057857863204878) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8117288050842128351254) (lf 1105927)) (node (lf 270361) (lf 1135009369739460666) (lf 270361) (lf 270361)) (node (lf 4094107697) (lf 9371909855430677545006) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 1022438071625023508) (lf 1876195) (lf 1876195))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 8117360113933724549152) (lf 81604190059559036492267526)) (node (lf 15637815465) (lf 86865042833438) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1035930175722176566) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363))) (node (node (lf 1253525) (lf 927828393717252126) (lf 8560262118987189125158) (lf 1253525)) (node (lf 1466419) (lf 8043744273325080887326) (lf 1466419) (lf 1466419)) (node (lf 1071970524325265550) (lf 9371927876426256826426) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 5903597691702104670220) (lf 2007251) (lf 2007251))) (node (node (lf 10805797013) (lf 1135002772669693998) (lf 8117459209618201296958) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 1026933971449659436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 9298185953719744233562) (lf 8120901705) (lf 8120901705)) (node (lf 141304224653533) (lf 1153009475066789902) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 7305739397988488773654) (lf 79791760605869320014184452)) (node (lf 55528894275619) (lf 981897977524863054) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 963869282075590708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1022405086678351898) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3457387) (lf 8117423164328507850784) (lf 1187857)) (node (lf 33538393350181) (lf 8412499010814847860766) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 113257751363638) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1022425979412856888) (lf 1957999) (lf 1957999))) (node (node (lf 963857191877664902) (lf 95666437472300) (lf 8117423173124600873008) (lf 963857191877664902)) (node (lf 33538930286613) (lf 1134993975838441502) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 963882478497087564) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 8117288045344570212364) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832279693) (lf 1035926879402246196) (lf 1153042465382170712) (lf 14832279693)) (node (lf 4094124085) (lf 125352379449388) (lf 4094124085) (lf 4094124085)) (node (lf 1126020317460381850) (lf 124805308178464) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249059068) (lf 1153030365788028942) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 1153018271562596372) (lf 286739)) (node (lf 17044242358287) (lf 119855827861558) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 1035923578652377134) (lf 4228309039) (lf 4228309039)) (node (lf 1040471) (lf 1022398488803180558) (lf 1040471) (lf 1040471))) (node (node (lf 5033271307) (lf 3522875) (lf 7010483408616565243930) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 1035947770123173978) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 7896134304032744914996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 1022425977802244128) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027202705) (lf 3375485) (lf 7231916400593078714404) (lf 14027202705)) (node (lf 97318524510375) (lf 1035914782559354910) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301325) (lf 1144040757645852726) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040730801) (lf 1022438074443595838) (lf 16040730801) (lf 16040730801))) (node (node (lf 12416458905) (lf 126452897726508) (lf 8117423177522647384120) (lf 12416458905)) (node (lf 34638441930791) (lf 1135006070465789996) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832672917) (lf 8412697195586731589710) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 5903624714399380570126) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3227927) (lf 7010456384819777716246) (lf 1597587)) (node (lf 87421577519247) (lf 963872583899070522) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866527) (lf 9298077843139431333934) (lf 140200551866527) (lf 140200551866527)) (node (lf 761937) (lf 140752723230734) (lf 761937) (lf 761937))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 6789140497428692369440) (lf 9887652990688889487364)) (node (lf 7046766629) (lf 1135033558995271782) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 9298185932829023305780) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161240211) (lf 86864371630087) (lf 6936804525309719674918) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 8412634118803669221406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 9298086856935755857978) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974965) (lf 1022438075651555408) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 918829990555516974) (lf 7969876248729490063420) (lf 14698111123)) (node (lf 8120639513) (lf 1035930175722176556) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 9371927891819419615318) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 5903651735997144842254) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3260711) (lf 6936714444521079078934) (lf 581639)) (node (lf 88521290481808) (lf 927853682350473292) (lf 88521290481808) (lf 88521290481808)) (node (lf 1441185969646010416) (lf 9371927869829187059758) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876069) (lf 1022401787874983958) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044522893318) (lf 3424613) (lf 7231952427191074488352) (lf 81605370723245044522893318)) (node (lf 3154485291) (lf 963857187447603230) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 927853678659469366) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 1022421580829409328) (lf 8389501029) (lf 8389501029))) (node (node (lf 30238650343447) (lf 981871589245796382) (lf 7010591507102250238000) (lf 30238650343447)) (node (lf 3959873587) (lf 9298122870339612098590) (lf 3959873587) (lf 3959873587)) (node (lf 5436448785) (lf 1035930176930496570) (lf 5436448785) (lf 5436448785)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 12684845205) (lf 98965106638900) (lf 8117540274411494113342) (lf 12684845205)) (node (lf 105016045559979) (lf 981902372551442476) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311374549144) (lf 1135026961187274842) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345000124) (lf 1153012773601722382) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1646727) (lf 3309873) (lf 7010609507207108591638) (lf 1646727)) (node (lf 88253503491431971867082756) (lf 113257751363591) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 98964100005940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1022418280818081818) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3482023) (lf 8560172043696106668064) (lf 5435957263)) (node (lf 59926403915789) (lf 810734797969588254) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688525) (lf 1026938369496236086) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 1044959920468590648) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 8925921324) (lf 8560172052492199690288) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 95661135872044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728707) (lf 8486484170782192386124) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 1153012773467504652) (lf 16980549861) (lf 16980549861))) (node (node (lf 990879889287708812) (lf 1135006071204577332) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723570860085) (lf 1135033558256893996) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1022401787203895308) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 1153042460416114702) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 7231970434992514236436) (lf 1138821)) (node (lf 2080595983) (lf 8926462006) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 7527109347266800336942) (lf 8523341871) (lf 8523341871)) (node (lf 1040415) (lf 1022407284896333838) (lf 1040415) (lf 1040415))) (node (node (lf 9597722763) (lf 3440961) (lf 1153018271965249562) (lf 9597722763)) (node (lf 783718705347707014) (lf 1144034161046044762) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 9298086853637220974644) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 1044959918857977888) (lf 15638241449) (lf 15638241449))) (node (node (lf 3422724115) (lf 3473789) (lf 7674674287159932289060) (lf 3422724115)) (node (lf 105015240155279) (lf 7527109338470707314718) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 7600977394952135344186) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248919729) (lf 1022425980218163268) (lf 17248919729) (lf 17248919729))) (node (node (lf 50031738740763) (lf 138547525812268) (lf 7969885253729721565240) (lf 50031738740763)) (node (lf 93696104730989123407855654) (lf 113254932594732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070428668052) (lf 9371927887421373104206) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139654554501334) (lf 5682272792713718054926) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 106501) (lf 3162395) (lf 6125039690877872898070) (lf 106501)) (node (lf 720663361889681550) (lf 981886982408585274) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139650796044446) (lf 8486430111093989425198) (lf 139650796044446) (lf 139650796044446)) (node (lf 663585) (lf 1022408384810631188) (lf 663585) (lf 663585))) (node (node (lf 9887797121270329483268) (lf 3457359) (lf 8560036935707285307424) (lf 9887797121270329483268)) (node (lf 11342766245) (lf 138547525812344) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1135006070466347060) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 828753599156125734) (lf 1941707) (lf 1941707))) (node (node (lf 10182836929063844724740) (lf 810734803271188510) (lf 8117396146029278461990) (lf 10182836929063844724740)) (node (lf 3288719401) (lf 9371864810638310735902) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 8486466146488078221370) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 1044959922616074328) (lf 974947) (lf 974947))) (node (node (lf 102815008776339) (lf 981880385204600878) (lf 1153030368875036732) (lf 102815008776339)) (node (lf 12416614552) (lf 963882476215304236) (lf 12416614552) (lf 12416614552)) (node (lf 1108004270019068102) (lf 1035945570093285462) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 6493974567954688507918) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1630343) (lf 3391789) (lf 7010510428015306260502) (lf 1630343)) (node (lf 11208532131) (lf 112159112495180) (lf 11208532131) (lf 11208532131)) (node (lf 1441184869865881632) (lf 9371972905825460846638) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 1022413882503069718) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113810124955787) (lf 3424615) (lf 1153022670414479392) (lf 113810124955787)) (node (lf 3959775243) (lf 86869472018462) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 1035940071326974006) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 1022438073504071728) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 86870345056286) (lf 1153022671488221232) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 981871588239163422) (lf 12550840499) (lf 12550840499)) (node (lf 14027448521) (lf 1144016568390189114) (lf 14027448521) (lf 14027448521)) (node (lf 2056371) (lf 1153002877862707212) (lf 2056371) (lf 2056371))) (node (node (lf 14832607387) (lf 927840488210939956) (lf 1153042464039993412) (lf 14832607387)) (node (lf 105015911276699) (lf 1135024762163740716) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107586587) (lf 9371981942711529554020) (lf 6107586587) (lf 6107586587)) (node (lf 141304358953199) (lf 6936804512115580141582) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1646725) (lf 3473717) (lf 8560136009401529499670) (lf 1646725)) (node (lf 125906229436579) (lf 1144027563976278094) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 7600896326860307644468) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 1022425977399590938) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 3473779) (lf 7969930276531855818784) (lf 3288604689)) (node (lf 1433647) (lf 8043591150937750011934) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1144031961552699446) (lf 51132458639373) (lf 51132458639373)) (node (lf 2089199) (lf 1022424880169648188) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 102263641554988) (lf 1153035865627951152) (lf 3825410069)) (node (lf 101716973740197) (lf 1026916379263352876) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1026932873280389196) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 6936804511016068513804) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853150860) (lf 1144013270459334708) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8389107757) (lf 1144052852273938476) (lf 8389107757) (lf 8389107757)) (node (lf 1810651) (lf 1022413881831981068) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 6125039689778361270292) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1153024868632461332) (lf 1138823)) (node (lf 4228112407) (lf 139646432886789) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 8412553062806469427246) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523571279) (lf 1022420479036063758) (lf 8523571279) (lf 8523571279))) (node (node (lf 10403045515) (lf 3195205) (lf 1153022670011826202) (lf 10403045515)) (node (lf 1035923583015338118) (lf 125353252028516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 1022418281489170468) (lf 1007725) (lf 1007725))) (node (node (lf 5570224147) (lf 3383707) (lf 7674692301558441803812) (lf 5570224147)) (node (lf 105015105904783) (lf 8412553054010376405022) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 8486421110491804434490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638077617) (lf 1044959921273897028) (lf 15638077617) (lf 15638077617))) (node (node (lf 10404369013426501148690) (lf 139647037456428) (lf 1153035866164822072) (lf 10404369013426501148690)) (node (lf 93696104730988573316399126) (lf 8053506092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 9371972923417646891086) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164312) (lf 6936651389728249266190) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1155205) (lf 3178789) (lf 7010483406417541988374) (lf 1155205)) (node (lf 855771350710796430) (lf 1035930177937129530) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228358177) (lf 8412679163596036030510) (lf 4228358177) (lf 4228358177)) (node (lf 5973352481) (lf 1022424877485293588) (lf 5973352481) (lf 5973352481))) (node (node (lf 25840603766799) (lf 3359067) (lf 7010555469509138186272) (lf 25840603766799)) (node (lf 11879653541) (lf 1144052852743716988) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 927843783054671926) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1022425978204897318) (lf 1958091) (lf 1958091))) (node (node (lf 12147925139) (lf 837756401035460638) (lf 7969849215037097885734) (lf 12147925139)) (node (lf 11215841098488869093392) (lf 8486430102297896402974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 936862535504150670) (lf 8412697184591615311930) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 679987) (lf 140752723869788) (lf 679987) (lf 679987))) (node (node (lf 120409073901723) (lf 1035923580867362862) (lf 8117540273311982485564) (lf 120409073901723)) (node (lf 1531963) (lf 1135019264605519916) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 1144031961552978006) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675216444) (lf 7674566188674247294990) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 598033) (lf 3408175) (lf 6936768487716607623190) (lf 598033)) (node (lf 12013854883) (lf 1144026464598868044) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1144009971320422446) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1022431474689376278) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600770206283894702214) (lf 3309929) (lf 8117414157129253093408) (lf 7600770206283894702214)) (node (lf 12550758563) (lf 783713200205316126) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 963883575726948406) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 846777891659677752) (lf 1941709) (lf 1941709))) (node (node (lf 118208171532435) (lf 1134993975837704199) (lf 7969840213335401267248) (lf 118208171532435)) (node (lf 12550824083) (lf 1026907584512950302) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 927853681478058060) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 6493947545257412608012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684894349) (lf 981883683873701940) (lf 1153042464174211142) (lf 12684894349)) (node (lf 9224227824150619963546) (lf 119854821228588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820241098) (lf 1135033558257041510) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153061709118619838) (lf 1153022669206519822) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1384601) (lf 3424567) (lf 1153025968278323222) (lf 1384601)) (node (lf 1026919682161262724) (lf 1026938371710943318) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 9297996781644673400884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 140754333941786) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715087) (lf 3375481) (lf 8117540257918819696672) (lf 10805715087)) (node (lf 61026184060967) (lf 9297969747952281223198) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 1135026961187029046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 1022438074309378108) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 117656670355500) (lf 1153042462697816112) (lf 5973155865)) (node (lf 101716973625493) (lf 98959670804524) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1135019264605880396) (lf 14564352149) (lf 14564352149)) (node (lf 8121147495) (lf 8117396131735627300876) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121435) (lf 112159112134710) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091067) (lf 810743598491795502) (lf 16980091067) (lf 16980091067)) (node (lf 1810637) (lf 1022424876948422668) (lf 1810637) (lf 1810637)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155659) (lf 3195149) (lf 1153011674492731412) (lf 155659)) (node (lf 34636831121423) (lf 119852807667717) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341807) (lf 963865983540707374) (lf 4228341807) (lf 4228341807)) (node (lf 1040475) (lf 1044959917515800588) (lf 1040475) (lf 1040475))) (node (node (lf 1006739467) (lf 3391803) (lf 6051252716781923729434) (lf 1006739467)) (node (lf 56628540203047) (lf 1135024762902249558) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 918833288083767348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1022420480244023328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 3539321) (lf 6789194542823244169252) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 963857187447685150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1144039658134208566) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248936169) (lf 1022425979815510078) (lf 17248936169) (lf 17248936169))) (node (node (lf 10805780629) (lf 125353251864620) (lf 8117414170323392626744) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 981883680853491756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564237461) (lf 963883578008715342) (lf 14564237461) (lf 14564237461)) (node (lf 8523800631) (lf 1153040261258608652) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335435) (lf 3326229) (lf 1153042460818767892) (lf 1335435)) (node (lf 88521357582479) (lf 918836587625283642) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216607263) (lf 7896125293534955274286) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523538463) (lf 1022435872199081998) (lf 8523538463) (lf 8523538463))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 1153025968546758682) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 9298140896832749518900) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1022431475628900388) (lf 909355) (lf 909355))) (node (node (lf 12013723795) (lf 8925839367) (lf 6936768496512700645414) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 7600977379558972555294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 8043708259921224646714) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362329948336) (lf 1044959921408114758) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12550660251) (lf 837765197128482862) (lf 1153042463234687032) (lf 12550660251)) (node (lf 8120639541) (lf 963872580610506796) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 8412697199984778100822) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 8117243010447808053262) (lf 1024123) (lf 1024123)))) (node (node (node (lf 122887) (lf 3162407) (lf 8560009908611962896406) (lf 122887)) (node (lf 270353) (lf 1144016568860000314) (lf 270353) (lf 270353)) (node (lf 4094107681) (lf 8412697177994545545262) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 1044959918052671508) (lf 1892579) (lf 1892579))) (node (node (lf 81605370651179753903570950) (lf 3490145) (lf 1153018272367902752) (lf 81605370651179753903570950)) (node (lf 15637881001) (lf 837756396002181150) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 102262634922038) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 140752723427366) (lf 1663147) (lf 1663147))) (node (node (lf 12147957909) (lf 963857190602063902) (lf 1153042462026727462) (lf 12147957909)) (node (lf 3691421747) (lf 8412679154799943008286) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 8486529196882861523002) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 6493893502061884063756) (lf 2007219) (lf 2007219))) (node (node (lf 10805797005) (lf 1144009971790233646) (lf 1153030369009254462) (lf 10805797005)) (node (lf 94905178115550791936065562) (lf 113257751363628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901657) (lf 9371972930014716657754) (lf 8120901657) (lf 8120901657)) (node (lf 141304224522429) (lf 6789140487533087719438) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1187975) (lf 3211569) (lf 7969822184643240591382) (lf 1187975)) (node (lf 29140078370853) (lf 1026933973664432206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 981883680853508148) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1022407285701640218) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140973581) (lf 3506539) (lf 1153025968949411872) (lf 1140973581)) (node (lf 26941055082509) (lf 783713204634501150) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 1135020364117164086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 1022431476971077688) (lf 8523735143) (lf 8523735143))) (node (node (lf 963857191810515078) (lf 98959536521221) (lf 1153025970023153712) (lf 963857191810515078)) (node (lf 31339638464533) (lf 1144001175227400222) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 9298122895628379537484) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 1153009474932572172) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607381) (lf 98964972961844) (lf 1153049062720471132) (lf 14832607381)) (node (lf 4094124077) (lf 1135032458745249836) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1022395190134030348) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7969930266636251168782) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 7969822183543728963604) (lf 548883)) (node (lf 34636696870935) (lf 125353251864630) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 95665565122606) (lf 4228309023) (lf 4228309023)) (node (lf 712735) (lf 1022399588314824718) (lf 712735) (lf 712735))) (node (node (lf 1812062219) (lf 3350935) (lf 1153009475872096282) (lf 1812062219)) (node (lf 88859811120685952419553286) (lf 119855693889626) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023060679) (lf 8043708256622689763380) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 1022431475360464928) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3391869) (lf 1153018272636338212) (lf 1204243)) (node (lf 97318524510351) (lf 86869472100382) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 138546787582006) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919785) (lf 1044959920871243838) (lf 17248919785) (lf 17248919785))) (node (node (lf 14563942553) (lf 8926461996) (lf 1153025970560024632) (lf 14563942553)) (node (lf 34638441930775) (lf 1144013269854748716) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269854691524) (lf 8486484171881704013902) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114783975) (lf 6789068429939049660430) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597603) (lf 3277079) (lf 7674539171474529533974) (lf 1597603)) (node (lf 105014032031895) (lf 981886979388424197) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 9371864819434403758126) (lf 140200551768223) (lf 140200551768223)) (node (lf 761889) (lf 1022401787740766228) (lf 761889) (lf 761889))) (node (node (lf 9887797105876965343236) (lf 3342663) (lf 8117306070738196004896) (lf 9887797105876965343236)) (node (lf 3825606697) (lf 1144040758115811430) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 9371972909123995729972) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 140752723410980) (lf 1958125) (lf 1958125))) (node (node (lf 7748434236364146507923) (lf 86870478651422) (lf 7010591501604692099110) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 8486421095098641645598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 9371873833230728282170) (lf 114912858300615) (lf 114912858300615)) (node (lf 958563) (lf 1044959922079203408) (lf 958563) (lf 958563))) (node (node (lf 12550627467) (lf 927837189676056622) (lf 8560172059089269456956) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 102262634922028) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415303) (lf 1026938370838528086) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 6789095451536813932558) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1171591) (lf 3309863) (lf 1153011674626949142) (lf 1171591)) (node (lf 1335331) (lf 981896877879017548) (lf 1335331) (lf 1335331)) (node (lf 1441185969646010400) (lf 8486529190285791756334) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731139018789) (lf 1022405086409916438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113810124972175) (lf 3457381) (lf 7674674284960909033504) (lf 113810124972175)) (node (lf 3959791659) (lf 981871586225520670) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 963882476215304246) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 1022424879364341808) (lf 7315693645) (lf 7315693645))) (node (node (lf 30238650327059) (lf 1026907583170199557) (lf 7674674293757002055728) (lf 30238650327059)) (node (lf 3691405347) (lf 9371909846634584522782) (lf 3691405347) (lf 3691405347)) (node (lf 12396576851988690042896) (lf 9298194943326812946490) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 6936642381429482881036) (lf 2023603) (lf 2023603))) (node (node (lf 14832328853) (lf 837768495797583924) (lf 1153040264614051902) (lf 14832328853)) (node (lf 105016045559963) (lf 1026938369496236076) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 1144034160576233562) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 6789194530728616263694) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1187973) (lf 3375413) (lf 7231970436092025864214) (lf 1187973)) (node (lf 88255274378863047984037892) (lf 113258758340686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 1135006070465806388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022420479841370138) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731789) (lf 3359091) (lf 1153029267484344352) (lf 2214731789)) (node (lf 90673421238059478307651620) (lf 6862999530218191224862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 1035945568885194806) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 140749837197368) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 9060139052) (lf 1153029268558086192) (lf 3825410071)) (node (lf 93091568007182266614972436) (lf 837765192095219756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728659) (lf 981896877006602316) (lf 1728659) (lf 1728659)) (node (lf 2072821) (lf 6936768482219049484300) (lf 2072821) (lf 2072821))) (node (node (lf 990895282853200020) (lf 1144013269854748677) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723570860077) (lf 1144040757645852716) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 1022405085738827788) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 5903633724897170210836) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 7674692292762348781588) (lf 1204357)) (node (lf 4228112411) (lf 9060679734) (lf 4228112411) (lf 4228112411)) (node (lf 8523341855) (lf 7600896323561772761134) (lf 8523341855) (lf 8523341855)) (node (lf 6107619407) (lf 1022408384407977998) (lf 6107619407) (lf 6107619407))) (node (node (lf 10403029131) (lf 3522881) (lf 6936804518712649908250) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 1144034161180262490) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9371873829932193398836) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 140752723378208) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5570207763) (lf 3506557) (lf 7969822192339821985828) (lf 5570207763)) (node (lf 131403519221903) (lf 7600896314765679738910) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 7896125300132025040954) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906513073) (lf 1022431477776384068) (lf 15906513073) (lf 15906513073))) (node (node (lf 50031738707979) (lf 139646432804869) (lf 1153030368606601272) (lf 50031738707979)) (node (lf 93696104730989123407855638) (lf 117653515976748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269451923604) (lf 8486529207877977800782) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528440164409) (lf 5903633721598635327502) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 172037) (lf 3195163) (lf 6493974572352735019030) (lf 172037)) (node (lf 855771900802187414) (lf 1026922978548154426) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139650795946142) (lf 9298086850338686091310) (lf 139650795946142) (lf 139650795946142)) (node (lf 6241853521) (lf 1022413882368851988) (lf 6241853521) (lf 6241853521))) (node (node (lf 13758472331) (lf 3178833) (lf 1153012774809681952) (lf 13758472331)) (node (lf 11879653543) (lf 139646903238776) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1144013269855305780) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1022420480646676518) (lf 1941675) (lf 1941675))) (node (node (lf 1243022085866012676) (lf 810734803405406238) (lf 1153022670817132582) (lf 1243022085866012676)) (node (lf 3288719377) (lf 7896134291938117009438) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 963872582892437562) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 140752723837016) (lf 974899) (lf 974899))) (node (node (lf 120407194820755) (lf 981880385338818606) (lf 7969930291925018607676) (lf 120407194820755)) (node (lf 101716906541208) (lf 981896874993221676) (lf 101716906541208) (lf 101716906541208)) (node (lf 972895731106496662) (lf 9298194958719975735382) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 6789122473134578204686) (lf 2072701) (lf 2072701)))) (node (node (node (lf 139271) (lf 3440941) (lf 8117315072439892623382) (lf 139271)) (node (lf 11476967587) (lf 1135019265209892940) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 9298194936729743179822) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 1022420479572934678) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113811198697611) (lf 3457383) (lf 7010609512704666730528) (lf 113811198697611)) (node (lf 11745452195) (lf 1134993975837818910) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 112158239719478) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 1044959919931719728) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 86870479274014) (lf 7010609521500759752752) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 9298140884738121613342) (lf 12148170915) (lf 12148170915)) (node (lf 14027448465) (lf 9372080998813587701818) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795))) (node (node (lf 10805747853) (lf 927840488345157684) (lf 1153035867104346182) (lf 10805747853)) (node (lf 105015911211163) (lf 1144031961552699436) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 1135032458745413732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358953151) (lf 7010591488410552565774) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1253521) (lf 3522869) (lf 1153024868766679062) (lf 1253521)) (node (lf 810740302977712260) (lf 1144027564110495822) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758963909) (lf 8043618184630142189620) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 1022431474957811738) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 3506547) (lf 8117504229121800667168) (lf 5436088337)) (node (lf 26941189349391) (lf 8412526032412612132894) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 1026940568519524406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958095) (lf 1022425979681292348) (lf 1958095) (lf 1958095))) (node (node (lf 5972893717) (lf 112159112134700) (lf 8117540266714912718896) (lf 5972893717)) (node (lf 101716973740181) (lf 95665565057068) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 9298185946023162839116) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 7231952416195958210572) (lf 2007221) (lf 2007221))) (node (node (lf 1302559) (lf 102263507337270) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 810743594062610478) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 1022418279878557708) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 6493974571253223391252) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 8117423157731438084116) (lf 1204359)) (node (lf 4228112399) (lf 139646903238710) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 8486340039101441851438) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107553823) (lf 1022421578547707918) (lf 6107553823) (lf 6107553823))) (node (node (lf 11476787339) (lf 3227973) (lf 1153024869035114522) (lf 11476787339)) (node (lf 1384489) (lf 125353386246244) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 9371909858729212428340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 1022420480512458788) (lf 893003) (lf 893003))) (node (node (lf 5570256915) (lf 3408255) (lf 1153024869706203172) (lf 5570256915)) (node (lf 105015105872015) (lf 8486340030305348829214) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 918836586618650682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248690353) (lf 140752723673156) (lf 17248690353) (lf 17248690353))) (node (node (lf 10404369013426501148682) (lf 810743599364210734) (lf 8117540271112959230008) (lf 10404369013426501148682)) (node (lf 1515577) (lf 138546787041324) (lf 1515577) (lf 1515577)) (node (lf 5973401671) (lf 9298194954321929224270) (lf 5973401671) (lf 5973401671)) (node (lf 13872496543863466164280) (lf 7010438366023221690382) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1220741) (lf 3195173) (lf 7231844335302459260950) (lf 1220741)) (node (lf 1318945) (lf 102263507845178) (lf 1318945) (lf 1318945)) (node (lf 4228325425) (lf 8486466139891008454702) (lf 4228325425) (lf 4228325425)) (node (lf 1585317652275527712) (lf 1022425976996937748) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 43432789811215) (lf 3391835) (lf 7305703374689027883040) (lf 43432789811215)) (node (lf 12416524453) (lf 1144052852273938439) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 963872580610506806) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1022431475763118118) (lf 1958059) (lf 1958059))) (node (node (lf 1220755) (lf 837756401169678366) (lf 8117423167627042734118) (lf 1220755)) (node (lf 11879702697) (lf 927828392710619166) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 8486484160886587736122) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 140754334482524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868947) (lf 95666438078510) (lf 1153040264479834172) (lf 120409073868947)) (node (lf 34638710399003) (lf 1144026463994478636) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108003719927611542) (lf 9372081014206750490710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050138345532) (lf 7969714093854136991758) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 335897) (lf 3440943) (lf 1153018271696814102) (lf 335897)) (node (lf 12013887651) (lf 963883578881130574) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 1022435872735952918) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600842263877932630150) (lf 3359083) (lf 1153024869437767712) (lf 7600842263877932630150)) (node (lf 12550758539) (lf 6862972508620426952734) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 981897974504865846) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 1022420481854636088) (lf 16980484325) (lf 16980484325))) (node (node (lf 711652314142883974) (lf 1134993976576671774) (lf 8117414165925346115632) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 9298185920734395400222) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 9298086866831360507980) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1153006176397639692) (lf 2007157) (lf 2007157))) (node (node (lf 14832377997) (lf 1026919680013271092) (lf 8117540284307098763344) (lf 14832377997)) (node (lf 9224218816401005428890) (lf 1135026961187029036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 1144040757646000230) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153061709118554302) (lf 1153024868229808142) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1646745) (lf 3473719) (lf 1153030366324899862) (lf 1646745)) (node (lf 1026919682362613892) (lf 1026938371845161046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 9371783757939645825076) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022407286104293408) (lf 1908841) (lf 1908841))) (node (node (lf 11879456911) (lf 3408249) (lf 1153040262600785952) (lf 11879456911)) (node (lf 34637904994319) (lf 9371756724247253647390) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 1144034160575987766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1044959920737026108) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 119852807585797) (lf 1153049059767681072) (lf 10268893333)) (node (lf 103915996881045) (lf 837768490630152236) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832787653) (lf 1144026463994839116) (lf 14832787653) (lf 14832787653)) (node (lf 8121147479) (lf 1153022669072302092) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846491) (lf 112159246352438) (lf 2214846491) (lf 2214846491)) (node (lf 16980091061) (lf 9297969756748374245422) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 1022425976460066828) (lf 2072797) (lf 2072797)) (node (lf 3260681) (lf 7969714097152671875092) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p39557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b74643527d8c8649f2976c0ff01b94bae36087570bc54ba62398030a5cf0b0c1dd52e58aa214fa971c3f506661142970c4c501054b7e26c856b0be2178a96ec7b523e20f7c8f9835b06ba4a7296dc3fd0f6a17fc36d91f4a3ef0ff43da86e323ed20d64848834a4d349a403251f18f6a1b1c16e82df23e14b662658082a5af1ed421587de8fef1fdc42952d58dba1c82969c8e50d594b4637a87d8a59f1be419352cd8f221f6294cc7b50eb60d6c1ae92990bc9243e3da85df0eb60f823f8c7f1121d4b2e3fb890d0f754b2616c86c8a58f1ed416c842b0e061f843a783e0a58b1354960c0d90a814ad63a3875b0b254abe3da82d908561c0c1ec874f0fc14aae2e08592917b247445e52a98ede17fc3e652318f6a48c294dc6f50fbd4a0e3d386d507ea0ccc3df845124ef243c4888892918f103c63647f38fe6231a93ac5690b7149c63e887e4a4d704940b352378ede164a907c56d0ade00c2312c7b5085a1f82211c62505be0b7436387b513d2279c2118ca5036647ba82ac0cf0685108e2118cb70c32326c30e8c930c4a2e2c16c8bfd0666105437787a90d861afc1658c6d0f0e4aac9354cb1858a0d0a211c6250d7e1ed42118ca5196210b49614cb18fc21e44337c6031935108e31282d917fa0b7c16e86c70d7e1ed44f489e723de0f5c0de81bf0fc22bec3c8878f18da059c64d8cb1053a0544211828720a918963da92af196e19bc64d920f246e329494d84df06b6324c3128afb085a49d291bd2370cde326c9578cb70f6a49c2907d2370cde326c9578cb70f6a483c65292718c362bec21687e10e9e49c2907c7b5241e48dc3378c9b255e32dc3da874d0fc210b43078afaa46f19bc64d92af196e1ed435e87011926185c3128ca515f606f4216923707c119be3da92c5194a15c433786bd241f06cc2f2466fa58a329496092af196e1e443da87e10fb210ac5fe866f2552324a337cc6d080615c43da89e913ce137c90785dd038206fc2f3929725561b2495a86cb0f8a32c465a86430dd61e2c3d39283121a1fdc43c88d124ee11fc33752c5a5824b0e3048afaa5074a0c3df52c1a55e32dc3c887b5085a1f8435e8701192616f495fc605194916f63da81bd241916de2de874d0b6d4aee37787a90f0e10943e952afa5764aba95ec4e109ba00c295dc1a70c2a2bea95cc7a90f724ade94292b2a56b125c3c9867d0a8a14ec18f810101b54ace3d487830dce1f4a958c6430cdd4aae1408287255632c2957c7b50c2218343038c93194a483c64d52ad8c8e1bf4955c4970f2619f294dc4df1926138c27286c70f6a27a44f3929b00620d741f092a98c22184c65b842d15f54a9e3f187daa54b10ac3ed52a385760ad432e52a18c8e192c14b48df8fee237c35648e18d5a0c1c470891110b94a7e356890d123a237a461c7f3118522fe48888bea53b139494c529b814a06fc94cc4e30061135e26d84d700614a5e324864b00614a3e37186e1196a4a3c6555295922a4a4e47688b0a52306d40dc8030a51f1d9c3dd528d8f521f4a935d26b0fa54a2e322876d0dbe1972944c7b524e14a1e06c82d908520caa942d26d12354a0e1fa8b8a90c70fbc5c547f58fea218a940c4450729235648188d4a4ff0b44183527d890a19ba935d26b060d49ee1a683c0a4f30b441a683c8a4ef31b44f485b50b7e06140a5815f073a06f41a68c7aa4eb06f41f052738ede1f22938c1a707c149be45e926d923a2432430c8ed10c149ae43088ed124549a647587fea4cf117424d52658086026c28280b88717010415a825504f50e061c087470715498e02982b706220a520cfc5710bbd06760cf8007033949861aa83d8a4bf1d3c3ad85b4a4bb00fc0c480828ce7191c33986c8a4b7095413c50f98eee0e12876c05508c2135424c50eba1d643b425690f8a1e33a342538e8ea1d343a487884a521d943a625584b121d1496612d82e0a1d712d425890eaa4af12e425d8516a16b0a8c15890b4a4ab014c15c8082a4a710c43818434a4a31364364524f80aa12fc041524d8c8e1ec43c7875ca497075c0ee838890cf219c41fc90b107d491e15a9246a4930634126524780a6095414c524580a60adc14d48a592122292921c73d0bad490634d87c1247f24343fb888511de0f04354873e8d371a6c350873f0782239e4798903111122ce45986ad0fe6239a91ec7050a8906ee0db81bb006148ee48e8884a473152426784faa46f1d6c2f251efa3de179291ac4910061485e320876b0da2485a919c3a1089d48663d792188cb7191432d523187b60f743a386b70f9d48be41688fb102948b6131833105dd48ae2b587b309b2178a914c7b30352483a44bc7f5112d489e3d9857109be1772912c7b3241d488e322847b0cc548863b486d507ee1eea909c3c30e66484a90fc91f110f2444443521d86920f0290dc5ff0f9148662ff87cea42f09ac32a521584860e9c2275213878a1a843dd521187461e82907c4df241b15c42f243b58f521bbc16687d30d5a247c48888e087670ed403e83b2a4171d8436987baa4130d341e352078b861dfc902c765074e1e82901c7ab032a0f12900c3330dde105422687d323ff22448fec91d123547ee36a83f50f7d47e60a48384a3ef17ec8fac76f0f9d47ce2f1875b07bd47c62f191ef8aee15e401851ed88c212828f5c5f30bb947a616882cf16ed) (ReplayFast.packedGroup 6 0x1b7499e529b8f624a6a968c7b125a14b5e38192d6a59b1ec496651f58f5e47d2954c7af25514a8e32292a2a4cf015493352878e0a4a1a935c05124d548363d9920c833f1ecc0cf52618f6a498292dc2b524b50a560298294852f014c14b429980a60a6214ec0530539127602a849c89430154250449b80aa126a24cc0550931127e02a849ea3db01548f647dd8f621f723edc7b10fb51f7e3d887de8fb31ec43ec47e18f621f8214dc053053509e602082788bc31ecc2f045df8f66177a1f0c7b507c117963d985e48bbb1ecc2ee45e38f66178a8f5c7b323d51f363d787cc84c3192c13044658c92119206fc04f01bd038e02780e28cfb191c33e416180a205820b1c05102c5059e028816682cb01440b240e1809e038206dc04f01b5037602780dc817300f405c415f80a2057a32ec6450cb9198632286608cf7191c33d46798c8e19e233bc6470ced19d6323867484ef010413b427f808209fa13dc04104f509f6020827c88fb010c23e43d98f6a0f621edc7b507b50f763da83dc87bf1ed41ef52218f4e488232fc6450cbd198e32286628f9f1ebc3e747cb8f5e1f2a3e4c7af0f914dee027937aa6e71e9c9b9536d8f4e4db296fc7b325bd4bae3d992eaa543014c950538d85d20b947b5538b8b861e723f3c7e700254e2606d809f270f02843645385893a1924231875ca7071d74097937ca7031b0c16f82dd0eba4dfe2b9857500614df636186c1014e4a5a99cd0df2312112c8b0511383ea07bc04b80b8a20b0e8499c826b222619a4882537b820214c49bb53798a5e118424d5377814203729bac04f00a60ca29b9c7ab0f5a350a9b8c6d104d60bba9b7c6150c0e2d5a9b6c7ab0f5237429b5c0550b6d374e32086431ba54da67f182fb22814d9e308860d1b114d9637786e718ad4c1601484e126094d8e2b48594a6c318443038d92a6bf18bc8e0535d89c20354053535b8dee4d6626a8540a67b1bdc2a88726911b223444c933ca5971e9c965466d8c861bac3c5866c9237107c48d466d850e19b248dc6ef110b1e9c48d47f78fee22129abc7670d9a1eee3d387baa6ab19fc1988722a6a721d442cc8ed10b14d4688f901d06ce46229a7c87d12254d3637b8722a69720d40cc534988224ada9a3c287225d4d16168911c8f7b1e9c3de521d85a24872936c6f30e45246e3dd926d123522d647688b4a687105420589a6a5974b2c44253419232225c22652b78f4e4adc3dd45ab8b561d7299cc26b26714cfe1a4836aa67b2494959533b86aa0fe41c453398da219043b583f1068e0e84329933786d6233e46788ed10e94cd616783e72239215e466890310ad4c76199931ca6670d1c1d08394a6631afc393532f8eb61652996c8611115239e473873ea65709ac74f532985423b12988d31100c94c9e187831507c14c96032931101694c8e037807306854c863798676a63f48ec448531d859a0c1a98dc56b0bea165a98cc8ed119d1ff647d87fd00c94bde03292f704d94c5e3b386cd0c820e1c1c2826307c6194c3dd9315919a240c489531386220a5a414c90910514bf60c692fc91e32444478873e8fff1ffc032481f9216207a988c8070ff54c3e0888154a61b180c30286071b154c2e9848dad0c163652984c60d0c22360a983c18502bd4c1624e8544a6070d241a68c6ea6030e5c490887d920621f2479c90311e61cfa438c91110e120464848810917322e4403c90b100d4bfe0c792fd8212020a97dc10b01054be6403890b1055361630c861d1b094bde41f87fa8fff1ffc09988eb10454bd6027832e908323ec42052f395462a9c04152f18202020a8ffd1ff08994bbe0c88082a54b0b3c1f783c48b331ebc2ff91f48b2316443a28598a51f1ecc38084df0fc21d342ee52438f6617842ef86bd248549ee231845d0b1d49ce0e481d521c9486e1ae835b09ad480e3d88703254945763d985f324e523963d7876f2435108e084824c87170e2c2118c7a87170e2c36d8cb491af2264446438b87162e2a431c87f0f8b23b446b438b8716247448683ef0f5a1b2c431928f0bde321a210c7ad083a49ea184c3330611106e3d6834d08360f021c5c885059e0fbc3d6838b0d661abc3e28cb70fbe100c21047c5a2ba0b3c1f788850f5a10861e0834d18d90e2e36586b50d5e0e2c65b87a9084631ec3e28ca50e261b7436d86d9190e2e2c65a8cab09a20fbc16785ed0c3a19044318c93122a2434476891d11ca221435686ef17fa10849608afa8843108490151eb8ad647aa8aec41d18d9246e48d88850fa71ea43e9873707811f162b586b50d6617d42ee438b8d6a1acc1c58ca522ba32d43e2856b0bb945762118c7b071632941f4915d15f631b41a6841b0ad61eb435a86b30bba17942f3819310c60f0c904d23b12194576636915d10c6243448e888507d248241678b8aa4130d343d686b50d661abc90483c10326100c2f292438e9a1f828aec6b50d66179c0d485e0a23b1eb4202927a91631eb4204819525e60f0c355924287170e2c97748638f5a1b2c43187be87174bd43f18cb5084631ec3d686cb0d6e1abc1f487130e2a1b643df8b8b0802245448682cf11da24744588859110a4bcc57d915d06662ff4217832b064e03641c58c9325e248e4173911ca2bb457c8ad82f109e245642c0863122b94bd62f585e9196a1b8c64352f38812480a978c54925df)) (q (ReplayFast.packedGroup 6 0x1d4c3a4874d0d92027c18e91f3086608c416e87c3825e00c23a9c5b90ea61b2418e938108650dd61d9877524f21e5433183750f861f92a50c07f077149e625c9278a93f1e0c95993b7293b2334490549b84a209b23e1c7af00aa4e1493c87c30a2d526618a80ff0685525e36686d5179d52561f38bd496ff0fd41f483f316fd524e2fe8592a923010c01e851aa91f0f7c9fa83daa91b1b543df548b83020592a44c135290f207c41554858dfa1b22a41c87306d9215642a88929173103c45c548185b2515aa3fc2ad24d1480e21582d924061d3c1f0547d8ec21ef2a3dc80b104551e61a483e5078551de16c83e0917305443c6946e816322e405854758da61efaa39c12502c151c62099282a8df0e84a36c347072d514616c9451275d51ae23385c1286551a635f83e092230fa448854678eee1d72a32c6fd0f26125c33a546384d61dac329546187da2402a2fc77d11e5517635087c0a8b709ac1b554598e0610ac3f053f787f20d549fb9454a8af0fe4930545587f250d2a29c14921f148ce1f99232a8a307541f0544f874a1e82a26d2bd0d91512e9c083dea8431f743ef874f284151263ba865aa8731da436a9438a88f0a1c1ca54458daa1ee2a21c5c30f4151061438306a87f1e4c33b543d8f160a1c336943b90c60e52a1cc3f70f8150de321878b11e550d61aa83daa54b1bc495254338eee05242ca543185be0f7220dc2cf07de106aa17c803121950b63fe8814a8571d849c45429869a0f0aa13c18502c9509643b873ea8470ae414d54218d7e0f62a0fc07b08f950760d98434a83701ec12654198eee05242c954178b2616443b9847ca82b0ccc22654138ad216d2a08c5690b25503e0c683b8a81b0d541c2540b8f221f82a04c18102bd4b760d992dca80f06cc9fd540587ce0b3c1e254038e0a1b22a00c8cd11114ffe2c993fd8b2e063c26185cca7f713642fb85e2a7f30d543ae53f787be4fd616c8436a7e70e9c1b653c3828a4f0a9f8c6cd0ece1ee29f7c6010f9d48c61fe923081c7027c07153ed85ba4fae16f920ea7d3137c9d2539589b24e529f3c78f0df61f629f2c6d507ea1eea9f1c2cb079149361e982dd05be483c92653e18b821e72462c8c50d154f7e2b5858ea50b4a143dd53dd88ba126297ec5f10ad64e8c97e847b099617340c58596a5d305241ab92e90b2d4f6e3dd93d9a4120f0a9ebc5690b1d4f5615d8294a7a706241d853d1913e11c29e7c46b111e01929e6c6df0eda1f229e5c3fd08694f263b18650915722ac47e53c78bfa145a474c2d9065d230e46188e8a73f1b7c9cf53c5813a036a9e1c12102bd4f063f888fea77f0afc1dc53bd824a4eee0c1815ea77306442e653b78ec61a043cf53b587f20f7a9d9c7fb109e0a229d8c32b065a0b5c14c53af85b20f629d6c09d01c54bf637092fca757227423553a989be4e9e2b593a58bea17729d1c56b0be211ec2c753a182ae20a43f7539f8eda196a9cec09d25d94e6e04e80dca73313642f885dca72f137c8f553958be24e4e2b585dca7231c0c966538f8e061f7a9c4c5ef264f1b4c3dc53058dc24c12989c6e30ede4c4a992c10101c14c5e38092cca62718043e442039f8a080c7d5530f824a057a982c77325fb11ec32d52b98da617bc95c52d38d9a1f02953c0ff01c14a9616688dc8a7b1af429e5133a26619a48ca527988ba1272920c6810f391f9e3f387eea43b00d499252138f4e4c5a900c2bf076d47ee3d39240a3e7013c9c451ef803a4c1248ec7b323dd1a6e34e869a92231e9c909490b8f524802484c7b523e5240e3da932692031eb490e48fb80924c3a47cc053262523de16192fc91eb1eb495248ef8f4e47ea476c183076123ae3d892a691a3106493c43c58f5a0f12328c6410ca119ae321866a84df00e41374271807209c2136c03904d911b601d846c88d700ec235446f807611ba058c035016102ce01a80b2815b00d405640af806a02ba05ac0350169055e024815682ab01240aa4159809205620a9c04902a504d601b8134818b011c06240c9808e0322063c047018d033602380cc8197011c065428b80960a2a146c04b05190a260258288827300dc09c4471807611c2147c04b051d04de01b8136826700dc0994489809a1222245c04d0915121e0268486891b0134246485592222152465c9111195200e48e8802915724744684879923a21e23f5c8eb0fd52136475884c908723ac421480b91d6202a435c8eb10d5205e4758816915323ac455489f91f6227a425c8fb109520b647d882c904323ec410489991f622a2440c899110121de44c887690b7226442d48dd91da4b4a466c903120121ce48188729147240c466488f911e228a45dc88f117522be44788ae918b231446e486d918a21b2427c8c5109d211646288448fd3242c3f4489d9216227241bc90b106d1f9e48487e6908f2424423473f91f21cfa474c8f70e7d238e47a873e900723bc39f46ad91d21ab2400c8e30d59019640180648ff7200403247f98ff601923f7c7f900c9004e3f780128fd71fac00947ed8fda004a3f4c7e900250f063d683c087931eb41e443c38f5a0f0a1e3c7ad078d1ee63d387b88f831e9c3e047bf8f4e1efa905c7a72415175e3d585d68ca7190432946558c8219529bcc05526f14dde0279376a60f014498352ed809e4bb2990c64726414d6e2a8935aa67b) (q (ReplayFast.packedGroup 6 0x19f498382bb2b3b00ac14a559b8976127aaccc18302c9565e9e087a0ab2b17042dc52998bca139494c55938ae216d2ac8c4970f2616d2ac7c7f10f7556362de81bd0d8e0f82ac5c5fb23e956262f991f4ab0f235c492928ca4471dcc91155858fc61f2aab3c6d1074e09acab3558388224a32ac0c2bd068522ae3ce88ab0cd555fe94686a707814cfe1d3933eaafb1e4c33a557b8d1a1bcc39052cd8dea4b32471c8dd11c55276a4e928caaf30e9c1a488f111fe1e7aa12d4c7068e5092abbc2c104fd200e1a38802aaeb0e9420293352ae74c7c2265571859e0f02ab7c67f260955b612a8294aad70b1c1dc53eb8eb6551c9f583deaad31364271847caacf194c465879eaacb15a42e648cb919623faab1c18f2ac3042c126555fa3fa4a32aaec359027a0e12aadc56b0bea5062aacc76907da1eeaaabc1b325bd555633491e68793064c1e4555388f6165aaa8c20d29ad553e1818288aa9b0d9c136554b82c604a609481270eb95526243881b915e206a290d53f0fdd146608881348a2b148435a85188a0f145428386c8aa8f0d6c16e83de904f129422c8133104e11aa96cc2c725b15516334828aaa870004057554185720eda428c669051612344578850aa7f20a44238153051207dc17a80daaa7b03bc01a804902221ffa96cc0210032064496c47098e221c24364406389961a5ca9d866280bf227440f806300be04cc09c800f04d211baa9dc6d90d2d1dd63ba86628a8722bc419453d8a7a150aa9cc6fb0fc154de3fd886d90da0cf2a9ac415080e1034665488f88d6223c40755338bfa469aa85d50b21a954c604094a0aa5f18cc863552d80ee1732a95c08100fa1732a94c4c72771549e4138132aa4b1814a6c5523a4f21652a90c56b0bea547e0d485dea6b31c049ac551d8e821d342c9551b8e0610bc3ef4827911e209aa8cc18f0b99545e0bb94ecaa2b45f40ed900caa27544c301860b1865544e61d86051861544691d950f9122113aa86c1910771542e31991a2aa13049498355078c6a45d2a82c4ab0ff9540e3b887ceaa03140c28786c8a9ff05dc08885a302ad53f60b58111043604cca7e80c6a92303eca4854fd90422052095c12b0eb953ee0888132a9f3208443454f784b209eaa7ac5b10b9953ce09a8007015953c62d88162a9df211440654ed822604caa75c8fb29d320aca73c81f026553962e894d8a9c7211441254d7810e535aa70c8071025537e09a948702a9537603b855aa9b7021c06454d7818e535c40954d98232066c0aa882d1071535e40380aea9ab066c41a8804a9a7025407d80dc8fa71eb439a88dd1116248c3e947358e6a1ceca68d28d243f487c1e0523589be17923a4d37f0e9216d40ae9234a99f0af413d5485a57a5212a66c7770292532e1c2838929930afc13c54c7868e0e841b554c582124922a5ec20102da52e408c94b7902a20b40aa54b584a209c4146864d0cca1a5a970c04325c152963da8b7f0f6a1ebca5294ad98fa0f9c5c654a58f6a1ebca51c3f107ca2ec2a48c09501710dd6a5e83748d3b10cc06c84348b1715c42dc43758dee154426a85410dba52dc364831d0a7652d439282c7097e162c34b83752922027c34e849d005e0b82a48c7d708651a7637b85510dba52d439282c7295919c6466879e86eb015426a949107a60ecc1ba87750fae4e049c2458b8dee154426a85410dba52dc364853b296a1c9425f82c70cfe015424b86710d1a162c34e93c6a92b181c61d524da94652928dbc3e92929375e1fa8ba698a746dc31a90da8f0b1ddc90785948d3b027c18e80fb01b608c492e80a905961b74a488403073e119c28885e118a61f943b791f50b260f8c1e6855d07fe1e149268dd70d3a1dfc62294c517ad1a763b186410f3e241447f93190ca21a7436888f1171e0d245d9524da49a371c3018db2a49b1dec3068c3d12162f3a6ebc7630ef61e7c48288fd263247f43288c518d324a323c2cc511bae1e12628c7ab0f52373a3c2cdaf17ca376462887851215375e3208dd7298a2fcc5e98baf17161e1448083490ed6239a6ebcc5d0c0e3122629c31d013e0b2c201839f0fc60ecc21687770b2615743ad920f04ae0e241f1924d18a62fc46eb8c5b298b1b44a624c53a992314c3b18db10c063712629c79f120e531c44b8c53282a2f9aa64c7810efe33caa63c90511fe4c6444386510da22ec488e8b9ea92f200c47e524da49a525c3b087a511fe221c3f8935727ca2e6c88e8baaa49b4934a4bd4c3298e31045e99497298b0ccca6254c7a98e2f745f28b9d0bd61d9c3c691fb869a47eaa63c6d5298a0ccc3018c48a98b0bc442ac8550899530e6a094c18c0634da926c761249a170ca4b8d330f7652fe98a8650a49b1d842e194970f76244c48688cd24761e7c39b83c08b170c7404f94910a3614742fd857f0b161f943ae83b3249a0d5c17054bd8f5e1ec43f254bb83120dec1dd54b9811e031aa5bc4d50aa21bdc3238645296e0b1c34b84bf0a7552de2a886dd0dee1c94a5ac2c329324d6aa59c6ef05a22212a58c189071152be03c8077077552b6a549274a9571df43b0879f120a23fc3e287f10cd61a643dd54a983060ee2a53d4a317e252961f48baea9470fd41f38d528ea74f043de4749a6fe16e21bac4d50a82191402a949107660ee43ba8077030606241ba84910e921d3c3ad85b88e93) (ReplayFast.packedGroup 6 0x5bce1ac96f2ae3f135c90d81ab07bd5c761d2879ea67f1d9499f571b880e55ccb28571991ae24643de5717849609240415715a4760f02b89c6990d425342977c2c325dd5c4623e802901715c3e2d98162ae1b23c443d83948cc31dcc33048db913a236ab5cc4c52d7119ee3c9867aae1701240b887fca89309dca248278ae130a9c327970784a209ba190c2db06424e1ab82c6f70e4a5c0e35a8540913f0acc235c17d0ff9001601d889f0ffa001423557018d7e1b1c2a256ff863a1b22b7ec1fb2c855bee41094ecadf3040406f56f7814a028c36456f58ee65b1ab79c35700615bc60178278addf04342ad56ed8202156ab75c6f709aa5ba636e86c8adcf06fc01856e58da613442f684f6a5f7060497d53f98f6a4fe2b71c3f3074e4d5c9e093b6aaeb0f9caba56e186ae0d6495e56df8c02540ab6ec1af03564a5a187c30f01fe47cab6dc4cf09ed5b6632486470eae1d2c2da96d78976126aa96c8111052031c0038152865b01eca964325865a1afc19255d98dbe5762b6ac91526321952b69c0fd27355b462b885dcad9f1bcc33a56cd83365b2e41a881cac630444b185689895a11642929688a9f705aca7d56c9900e5aa2b63c6d90cb95b163a08594ad8701f403c824cad83121ca73d4e7114d59c606e80db0a460bd4428412d893259c424e412b825a04aab5fc4f32447021cb5f4f6f81ce3dba370c6e124455afe07380aeaa4b094414454bd811e03a40b681f92a4a52f2b5ec01f002e062c2638082acd312f404154f5811e59a23c2c18529e900ae012801f002e00ac3c256bb8a86122ab2bc18f2cad5ae632c8696ad6f12fc24e56b589961732b59c36102695ac6088816b0b3653aab57c50b0ab55ab607984f1015d5aae110815ead53022405756a78f22594ab52c4a7090d5a8e1638082ad4317d42f0569f831e03f4126569d831e0932b18c16b29d258c2b4dc6b50a8951ce1109472ad33063cb405697810e039c0635695831e042cb49c1f704995a4636c8722ad1f06142e6568d897a1262b45c4592d1316a42435687824253c2b42c56b0bbd25864b1896101055a0e38087dead03131c2e65505809a5412447c00f000e13d444780aeacff13d4057567d80ee01ecab2567b898e042c2ad567988be11f2b3bc04d08b24f3ab3ac2c70d2d59ce10295fcace31bf433b566f82e653b204dc09901361b22b36c65908f959ae18180c4ab930ad4ae456698a4e031ab33c20d05f60312b32c20d29711ffe01b87feacc700dc0bb84b30ffd598622c86690911597e11893c4acbb1dbc3e6565b830a51cab2cc5690b7d595e01e8103010502c625680ed09e2021c058854e8a6314c429a86c8acab129422c848708d6227445356538e021f82b28c3e5080e24028ffc7610f7514e63c38411074247fc94643178a6e14e4364430f861e0c5c36448278226209ab27c5a302a9140e0838503013602e2a77c0b329de526ab26c11306ce04d2b25c251109e211413683330511592601c8171009212dca3f541b831e506ca8c42718542094413848c382d6044410894ea8237046408d88c30bad591e2ad96458dba147ab21c08f01895906b208ecb08963b7ab20c44708923b22b1fc6331e6958f604e9296ac7701440929297034a057ab11d6231d3a3b7c1b48e38ac7303a471256379c6205dc748563586ca05d409a563382d658c6088815295372a6c9598aa6ac4304bc94b561dac3a3c742568f2ea65358849948eacac5f0da4a4d4e4382f605cc721562d904604cab15c0fb2c53025406d562781de589604480aca99f191432594ceac47588c71d83631c65588e1b283671d3d52c61d994b10771588615682a71d31587e01d80391d45587625a84b11e2d4bde12892f6ac3358643fc561b81de03dc70054f38ffa1fe4404881f29e5586640f8138ac2f00dc01d8e3cac2b0df4af25613812a037ab08d6111dae0a8c762561185620a9c758560f9e563a443188e8e9e5718d43198f2aac1b20bc0aa560b91ba222c1e3560980fe02041dd56078ba23982b02c4a70ff1580e3228647058e1a5c03f83baabcb191432595e4ac0348ec4374e6d9cda399c1b38e2eabff193c74555fd82da0552afdc04d0092396aafcc74b0eae16e2afbc0cf0a8132161d38c849e6757dc31e863b1e6557de79686391e5509ee322864b058209eaafacf371e6218f474b55f38a1257c6260847cabbb00fcaee55ef9d5a391c1b38eecabdb3bb42258ed6abd73a4c775844b1da957a6083855aabcf211c3f755e5857e09eaa9ec173054e54f2af1c76b0c9e0daaaf0ce851cfe0d9c71855df9d2e3bc42258ed8abbb048c04b9296abb71f8c96855d98eda1f3aaebc1b1035a00c2aeac405266a574e98f8450aba3183469855cf8d5e1adc19555cd84ba0d7aa78c18529e1572e15c8298ab93095413b51278606449aae3c2b7058a19eaae2c35b05ba0f62ae1c67d27aa19d2ae0c6630582196aadfc1030a3956f607e93c4ab771c5c38686c8ab730144027823cab6f06f494c81bd2b6a0f8294cc75b253156d636382dd05be2472ad9c2c7031a0eeaad8c4d90bb956be3f192ccab5b0afc13f55ab8b2a14442c955a9902e20eaa33c56928cd509647e87a08e5709aca1247298e561abc394526fa4de175aad3c7010c4956963dc95a3a7821e72ad0c66b0f3a11fc2e085b4ab3f125ca3295910b7e)))) (q (q (ReplayFast.packedGroup 6 0x60fe11d8237013a037ab8cd719120160f637c92c8b0771b541fa9284b0731ec438192c8b06f13642fb96d0b06b1e443ee58338bba1d343f05831a4ee113ac17cfdf043641da289c42d037a144ac16d7d511e160ae3468724b05310241e058278f221892c12c1a925bd0f1620483c4af6713642fb93fb25d615dc2bc97b30d91608e36e85512f154b1637a8551258960861aa83f9275d607e1fa97e6b03b154426a851ab0374f04a275819920e225c22757b9822205acbdc5817885e594ac0ad42930275004a275811aece1152b33c3332ccd603e20297329007513c40188fca75f10ac9d748038f02200ac06c7ad069a1e04a4b944eb0171bec33a48b391665b6ac04c40707ca0e9ca889650b00f1e44bfa58058eda1b7c3315803919a513ac00c0430082198abffc243081e114abfec42d2fc55fee3c885b4aff3090c207844eafef03f48f957f58e0610bc3f0544f8f02513abf9c3a518c15fc6a848f9aafdf06cc16c93b4af3b1b549f28333059a5e7448a57ed83660fe40f8545f8c86517abf5c6d90e4a48b6916865cafd31fac41151fb87d210148fd57e7881a50523f3c4830fcd5f960c192e6afc7069ca2a57e185ce4462befc3e90f4e10141a6878d0d3648fc3dd57dda4765f52bedd29d2fb31b043ae529d86ae4a72bebd6f30eb95f56354873b07815f4e26f85e0afa345948a957cf807a00fc0f657cd99fe103462653b586aa4ed2be5c42907b95f2690493e4af8f133c46e486b867a21ac41757c58de22372be1c3a106d95f0602980550cf92136144884d105d47ee3c091faaf63134427d5165af624592bdfd2790a755ef612a8296ab271e44ac955e782960e6a1a7c39707360d3c02595e705155eee21f844b21c95ee6a448152af6f044c09a57b5974e2eb4a328ba4af2f190cbcb57b385b60b5c018533f84c623fc438933eaf63110486257af880e0b441e257ada66a5004b8e57ab8efa19aaa14c40528515ea632186e911b95e9e37488deaf4b05445b457a3859e0f941779353267d1aae2eb86ab07895e8638284df0d915e7e1f2933eadbf1b8cb6f4f779ef213bc7bb579d90b20bc2ab9c3e72ae655c2bcdc2b90649239e77488e6af331e4c69d57978f1223cabcac14b0b7d5e4e0b694d8af2321143f650478df61e3c33b4fc39f86086c823578f85ae0a4c130578d850219dabc5c4d50a395e2601681c2af0f04ac0e1578587ce2f7abc1cb2307ce2b5aa40c42929015e06149977caeff466c2788f7ca4a31b74928577d8f264c82bbdc07d00ee0d0a822c105017140fe36b88dca0770b0c1a14fbb9f76086c81f4fbfa086086c7df4fb99f72086c81d445f88be139a7e0cfc104364112bbcc20504123e727cdcf9b2072086c7db4f9b840a08247cd5777a116084481c4f8d9fde086c7c657759e8a086c7ab4f9984123e62bb9c07900ee0ee2ba9d753196a0e846875753874a5d4abb8c42b05b20f72adad5b525320f7abb7c5df0bc21d6c36383de8a270f8435f86c70fc21d342f245058a0a144c3645477885651dab86c6430f160a1cb86576da302453422490caaed721e447e576985860ee2bb3c897120d5d962149746aec719fc131865caebf5d7c65b83a11a215d86689840d18bd125602a84950061465635e85e4a2a3454421f84412185419e83385a9232945468a8844321a15d7e1d383a518e15d76028804f0475243e48786c70bc15d6e9518298aeb3497c98385beaeaf069c1ee5755aeaa10342078ae8aeab2c442098c10aea70e9c637575187720e1aba7d5b525320f82ae0c6632b8209da960c70525815d3616c842907c15d2e168834d050e21fe1ca830710c221faba4d12105d63e12ba3c2d924c15d16067853cae8704840b057418f0e47f491d928d0d4e44729edd357121a48ec8fe87670d9a4f6c1e287370d4e4a32b9fc6cd0ece194a94ec75b06b24a742f2573d8ef61d8444988910fe247f462887baae775cdcaeb85df0bc215e4b9cc4e500615cde2bb84e30bb95c763c0971cae6b52c41c1572180620154b904463805e118cb90560b8f5a582ab99c3e504d655c4b00933eae630fc419982cd26e150ee1f482d126ae482488e466d850e50ec340866cae5f0fa43dd890d2476102c3c3911d0d4e4a12b8ac90d0d4e5c5242dc85b12314a16942928ca8c355649049460aae30d241f59570ae370e8c3c0879ea96b0a84a5a411b8ace046aa42c6472909512e3da944aac970aacb255677894a59daa77c2a129dd21462558850aacf1dacab353818f6a4e029c2c0552709561e3c39586accf0f94b8d489f896e227aae8c08f2ccd554630395d08e6b039caa84063858e018a351c6a30e6949363db924ca5fb1dcc97e5723869a5c8ab90c6fb2e414bee02892faac9b05d4b2654f581da53d2b30c4b12cc1593e0b8964eac5f0a84b17572d82e604caa6bc0e729ad55161539544aa9b0aacaa6572b899654ea9dbc77d276d5c3e0c2970ead730b04b5c56df87fe5b7a015c141005559b6262966cae531e44a2c549b8542526aabdc6d92af5536e07394daae4f0af413c53a38ee64e8a47dc16b11f523e615b88f891d71bd447548d18f5a2342ab6c2b52ad9584e07d9612aa731e3ca9c558b8dc6562a9eec4b927b94de625d9378a4cf12e4933525b8082496ab92c70501b20cbaac3c41d2b0e1082b91c2cf083a0f02b90c78f2b85) (q (ReplayFast.packedGroup 6 0xffcc32465f8d1a197ac77c7f7078148f606c923c9167133c45958ed8a925b6ac75c6b50f9d63a69049344b1bf023cc6f525f8f621e443ae85bf24be0614094815eb1cf1e04025804913e60e8c1cc54df8222537ac71d48711f5631e16883c0a7b30fa49ec87bc90d31e4cc63486590d22194c69c76f31c9627e8f586b523e923ce2fc988090d321a43c088f3083a634c1d2928d0dda627c43287d1069a0ef43f2936126de07dcc7186a92e8246ac8c4887d11221a741d98397089e11347ef80f501962054410814929f64072c71c3e70c0e2f7ac69c5f510ca1f443f298d3074a21a420e860717be4cd41f3923b26be543ac69c86927525a140d498e291e723cc43298d331cb17fcc2958d38ede23caad8c3e506d523ce479886987d221a2a8fc45d08f94aaec61843291e7181c48f888731ca639ca8f87ad069a24843b187810c8223cc2ae864d083a1f441de85f531a656c495558d38bea1f94c69843531c306a4b42551f8fa21f9420e83bd0ad6547c9fd92fd035210d4c70551f8ad617d4432841d0fa20ef4a8f856b0bea1f9421a98e131a61dccaad814928360cb42cb80432225639648f888731ca639e99a8bdeb1cb17d4c66922731c56386c708b5eb1c7184430a8b40b1c30e94121918f21ce5dcc92458df841a5362955c5f50ad6556c0a487770b2e130cb9b847c86df21cc46692ab06dd60ae379982ab1bb17ac2f78bb698a323fc47e87f123fa31429f0c773260a11ec33f93e10b1d513637b944caf2317d4b42447780725e44138439d809601241ce41478eee163c2c98477028d5f1e36997c6b1b711f42cb58d98ee21f32c6bc763069a0e8c135957107d6629c444571b8eca5c6ac6ac4d1076948462e19210ae57233435455878986165a7ecc2c72e55051e0a3808290cb561c43286071fb1634e1d99795874a463a432d58707c621a4432841d077a10042b581490eee556c2fa83a52e82165c44897f9089e2b5c11f81a9319a07b42f19265865a4992ac3c3e3083a0d343c086a910fa21a443282cf2b0e1b9c376860d0c0e634cc6a8dab1b9615a41d28793092e5e541cb58c984a26322c6ac4df0ad661bac69c6070c2a364c9b38b41319b17d4c4057e9896e1ff27ecc3e310d221945ef4f8f874a0e5a646c5b90f26499a4b3d7e929f521a63c08761308d21961ff98d30dee323436d98cd0eca1d8c3af83e3083a0d343c086a910fa53441d983a52e820e5c1ca889100920a04bfc844d089e0a8c0b680f5067a21a441094fb0a460cf4432881101960cc44b38b8916d62b0ca9b80d90b8a0ca47c78fd905ae161cae058d387fe3234c6687650c222e0ac68c5f32d09323636d98cd0eca0f8c20e834d0f021aa4466887d059e5c8cac3923b0dca1b9c3768891074a55d42278397072a0cc410282810c1a181c31987a30cfe1c8c3e38c8d272e0ffc64c977d194532361ff8c8f15e2620464658cf8ad662d2c66c41d069a0e941f197411122113c3c086a9119a18cca27486b81ea21aac65d44f0c66113ac64c84f108a0a2c9db826ea5571e8409892aaa07f40fc44558c7892e16fac23c34d083a611ac62c6b50d7a1c8ac61c7930dfe19dac60c7f705e162fe3798678b1370a04c4d468fa7ba19e2247c68f0f261bcc2478674b17b2c5ca328b1eb17706940698238b17302dc26d851c82ff05fc0b1546d874651b2c5bd713250962d626f85dcaafb1bfcabe58b3824e059ac57d8af078162c63d984df244a5e8418e82d7247a1244aeb58afa4121f02c49c6f3312562b635e8328b1570a041ca58a98c8223c2bc6c6fb0f1e5e32c53c87306d562961ee86bf304d4fbe37193eea85f1904a1793f0b147124423258a1808600f428f5483a906244ac4fc425308962761438889313721f41ca545d910e1fc4a2e83c0b1271b64c49529983524a62bb7c2d131215d5e1fe976eab1b0ff4bab503f8f5a0b3c267903ea5331e4c24b95912a1216fa176c1bd25325632171c2e305da237242bc85726e162664678370884f109c94654d1883e1bbc16894d0aa070ffca81589781b21c1496086c70655232691d88c8b12b502c35e96d0b1271a3439158918de2133c46f57c589a65f12c47d22703964892c46c19311e9196e36c865a98a331443dc5739ae6e5ce42ee557fa3fa48ecabf588b836213942f257a78c865e9ac44c68128c5246e1f782cf0daa246ac43c4d92da15c661f69718b10b517c48958838e86191492d8382b10306a40cf587f8eda1972c3ec7910eb961ee36d87e30f9161e6131836ab0ef1bb4c1d5875874e1decc2147d38dae1f4ac39d151231561c617394c6af9f0934be7586f8bba07542f2586d8dea1f82a20c2cd06665102bb7c1b30bf25dba2dec1b306aa4ed4a4786c70b7961ae0d99224b0d315c43d985b9045e5f6ebed920c8fa71bb426787d2b0cf1b54b9758658f9e1ad4b6858638e06502ac30d277303d617e1999574b0bb48ecab8585b872e5656a27814b2b295d0e0bf9742b0b3052c2dc5857882a6112c2ac3e10e9e1f82470c6430dd60a1c47058538db61f3ac28c68d28c9613e06c8324b09b0e9cb33584ba31e1f1c8c658498dee154439246a38f521a8ac23d7132e5d60b63d6888730596116377928cb0870fc4485485587e25cc419988548d53222435446a38d461cfc47988d70d532484abf46a38d521a8ac20c55924a9) (ReplayFast.packedGroup 6 0x556cc7f876104ca0fa4c4485c1074a10141a687810b3615a4a0c85e723f64f64a2e811f10f6224c1cb8395089e11340fc95fd054621aa132d7c92669024e432834d0f5a1e0420283a5267e0ecc049872f0eca1d8c65c8caf0bfe4f345c7989d059e4cd44458889247621f44668891072a113cbfc8aff04ca1e8c33f930519161b5c2b18c9f0c06638465445638cfe0a04c408ca92efa32cc333856189a22372132c7990c7a18e48d287192335024e99f886504ca259c6df8abb157e32e45528ddb0ee61b6439f85610ac63b741f283a5080a0d343c080929dbb170c6df473f87ca0ecc1d2834d0f5a0ef43c0873f08023b72552d33f10ca09944b38cb9080a635c5fa49678ede17fcc2983e32ad23ba42ae896715495e962e1944e954b1dbc1d28865069a1e0464f8db317ae5eb499a867f11122a949454ee98ede614c1f195690db60ecc1d2840510ca0d343d68781305a224c47f844f289e170c64f8db30e7e18e47745569880a190432698fb320e259e2b0856312ce4cd4444899b8b86600a4b3c3a5080a21941a6878113362e3c4cb85c30127513cc0a88ff11fa221c4388879223a0db499983970126094c4b3533f874a1be44328781320a4cfc3b199031b7e376c36c8bf52aea4cd41988889119a1f9439185c30cfe1e8a99fd9050df22194c818dbf267e05243bb83a5080a21941a687810c9a64242ae855f1ba217d4aad85970b82130ca27956911fa178c43c81a92f4a0e5ac84c641320f170cc065905874a101437c88650f0209943b1989d3206376c3f28bf50db255d499a8331111248ec39188cd112219fc22786330f45640e1ff98d2b13b0f8c1f38bf50bfe6272c7fcbd717c263f62af97deb1d74a2cc4dd5c90ced1cfe3b2873f11e221dc47f989ab0f34a2c4399878b1c717fcaec589d97ea57645f4589b86d65d8c3cf58898ec2513c47f9883910e1fc488e86a10f7561fe0a487770b261704a27583da7824d5ac15c3ff255160763689888b01f1d64c4157a18f6a60f2bc9c42d2b6d5e063d997a0a4a31ecc92855d181d65742b38c6d93055518e36e981ca6ab1b44a3149098bf20ff40d983df0e8e63ac48452e9a49e020c027853c8a43012c290436f8e8e4ba219cc2a72ce10996432826506de1be419c933f9bb61b643f28bf52aea4d54bd6433990ca09941b78bf5080a0e944328781069a5eb499a867f0d02222419c8de08ca71b6c472436f8df20dbcbd685ff0db6540c3b798530cfe1b5c43283a507c615a41a684052aea4cd4198888b111248ec392929310e623344488547289e113c2e086390b26163c09881cd08ce0db40cf84f709a232a21b7c8650bfe1b6ca8183a50ede614c1f187af0b360bd43c0834d171e10143298be906de1e7c47f88fd120e221c4388879112e50a41b683972ff2113cc71966e86df266c4cb8b8f0db615a43b7867f30fe098cae4836f2efa22545f7844f089a1a0c3428247048a54da329c40510ca266c4cb8b8f05ea1e041a683bd0d9e4cfc3cf890511fe23f4483931910e221e444b86530ca20db41cb844f089a09a4234816b048e54da99fcb8f0ad21e0433f868117de191c3c9977d0eba0a0499f976b26654cde26885e909f50c66368946304d64cda132c26510ca0c646c085ff25524f341ff980e86334c4c43283190dfe2fd4aba97ad066219fc2eac6dd0e450c6643293131bc22fd4bd6867f0d024c146ed426584ca219418c8bbf0f020d341d284050ba94fee346930486331f943c986470f5e5b7c300989d0ede15a43ae83190ad221943c0834d077a101499f88ff110e50a40c993fb305a4cd42e98be0a67f15a4b8e944f0cfe1704bc085930ce704fc1af4319adbe1804c4e876f07660e9437187af0f020d341de8405231a10d447983190bab5eb499a867f11120ce6c4d977c863310148c68ee910ca1e041a687ad13322f8418c88ff110e23c42ea9428863315a43c986ff2f825c74a27867f0b825df433a97810b260c64339813f09ad099643282650bce0ce46c088650ad21dbc3c0834d267d0ce6132886531fa1f942f3859b2dbe63fcbc988650f020ce2bc9c3a5080a5e4c99a888924762334448944f320318e42275793880a190c4328781069a1eb45f493b711fe23f4483888711e221e444b911d28520e5c22797f905aa174cbc9426590ca1e041a682651b021dbc2b485ff267f1b6c1d2950319162efcc0797ad266a19fc444987f154b098c1b7426590ca63f413287e491cf1b44340946311964eda132c60110ca5b7c1d283b30f020ef4202918d086a23ccc7f826506730ce4ab797ac86732e3c2b486e1267e4f82132c405076621941d2834d04ca55d4bd6933506760ce43408683111248ec6e38aa5195e239c43988910ace0db4227957782e61ffa132c4051dd221943c0834d0f5a2e3c4cb899b17c22fa434093b7234a23fc47e9577110e21c44788879223244741b685670aca0e5c13282d512cd63fe202886519662fbcc6b97ad2ade3752c7ed8fd313b0f8cac5445f869a62749a240a18142117ac7ec3e717e963ee4328db317ae635c64f58f9898e156a473c8650f020d343d68be9074a239c99a580f90ca322c6bc980f177d602e3c7980ab1ef154429d58a9b15223fac7ac7d924a61f72c79c15120f963c612d829cb0031b7cc00586580e6010401f807107720e023b8c7710bf2))) (q (ReplayFast.packedGroup 6 0x49dc910555f8d6e1662971c6ef25c66464448872d2abd65163bb8389070a0afca0759439faa08048305941859a0ccc470593f88ea165ac9ec2e71bdd49f6374927cb277103c9195939812e00c2c9bc2cf316f0f9c1e047318e7a1cc4353869925960f02b8ad713316e5c543dd59358eee010401f83868aa7154cafb5933834e4ed2ba8c77700e6010401f80712ea164c631a91c8b25f4824c6343c9868a0f22c96c6033257182c66f59298c06182c6c958f789aa63dac93c6f50862502ac92c77d0f02342ac91c243160d648602592f687930b441e45195a32a1f82c44c3e93111647e93b97f8b23b10243c0834d074a3e3c0fc844eb2370fbc47a920926ad4c7e1f39335263e5fe2c8cd3e524ee4b8a9c5c77f2715570e37995c28cd71bac335576f8f5a5dbac8bc25705c16456c8a8516ab431df4ad0591583d2146ab77c7212dde1c8ac89d16f0c9e443ab69c2232da536563098d94b223337c4328d26b21f350c4328cfc91571a04455590d8c22349ac3bc41130ed642e8fe92ba884f1bbc21359098dee14eac83c2f301e20bbac82cd2d10ca339ac7fc4910a7563ee55f9823267a041465858e783a6145ac70c41125660bf2c6bc4df03661792c41c2d12f89618603d807f049952d6427884529695226088816b29114f6e20593daa8e3090ca3858478f0e611ac25d86127c952ce20f83e929655ebe1f497af241247fac16c6f924a15e561f487bcab3f1bf4acf5787892216fa9a5d34b10395cf636e97a0ad470e94ae9d73d089d56be36e8bb8a72f5dec2115337a80a0f9c19995d2a4eb1044bca4d3f81fa036a0b0c07f02c134a6380853a963f12f424e42fda4ea34fc17e8b1f266e137c3098d28a66f49d49d38d3e8dc71dbc371958b0b2e078c28f527585fa182458f4d518b1e076c2ca4d4fadee5e1a6a6d47b29f5351e3b989f29a6b1324b514d1d874e1d943cf4c1f89be48f21cdc6db0fc6239217ecc1f1a520e6c9cb82fd0c0634d2662c5c3240931e62f998e0983f0bf43058d34975b15ac51dc1a924690e6e6a78cc51a9a1d8417e8d350b860e6ca2788ff0fe21ee417e8d350da63474c1286031a7d0e6e2f785eb1a3a609469f42fd85fa353cad78bad1aa10bf617e8d1d14766094c4142fd94760bf42678549175a35443c89807183e3534c3687612856100c6628915122624641d28781116a21f446688970f4217042b497fb0b7211fc0a5852d073618cc17d8452975b28ec30e98cd1a7d28f63b9865c947760b46a78569198a34a451d8a3d175a35443d887912d4e100c6a68781074a1d8493a9225309634fc6a3891512264a4c43e88cd0f4217042dc98d70296057411985470aa20e5c68e8345068e1b4c99b8c7901524df4a334d47a8564fc468e93c71a8d635e6628d29175a35443c88d4d074a1e04b5384030f6260b46a785690b72052c11482332c1e4d6c68e942b122621f41cb8345068e519c63c53c78db2135423d8551278d2eb66628787305a353c17e8411251a247c3f898cd175a34fac3cc5eb27e12eb62f58bacb05b34a4c1684df1a7e56bcc3c582dab5e35448f5982caf030b5cbc05397a72e34fac53c18f010612f4263853cab071e1cac1589d8fe21efac41c6051a7d612e2f385eb033e34fa5d6c8ef17590bf634c984b183e1bbc3788d511a521e44b5395db1a9a33142018d4f0f021d841d29275244a34fc2f587b91226246443e88cd112e513c2e085690b72052c1cd82fd0c66114a93ac761046208bc9ad8d1d2856244c466944f0b8249d2c25d84b310606a469f5883b00e61e63038d50b097601c6a886ed1a52601c6a89225305b181c69f58158e4a1ca436d87e4861b0adc12d830d05294bde15092f6aec7021c06251f78986010c02780ff25dd27ce3b28873119a531cbb1971a93df60543f2981519721d848fb8c8b13e627bc1d983a530963dfc5c783f527ca02ac8c48913119a5c74a2784b7305a404c0bb8139104649a415682a72236572489b582d83ce60b2c29c35d07c1612ec0a91f707660e94c25584d8886463ac25ccb919162e3c1fa918903d260b62f791a6b02b024c96d8c7ea3eb1b6c8fa51f7812631fc8fb809318fe555c65485fd07660e9465c87e5301317ac8d35803834e5d32be5c6dd10d51cae1f8872aaf9313542a88516af5b18c48c155698fd620ec0cc540d85b2069cbe554038dba5d343ac921b2f414cfe3bb8388a5ab0e7c8d2522da8720fdc13598a7122546961fc8ee982923b763bb940c957f154437b92d495770b64a014aa5ae7e4c549f8499788ce04c42cb48c5a622589a2b1c22b06510e7636c98930d1a48b2049c5630ec2024c432834d0f0210141d283e904ca1cfcc44887b112623fc1ce8397072a113c226971d02da03d415184b7132e2dec3fd943b08be23124b3c1110ffd158e04985630eca259cc818aa48ac70e9420283bd012610cc432834d0ac6259c3b785ff3206614c1d9984b154a2aecb9993352f5a6134444867f30f2315255dc86516f64d14c0488890c72600a552c8651802617c5c7496790ca317cc2f8bf490d71f94391479987fe0eca2b1c86507ce0f945fa9903171d024e049876105ea21941a68781080a0e941f4988904ca158c39f887b112623fc1cb8395089a5c7415184b731ce113c0b680f5132e54da39fc3e93105158e3b0826507d262242e082f510ca) (q (ReplayFast.packedGroup 6 0x1d5c322864900da01ac028805508fa54342dd92e51512182c53b59a1857e5432b6ac6cd0ece5b549f854bb896212dc78c52199d4609c475d437ba4320deca5d87570e8654342ca437ba9421ac435c82c30e464864cd0837b10d5688e323864b2b95688678a864f1d494866a5086b90d62688490c87232bea5da290cc7e50d621d0c90c5a218322528435c86b134425da43915a2183221d64358874307660ee43f282bf34416686a5087590d621d0c7a099a103220ecc1dc82bf0fca0decd10c3890b0a1f3a1bdc7c706f5687ed0c974cb343687ca5086b90d86191c03c82bf05860ae47568ed71d8a668477f82e517422fbc224843b050e3a547878b7b342e0ca2cd0c7570e866682d0fc7570e8616540c49433076127265118ab1050e27221bdc7570e86165c1bd83b2b43b3d0478f864f1d5d686eaff8e94b43306d40dc9296b3c31b0c3ac99e107bd672636187593391685e115924895d7304c2078aeaa5231b0c3ac864b0c92271c60989c9080a309494883e0abeb1d5c32286490e8601fc0c681892bea164c2ca850908f9528632382c70c8a528434b48c9a6aa2324ab85a158996673ad09c6b90d621c8c39395df34230b1ccc959cf858a654a6bcc6450c8e673c5f446e38c8a2a9c55199af1b8e1b043ab85e91af2142c3715a0f9bfa13cc78b5a0d8eb2191432583ff2999682e74182e51d0d68263f89356b40f1ae4322864901020b0cbe5847cb3ff191432382c733fd6816ad5847cb4071d5c3a18594b40337e477a84f11df167fe2628696b3fb37bc74182e71cfd67864ce89992db95b8e3be96e2b27b590401f81e703c666bcc9e99e117e964f6af595df0d82191435899e7327a3b5c74d8df50e32147476884f31af209ac0a48c8ab27b112cc9e8e7eb3f7393470882011cc939ae7338e6b05ce37b2cfcc71b1de167de2659952b3eb0adc95059f38eb21d0c20099f183b20e1acf7cbf507ce355acf6c07b00f2654acf5ce9f1d960b9c6fc59e99daa3aac1738e04b3cf3b2474e82e71bed679615582af1d35678e3669460b3c32f842f595eab3bf142c23e59dd8eae1d0c2cb59db87ea5e72cecc6470c9216c424e59d7821266daceace990c9e3aeace9c6d30bde1eface8d6dd07c121ae33f86b10d7221aace7cbf30d022fbace6c403089d672e9a09356b3935b741ef55ffabfe39face3c1d7038a4df2ce2c5e91ba1670e2f585ef1ae54b2e36086b1259566be3258649335d67061a483ed06d566fe358874303ba077c3e759bd80ea01b43a587570eb21d443a181db03964e0acddc1df0a2d66e67578ed905ce3822cdbc229049966d67578ef106ce3922cd9c2bb254166c63a587570eb21d443a18229044a4e0acd7d5d725d557b6af68e94b35b073409f81e326f95906b208e871d0a111474159ab8c8a192cb9358ef859e0d24225844131de4dc2cd4c3490ed60b3c135937126a60daacd3ceab0c9e3c6acd2c7570e86668e2618592918b3a2c6fe8e7301de05cc46259a18b1e079c2ca599f82e603bc3fe92691012208c056999d800e5cb2ccdc52301c158f6092963cb3331a047a059979dc23b342258e88b32b0d1c1ca59938992654acc8ccb7195e1a04659598f8d6e1afc391598d821240ea978c4c725e119c633889129ecb42bc86282e71ec9662e36a91feb313440431a91e2b30f44048f2863d23c55c0e3579702a46f15a491b5483a9061f02b4dc3e90f7d475e357969a9fd33fa429591d6a5731ddc3d0839f23f147ae8f59981149547ae95c8a4523d666163038a34a3d747ac26f997f8c2228aa95cc05500a265fc51a9981149665ec2b885bf0f260bf452089fb0ec24e5451384112571660e3c885712eb1657626f995cb30301a4036997d0b9965fe3018607145a292ccbec7910ad25d62972c6f700aa013c26a92e4a4831df4920597b80d201b42e659798df61e3cbe05055a5824152cbbc4bd098e14eacbac4bd29e216c4016849886130b3418459498f0e1044999575980a201542df54ab8d0252aab34c74f2eb14a060de996aa4ff17d491351958ed26522870c63121c1144e0de85130e9e1d6c8ca48d989e614a4a6b48d38892110c8d5488182d605b47f947f580aa59a23c4c6f1069a10143c682870f12234c46c88870fea22049a2928124fd628636386b7314165cecb98b550c2a373acb9c6070c122d9acb8c1b32e9d65be44b9232a41b483435e940ab2db08bca8452998ae24a62cb5c4df2d4165a620595708fef59443fb9730b2cf090cc9d430b8bfa07d2182c30b0d4e0c12996c6eb265965961f782cf32c7107ccb0c6ef1109657e2f69326b2bb1c042a2595b8c22185459f595990e61aa293ec4bb09391e263c4927cafaf1ddc3d986c109ca5f5acabc1db07115f663d997d90bc95f6e3bb87b30ae21e44bed5265a4ca07b2c6cc3ff31b165563c5845eb107191c3c984970dfa21a43ae867d02525732c3dc4e101aa1512beec76f30f54b2e05b851ea53f1eb43dd8915121a5f74c41469f8c821b3494f935689ff4b2c1e344f989fe1a7c27c59538c8e191434b57b18da617b4bd8590bb2162432b97d31926a94a363b3972ea43f0b3c1f7840b110b22149468733243d4a36946872d11095c8e1f79722b2a31b3c3b385ed0f814cb620c9345050e4cb4183594f858209e2ca6c35b05ba0f82ca5c769309565261d0984ab28f) (ReplayFast.packedGroup 6 0x1ae43618327065e013c8fc8903027b04f494b80d310bb103c2028b248f932ecc3228d4b06f6192c13e96dd18fd1f0e361875907f6100c1f0856306f6103c3e19997133a2b644cc9a188f8719145518de116c11b8ecd583268ac7158c3e187e48ac71f0c68983fb08061ae436186e31de6158c609832f14461914683837b0eb21d0c5d099ab07ea3bc47578f01088209ac74b8c7133e60e1c8fc83e08f871b8c1bd87c30e363bc435887430f921f2c1fd844103c23a5a3e1c85d0dc666ac5d083fb0c8a341c1bd8eed1d5a10e413587c31dfd21763238d0d0c8a21ac68346e38c8e34343228d0707f60dec371886b1dda10fc76b46e387f6100c35c86c317de0c9c6098563943e288c1fd84030d861d64a9a841307c2686458943fb86f61ac43a183fb10ba1b8caef8f010ac607843e4456386f6158c1fd885d0dc63c04aef86451a0e1d643a18d13279619fc7789357122a4c64b9f826333e25d7a42ec3fb0ac6287c51186b10e860f8c3e5885d1a251b8e1fd8f010ac61b8c6bc8d128dc70fec2b186471a1a191468386e333323442371c3fb0e3a19fc32285631a0e1d9c36699ab1de60cc450e8a2106f63c447788eaf1d8e4d5c79882ab04a2245448c9319112e194422884ad02f203dc3fd884f05120bd43718432949738e42258e3687f719142b18d071af2344c1fd867f14960f8c9ab891526325cfc1318a2306f61d643a18ba10e364d54638838703b264f26bcc3fb0ac62e84525867f0c8e34343228d071a221df4ab387c294970fec2b18a230c8a341c1bd87590c961d0c5d0994f070631c46ea932a87f7191c2b18d0d0c8a341c1fd886b8d0234421fdc563143e19146838f0f10d6344c5d08a4b07f63ab413587c387fe31c21fdc6450c9666ac13e83fb0f8610ca525c37b1dda158c51187590e863bfc6ea8445340e0e0a435c5630c8a341c366876710d60f8c9ab891526325cfc328826314961914683837b0eb21d0caf7921318e1292e23386c10d62079c0f18f391c0e147c27a8cda8dc70fe4371486b8ac6287c5118eff10bb0fa4ce48cca8dc72e841358c708ac721742b186e332ae21ac6bc99ab06f61d643a18401070e07340f1813d326a19147888a4b062a4df2779c6470c960adc14c4de1b15e014c35c86c308524bd4c574a4b954e2b04525899d0ece0992435c6e30ac60dec35c87570d861d64325864910ba4dd46f0981910d63bcccab84352bda0ca411880d3046600c409f812eabdb0dec323924717de67ccaf6595786f61b8c2b187e51de20fe4baf58af8eb2687a435c6e310d56066c9a89f0b01f393c1068e128f871b0c35c93750eae1d64323864b0c92491c1bf8329064e10d4069823304621f0a9e5c6b90d621c8a8fcc03f0c96192404e812300613bce35c86c3064e2fbc7874e638bfa156a6f0c37b07423bc46bcc6e30fc927be16798ae90bb21742b189ef07f22dec3228c5506f6192c13e9997180127be42e86e318be191462a8767184a09945bd46e38ac60ffc2b183e306f61914baf89ef0dc62fa43b58de11af219fc73187c70e323bac5f98ee72e3a18ecc0c4e638d621d0c3e481e12bbd37861bd99f91af30dec6bc8eec8dc719141bd864b04fa5d7c74e885d13de37847708563332e398c3718331279610a4ab98d4a8dc70dec35c86b133ce1c8c39287c70dc63baa731c645154e2a8c325827d06f61ae43ab86c30eb219245f78e6333ce0ca404a83fd03c6074401884351d9b08cc0974e6386f667e26f0cc5504d62dea4f7c9ef196d2fbe323864b155f0aec14c456386f62fbc76f8ef3155e1d0c1bd86b90d861d6421a84332ebe0e0cc0799ab0ac65902557cbef06f63b7c6f08aaf074227c4ce44aaf8eb21b0c1ef8edf1bc2191c3a1993507060e14d0c9247155d3786028805334492fbe3588bef1bc227d42cc8ac107ee0fb4cf08a4a9bc32fbc6eacdd513e22e3c1f399c918fd37561f883e5133267245d94cb39ca6398c3348e5a97df0dec3ac874323f12abe9e19a2490bb191c32582f5053a21742198eb9050e655c5578ef307ce2fba557c6470c960bd414e885d08663ae4143837b1dc20e846598aaf07fe3782557c6470c960bd414e885d08663ae432282871baa50eccab485d9d9a2abccd5885d050e191c3228dd50eb21b0c1ef837b07f232cc5f7999787425b761358e9c90bb1d643618aaf07be0f8c76683310c8e192c17a829d06f6191475983a107fa0fe45c78cb3195e32e416686eb060e682442e4aaf8c8e192c17a829d06f62abc7598eb9086e0f3c1128eb7088e3a02557c2f50c8e27241438aaf2db93b3617a837b0c8e689c4e48287155e68a4d0c8437332e3b34ade82fb1c3d68a6323828705ea0dec361875907c210dcd148ec9074264cc6595a298c8e0a1c1998beeb44f191c32582f5053a3ac4323864b05ea0a741bd8eb3074a0ccc5f95a259cae0e4475b5a07b3563b5acabc2fd050e30922acc78b0dd61064ba5437b8ab20dec03f8081341a0ec21bdc3b306f6156432286492dbe11f2be5c7590d621d0c1ff99572a0557d6d148f20a943689c7464559a9421ae435885590fca1c822acc6450c920decafa84c308fa689402194a10d72156497797caabeb0deca5087e5340e57d41dc4f35895612a479a5a2b8eae5062af9c6450c9257cad14cf2f0cd23afad13ce810cd23a52d12c37b0e96))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c40381c903c239cc78d9a0f2d512c7e78b80ed01e603dc7108dfd25ea3a2a575c4a3293502f6d1180bc864f072c2cb40bd905600dc75d804b064e39640b58b1f2ace1fe405e95ed1e2d02f65758ebb064e39640b58b1f006e012c41595670ff2039408880bd270a37f407880ef29fd02f617a80e51056229c26384bb09923c6478a8f1d2c9e168c33481f7017a1234ccd8e2095d73aec1938e5902d62c7c01b804b1056559c3fc80e52bda2bac78b55ed81f203dca7fcecf1d160b0ca074aeb95d637f441583272ace396475d8849114e4e1426384bb09923c6478a8f1d0b465514334801109154e1601e8ebb064e39640b58b1f006e012c41595670ff20444098874b0eae1d643a886470e8657b478c95f9270a3c54a7f964f07263c141d78ecf01ea03ac7458e21009e02540e39620abdb3aec1938e5902d62c7c01b804b1056559c3fc81912bda166c2e655ed832204440b588fb02ae07dc1c98f05075e585c76755679cb2191c32484a32936684478e84ab1e2a126c24e85330b36388410d88fa9d5b128c3a587590ea2191c3a18ead1e312bae75d83271cb205ac58f804b006e1d2c3ac87510c8e1d0cab38aeb00fe06440c68f191d1603bc3fc8ead895257e47565567902601ec07287f9293604040858e211d160804bb1549b8c8a191ca4d4aeb864e39640b581111056559c5758154aacf07dc10295ee864f0c9c6188ece864f0c9c78281831d76012c01b86b90d86191c32483310546559c19482332c3e57b403d80d101fa040424d8e8b1e2e3c540b99604abdb060c1938f050d861ae41989567065208ccb0f8ebb0546012c01b86450c8e5b7474581732bd95b760c183271e0a1b0c35c83312ace0ca4119824cac3f0394b0bc0f52bdf09347455567864e3c14ab380e501e203d40758dfd1d16388404a822901b5559e75d82a3064e3c1475d804b006e191432395672bdb1fe425194bb2cea3c72ab3c6c302e605dc7458f190452542421893b50765526eb3a961ca5131844a5c432788061ae43588c3125120c9c39252899e3e3aec6188ecf05461ae42018183009600dc3a587191e3a52ec3f092890ff2039407a80eb1d163884a16c22704994a260b981771d163c64a8683b30fca0afcbe54c3183065da2193cf050e961ae478f8ebb0d821d5c36186450c8e1c64b3a871b1e2e12fc2658ecf064e3c5429d85b51e320be42cf852518612c7e15182a71d9e559c78e4aeb8b36191c32485a10b523c6458f8f14875f07dc1d78e2101fe0c54b2f8e7303f2492474543af83ee0804a628e8a8677012c15387f882d304240b48391071a39644418f0482d305a41cf86b10e860cecab392891e3a1e6c78c818f2936108c0fb83af1cb25ee471e803f03b2076c77a87cf33922bac0a494ce95d71d643a1838316fe31ba1d7c229044e3c145758e20867766ac751839f0eb219143a18d0306762e741358c6d03b20e0a19dcea3073e1d643a18e3d070e0d9c6364169875e0cec0b4817902de3a2c72c921980a20484af687c286770cec90c9617054a66ac9d9c04b1d46587c12893b2a433585c1d782a5009619143258391071a39647828121278657bc0fb8233045e3a2c7108e732e4e05e490c96432c3e50b2b0bcf1f0e361c7cb0e521981d203bc7108dfd04660c5404a80e501b50ebe90c8e8b33560ebc1c88e591c7a3a8c12881752c2e0a94025833b1e3e5b743f7884705161c6c78e86691e2a603c25d84bd1e2e18f478c580fb3b218cc78c56dda9761c6c78e54bb894652ec2559629b3b23c5290cd9ab075e0e3478283911cb20424441c181336d0ebe71e81752c2e0a94140804b1d4609441b382891092211c41f888324320ebc19d95670fde1a1c78e549b86c2533c75183672935559e38d8f1ea797128cce7961ca513191c03680551426673c78a86691e3939560e281211ca90cee15295671d4609449e58ecf25120cec74588471c6e0a2472c838d0302675c782433b8676603aaf7c391071a396478281810452057aa4dc3631c7a076477a433ba5123a2c41e833b1106559c7518059054a526c782838d08720ebc77a836703b238f2a4dc22b062a4e5a944c0f72db90ceeab38ea301ca0e9c944949b1cb20cec76795ef1d16110407480ef1e0a38846fe8233062a58a2af7d5ef301f388407696dda5223c5aaf7c1812bdb089c2115567b3563b3c9e5c0f501e211147458dfd2657077477a5289874a0e9c1528ea304a2526c144833b109e3b3c41892891d164a4478b80f31bfa4bd40768e20a5eb1b0435899bb29214a4638f8f1ea513111c12080ef1dea58cc6fe81e31c793c460b981349d5b4e1478a4e5580a24df271bc2a507220a226eac1a5252d35e62088c0295d7191c32582f506060a7475d4a1d8ed61da45f347c981d203d470c47c3807e671a371c03f3359158e15d999287f7603c0fc81fb1c1d0dee72a81211c6d04f609e856307f6100c1bd86e315d61f24207885d0f862bfa435c04f00a60cba3e4c6b90d86191c92394cf064d1b8e1fd85630dc604f42028c7f07421f22371c3fb08061b0c3ac928886f7158c20683fa827b158c1fd840d027a0fec201929115d504f61fd84030d721b0c323813d248e1b8a09ec37b0eb21d0c1c399350ac60fec20186b90d8621ac0298ef3065647e41f0813c90d70dec3ac8743070e64d42b183fb0806) (q (ReplayFast.packedGroup 6 0x1f0e09f87c29e2b1b343b392b69e0b191432484c133bd3bd679285a91cc13b8e20f813c9d9f04f43a587570c8e499c2df930d26113aee79886311e6d3ab6756859f0b42396a756cf230b52397a751c18128e53a2e02881251d5939ce3ab86450c921d0c2629a049cb314a42958f209c7b53840564e21897a67626fec05100aa16ea618c11902a92fbe035806d32a52c7ec6e8bbc95d72a342f58aac897f1d5c3a1858e875f0e4c4d2432783165a0205ec121252d003605e8f1b001a38f43588743075e0c9c3e743af8d821ac405e84bf0a3e37f478d83af1ce617443ab85dd001a38f4322864b029209f4751862f1d16076477a82eb31ba2f7a193c1d9064d12fe05e8f1b001a38f40eb8326875f003471e80bd1e360714193c62f1d1502f60068e3d0b0a003471e8f190c6602f2189c04f23f105a6323864924f902f60ed8e8a801b003405e8ee3055e0aac76799ab1d45003619380bd1dc605d40068e5902220c4c09a8b1f02d10c4e05e8ee30c8a192c1b08aea82d304440248f17017a3b8c0ba80370c8e192440e8823105249a4251961d094e3c5424e859b02ae0e445f78eba801b0c9c78b80bd1dc605d401b8051075e12fc41181690626388402387f9100e20fc6188ea306ce593409a8e73021e00341368ead1bfa488c1759a0f27663bd2756c64b0c9200f4c9c4c31864e3c5c0b48037075e02f477181750626388402387f9100e12fc411805102621d6432586490e8601049958361070a04d40878113006239cc04b8dfd2ace488a189c4bf1046014405e8ee302ea191432583131d460104b1e8e73022604d41b0827c862712fc41183131d9e0c9c78b8169075e014405e8ee302ea00dc1b3964d026a39cc001800d2c7a1fe401e883f1bfa0b9c136431380a202f4771817533563a8c1b3964d026a39cc08792912c7905a605e8ee301ca03e407680f301ee3b3c7108dfd1d1605a404a82271d760c4c06d44bf864e2c7c25f48ed856e0c4c95044bf864e3c5c1d780bd1dc605d401b86b90d6249a4026804b008e3c5475d8e2111da020425f92a106261c92476c037064e3c5c1d780bd1dc605d4934804d1e2a67643188f18875f128c25984a72c523c62193c0bd1dc605d409880370eb21d0c1d783271ce6044c4768361070e04d4cd5881d10463b3c4088c311c42011c07592690c8a112c21f8e8b1e0a042c75699b71cb2574492d8eba9d5b063c0c08eac986302f409887590e8623b41c399ab1d9e3b8c322864b0202112c21f8e8b1e0a08ac126807d04f123b605e8ee3186223b47454c31817a3b8c61881691de63aea618d32b1d460c9c7398113017a3b8c0ba8c31026a208c4058ecf1e3e37f41738f1c9e3f3b3c05e8ee303ba3c7a995c6450c9609f278fc4451de93c7604480f1015930c605e8ee30c8a192c575c36704fa3a8a193caeb064e3a2a575c0bd1dc623b62258f1f0e3e3b3a1d7c2b3055e3c7438e8ece817b3c7c09887570e8616545758e8b02e600dc6188ecf01ea0ebc38c8f1d05624caca648e59297601944578183017a201c476881f02621d5c3a184c733b2173478a85970bfa166c099855b001e148c24354c9817a207ca7d48ed820e04046fe8e2111da4e1604380ac95d72bac193c1310eae1d0c193529180e208b40af4ecd862a597a618d291075d2bae57580bd1ce6044c40f813695d702f44038e73186237f47668aeb1d9d3b3607888ed2c492bae5758e8b06c206349734c319ce63b34618532b8096688c75d4ecd9d9a3b3c9c2932b022602f440f813506c20da4af28ea2a70b06341d78107007a02f441f817702d63c6472c84c724aa4bec75d82bf1d46077477a82e52c5d3b361d7803d022602f440f82c31d9a04d40bb816b1e32396426392fa9d9b192c32297271d460da49954c319d162bae73980bd118b207cb3743af826200dc3ab87590c961924d118ebb00962c7c1d78ecf054630c4745817308863c149c282f505f6388402794c9118a00f407d809500623b3406d48c5a99230c4d118ebb075e3b3c151804b15d600dc6fe88ed118953261d78ecf34463aec01b804b017a2c7c1518c311d1605cc2218f05270a0bec710804f05ea207c32586492cbe02740378031021e5cb29c2caeb0ffa2054a9b844911da3bd46fe86c10d6264540e894911ce65bf47104c31875e3b3c05e8b1f100e04c43ab8743186237f40ef8596986302a44769625016a39ccd0781cb1e3523b6322864b05ce532475143af817a20fcd118ebb11da37f41d78e8b33564e1475143af986238844768dfd010e02f4d118ebb163e012c5758f17100e00dc0b999ab1d46488c15087fd102a57b410383af1e0957b62a480c6875f07dc1d781fb1cb24ef473948ed986238841619a231d762c7c0258aeb006e19143259727020a3a8c15088ed03a20d0c73982f5011e0774745817303f61ff440a80c491db192c32297271d460b0c05e881f02621d643a18ef507120da4af680971ce6044c09a816b11da3962af6c6c10d62411428b81d303be39cc7458f1182263c42a7fc36902694bd636086b103d2145ca484c31b4463aec58f94ff15d64bd474581731861559ed0793b383aa3c6a618cea3054203fc161834329320bd478293b3072630c472c54ff8586526e322864b04f14bd605e883f34463aec75192f51bfa4e169c28ef505d658ba9c2cdfd017a) (ReplayFast.packedGroup 6 0x3740e3812f33b214ea72ac7570eb2089c111812e9c57013c3ab8759049a30d4113812e9bab13140074aeb95d63aea007c6c10eae191435886490e8611f4a4985fd001d2bae00695f31e7a18ac79b48b78c8e013c0298e231c5638a470b866915d516ee2fa92ea801f075c28e4007801a001c007800d0b76191c29192671cb116ee00685bb0eae57cc3a18593116e1304291818f0c8e499c3a585bf0b99324620e813c98eb05aca6f4c3580ca093245bc4c10216063c78288b70442093245bc051031e02ec021937d2a32057412645bb801a3c1405d80431caa00342c386470a46499caf98ead0d821d5c2ee874b0b7602ec3e1860514f5003e323852324ce14ac7464007801a19143248007001e3a3425c847d09d222dcaf98f051d2637bca6b821b1c9e6764534c62b1d2122de323926701761cd635c86c10a81068e31b8e92801f00343228649001e1304782847d09d2068c6ff94d703ee042c39a8e5b0302093239ad2231012208439a94fb1cea071471f41a389823c1408595f30176010c0d1889f80aa1d2c3ab87590ea21d0c9be813f0b2667649c141a380aa3aa4032c1a31ba9003e05d800d0d721b04323800f001a019405d86c10d7214fc32286c30eb2192c3a1927d12ce3c5c71f994f038e0774cdf8ea524963bdc1ef8f1a80cb02ec4b3806501760324793889f03be3c6427481c71cea12d4076854f116e204410a94b8913f02ec06486c10d7214fc03280ed008e010c322864923f211f478c806d0102130c0e581e126fa672408785ff18e9032635c86c10c8e003a032c0bb0d721b043238f21001f15049334007817600340078065000e032444f896783ae076c78b489f800e0324360847f0d7202ec29f86c30c8e227c78484891de657d475f832f060630d244fce410d821ae405d853f0eb2191c3258743091223e4afa889f1dce66ac753838706ce324244fc64714d2042402188f709861d5c3a1859303be66c492444898d721ac439240cb84524eea064c7570c8a19243a184c12be6042c23e84e90192535c0fb80cb2d3a164a065c0c90c8a1924260847d09d2535c0fb810b030e0932064cf05008e381c25580cb1bea03ac15880c9091220660c082212ac112267828deb038a37a414cc16b12cd032607584c11e0a010c6f680c91bd60834b328815104220b414c40c99bda023c15880eb0956042c02380bb00a24bec0c0937d021e04846f487ff02ea37dc92a82bf1be637c417d825101925514427881881973c1426080bb0086032c6f6808f0912227c02c80c7102a208441682991bd601449be88f7024237dc0ba8de8913f3c14af98e050216227c17a99f51be60c0c6fd88831bda12240478deb254317442d494d8819757cc23f874b0d721b043ab80cb0bba088411285451d631f84767489f9e0a02ec0218ded0912023c0668815104220b414c8deb00a24df40878121026637a2244c10b042608346fd88831bd5032eaf9810b1d51001e23f800701ce03ac2448f050e3a37d2003c6450c92131423e84e908fe001c404881524461224af9810b1e0a1c746fa889f0192032c04781f71bda3aa63ab8743049a07146f2c18f0b25227e17a82fb336637ca244c0bb113d001e3228649098a11f4274847f01761ae4360800703ee535c2448f051b2f1c647044299a9f604646f4964f1b2d001e410864508fe02ec3258299000e021c047889f1e0a37b40e281c91bd2684409b994f2c450a6605d847f0532191432484c508fa13a432380c91026201c057889f0216093403e86969b2f161c701489f8d721b04244c53f1c021b0c3ac86450c961d0c0e399bf03ba075cca783df07123be47208f1b1d4d0a663228649098a11f417a99b305323afc17d8ed1058a49f436086b10a3a040c1a1429985ea66cc782871d053200d46f982fb1be90a6614c810b05ea66cc0238eb108d63acc15781152d3a3b02235c10b24910a66085804705f61c7414c92491d910a6615281152d3a3b4a08ac4a908d5019632286491d1e1304af98f0508fa37bc2748035010e039c05794d7101220140fb881101920bd403299b31d020bec38e8e8280cb208444c80471d2a12ac0328e910b0e38c4a7d8e4f022a3a140ba82b30ff90456d118e95095611fca50848d0b365662032c4ab008e1d5c3a185c1113e164c74296151cfe0ab4b8593c31c9d003e754800d0c5a3a4c2a386c108fe1ae405d853f24fa1914323864b0c9217f423e8081001e01946cb400f8c8a192400685470d8211fc35c80bb0a7e18b47548e930bfa11f4040858d1c6217fc2c0927d1d2a3a446f280ed008e191c325800f1b3e019614c94a0801f05dc01b84a70ece4fc4b6a8913055a598c032800f022e045445784892f2e5a9293ec6450c9213142fe847c9d5318b4754800c9e3f0fbc3e04ea98d8211fc35c80bb0a8e14fc076804700861b0c3ac86450c96192478f8f170b02072c0f081db014e0f7c8fc847d0bfe01b404084c50062043c63ac7590c8a191c3258279299a31d493e8ea92cc64a4614c9328a4fb3c6c77d8eff055a598a63acde91c7638cc1758c7517920fb45d251f9817617f478b4f1f8d861d64322864b0e86071c0ef99bf03ba075c1ef8efd1c8a532c322864b04fa3aac78dc36918eb31d464a83ef17053c663ab86450c921d0ccd1847c9e2f1b0432286b10c92147423e806d334a))) (q (ReplayFast.packedGroup 6 0x130423e84e90c8e192c91188090ffa0a7c948414781921d5c3a18593027e0514003800d1e0a191cafc927905920ce40a3800701de00d4323800d098257e493c95fb0c8a192423e84e91e0a010c325804f020200c40418085053e0dfa259c0f501de37d21bfc1a30ff2201c05783399c0618e470242c99e6a3c8c25b8f26834705ec0b68e5e828f389c31c8e28828301340258ebc81933ccc00340b3807200d46f8406581ee58e2007c6b90d8214ecb0940099da2112c7734007801a02cc0048065000e0324007804f0346010ccd78043009e075c189818701fa1d2c35c86c30c9619241269a17027e089c0a0400f801e192c02780fd028e068c0c38645345609f402186470c920ce4041813f059200c412680d305390ce600786b10d721304392400f828e068c38f800f009e03f40c380430c9619240408343027e00c4069824c83472bac0a3c0fd031e093402780430b0e66bc3a586b90d86192c324822b044e088c72c8e5502831f84018935d1d9d04ee11587e08193002400695f30b02001c0e581df03b616ec007807f01fa013c021874b0d721b0c32586491c560934018822b044e4d74758400780ca0024003800d00861d2c35c86c10d861d6409d85812be638940e581df03c216ec00780c91c22029c70e83df00da01ec03f99bd1c4614fc94b824d0452057470f87e1077e4c340d1413b82760dfc0a3814100860ce402a84b9019230d4782889e86ff1d5c3a18de486730504706824d03ee0ce4035805100a622dc7078e17341a58c41c883b11c350ce60a0824d1c52010c3a586b90d821d5c36187590ea21d0c61a8e1106720774cd8938326fa387c1f0815d0fc215142e8813d2aa2184420e992d1b050ce67088e231c523c6402186b90d821d5c36187591c3a0f7c0f98f05016e389429f9297025e08a470f83bf0ba2068e2928d26828f1b043ab85dc8277076c09d41418c8a192403d8ef28277010c358874312ce07640e285bb03ae13043e787c3113e22da032c00901660034032813b0e32259a09dc00d000e02cc004806502761314322864908fa1d5c3a194928277131438d8e1933fe386c324864508fa1ae436187590c8e1d0c2c38581031e54647068ea90d2e5ae42cd82bb1c2a0e1c1948367049a04ec11482251c1e230c708413b9c2e386c70f82f9071a2fda032c00d098a1914324847d0012010c36086b101fa019409d81410b02063c28e8e5904990506006800900ca375209dc4c50b0e003a032c719016500260598007001a1d5c3a18e130012019438d99ff027657cc78d85928277003405980071c26019400484c532a63a1474182af1d1e03e47188175006e192432284c508fa013c02186c10d62192c15d82c11d0239fcaf0804b02763a442c0851d012a00c4087813510462094934964b21e20e44cec8e4e8277012c74180f91c6200dc2e084b31ce63c5c97b40658c8a192400484c508fa013c02186c10d62192c2c3858d1d220194747851d096603ec04a8031021e048409d81411c9e4b8413d8171053e0b1c15d82c51cfe3a147408e8300720e4412880f90a41019638c800983460dfc0a38e7f034600244768e8104a2191c75d94a11d2a3a3425581011e0a57cc02780430d821d5c3ac87430b2647dcaf083870bba07b40328ca3013a180c19c400989823c14af981471cfe1d5c3a199fd06fe00242c9437f8b0e29a20d1c37f0b0e3a44747858d0345122620582fc86ff3a5474784b51c620dfc6f780f309123a240ba81771d0a47dc7484e89828e39fc4768e8104a2012c74a82ad0072010c3fc881f1d1253b47324e8991da3a0407f804f0c96192404e963d0062393c087852107263b34744437f9c623a3c1bf81771d2216043168e9286ff013c324864b00860254018810f1c623a3c74a81471cfe0ab43ab874306fe03e474188ed1d0209448fc82f5062a49f49848135103a211caa28e8d09726764ad59490a6130d84bf295e0a4fb3a2473f88ed1d020944087809501f638c43ab87591c9e04bc1c981d12a7e3a1c40e94fea3f3013c324864b0086025401880fb0eae1d64b0980db23f2019409751f98d721b04323815d2f7d0dfe74a81471cfe0ab474784b506fe013c324864b00860254018810f0ffe38c2575c7570e86164a1bfc7570c8a19243a1804d00923a3472784b933b268120a3ce95028e66ac2444147809e010c3ab86450c921304af9810108fa0dfc15f95e5010606440a3437f8c8e3aec74684ab1e0a37bc01a86450c963a1457599ab04fa496c74183611d0203c41748e8706fe38c40ba8139103e0cea575ce850566191c75d8e8d095601343228649098211f42748f051bde29a42c38e31335605d474180f1243929a6af98a691d2502ce0038aeb1d2d00262c38e310c8a192423e84e91bde010c8fc88231016210c05a80b301e20024741954d23ee3a128fcce31009e53ec727963d03d93c86163925c9e373c14260871d1e2e37bc74180f10c8a192423e84e90b0e68447188e8502ea02d4404882102720d8413d95e09e2f1914325994f33f93bce23e8ea98d821ac408595be9cb3192c324804f012a3aa2575c00d15d63964085818f2d320934716874b0eae191c11385bf1d7714cc9334e59898616042c38f1900861b043588e590a393aa672a80309cb3040c35c86c10eae1d6432586491c5a013c04a80311caa) (q (ReplayFast.packedGroup 6 0x3be402c86c30eb20ce478483d9083a20f4421882300b6397405e94ff1c81016e02c805b01ca0e4ca9f441d84a2016c07286450e8609c413783f707d602e49f78d48867302cc19c82c3032e52640324339832e03dc032800708ce4bd419c437b80b201741bd4197816603a40cb871f1c590a3e29985ba832f065c3a181d3000e119c02795dd0eae165a0cbc04f007a025494b80b311da1c7432586452e4e015c072874b0eb2191c259828f25da037c17a8315120610742dd819708e25fd474c8ea51d4204f43348488832f043c00386c10eae1d643238e4d025e39447298e5b1966079412884592a8a0bf42f18197109116ee32386492dad11c6003841d0c9e0254072828f01be02cc976804f007a4a5c476874b0eae1d6432286470e8602f40ae97d92fea05a409e84711c6a38fc6c286691b8111c6003864f009e00f404a9297021e016402e80e5017213a4a938471000d1076059871d08390a3e059871d051e107638f8f40851f192c05986452e4e025425985230a66039420e81ff051d107647680070e961ae436187590c8e39a47338e4d1cea598412887e90cd222b43f083e11ce20bf4427813d083e5512147c64b01661914b93871d012a013c01e92970966148c29987590e861d2c3ab97d911da016c072800708ce1ae436186470f921fa43f083e10b7604f406d82f5104a67543279a212cc23a8433488ad05fa213c20e828e904b19143038b508fd308cc18a80da8f93001c3ab87590c8a191c0978e511966079432796071b8116ee06c80b30a4614cc3ac87430e961d5cbec86b90d861f841f0813d0b761c7c79445bb809e00f404a9297021e02cc476864b0c8a5c9c02b85bb0e3e3b1a2ddc00708b2191c334966105fa229c0cb8ea1083e10746064197800e00ec322864704a2193c3f481971b8112ce10280b3012a013c01e92970eae1d640a5812f03c6192c3229727021e079425988ed00b2017407280070b76037c29185330f923af422c85a906f70dec0aa47c98eae1d640a5812f021e02cc02c80e50f9257f40a98ead07225af416185a91dc91f2602e805b106220ac4178845106e22a43e488251d4a3bdc2e88251033a0f9c1f2826c904b5a2c00347c9800e5a2c73a45dd88b2121a2ddc0b3012a013c01e92970eae1d640a5812f062a16ec08780b311da013c02c80e52bfa054c2cd81690bba0e4c1c88f071dc2593c161818925e23c2a2eec10f1d723af41c7964f1d663b0416196bc8b7702cc18a82f503c6013c476864b0c8a5c9c02d8831109e16ec2ee8eb9087a3ada2eec64b0c8a5c9c01e805b01ca0e4c1c88ea11dc20944161871d03120a2c0418f0f097619a478345bb909e16ec21e8ea12a4a3ae22ddceb72a4a3a7a259c0b311da016402d80e51d563b0c73c825103f212cc06f82f5062a3c341c9884d02a512ce0a5805900ba001c29185331dea3c940aa845906f720bc4548486816703d407b87570eb21f242598ed1009e025401e92970166052c1bd8ed503a60794097437b89661f2402785e7007a025494b82ad800e119c3ab8743027e165a059c04f007a025494b800708ce1d5c3a1837b0262165c006c50d2921001e0068007104a02cc2598f0512cd02ce00385dd02e600dc412800d01661604261823f055a20ac45b8a691e7216ecaf5819134461734761859b067623ec2558e6133b23c922ddc8b7001a02cc2c080070b0e3c6427485dd0b76381444f8e7900862bac73080512c7a08247144aeb840a001a534c8b7001a02cc2c085871e3216ec35886c10a3a1c6479e42ad801a02cc2ee8007103e59bc2c085871e3213a415694fb14d23c145758e8b1cba18ec7304aeb801a02cc2c080071cee18ec73c4a69801a02cc2c080070c5e3812156c807103e0ab24b3c825000e03dc07a8ed0904b16ec00680b30b02161c78c84e9000e177445b8e0501de29a47928967104a39e2534c00d016616042dd8e050d62161c78c86c10a3a13a4261864724ce3aeccec85231c52398410d94d692cf001c00680b30b0216ec45b8e0501de1ac42c38f190d82147438e8f390bba05cc01b84e90956259c71492231012201ca82833b05663b0cd118eea92cf003405985810d62161c78c86c10b76147438e88b71e7238142ee80070086013c476963d1d8654f473048b78c5e001a44fc0ef104b59bca3d96a88bbb003405985810b0e001c3178e448b77001c31a8007001a3c1405985810a4318bc796437f895649a219ccee7088e3be2164d6c90ff10ab6cce80ae84f7688c0a041a382261ffa059c007001a02ccaf98f2a828f0acc1568ee72c2a3a9a05ec051017903260fd94f48167001c00680b31e0a3cca059c0b30c92003432284c508fa001c36086b10a3a1c740648ed30c723b52064c0b3001a131435886450c9211f4360851d0eae1d0c2c9813f028a010c0a3800d008602cc26286450c9211f43ab87430b260514a0c827b0d621b0428e83390192001c38e84b309d2191cafc81a324f20b2438c8f3686731c74cf282a905463a74c208e9885930b2417386391d550b26afd921d095218e479240c98672001a059c00d00861d5c3a180c91e0a164c0a2813f0166051e324864b00a200c4b1d815f02c64df406a96d8816703243ab94190c8a192c0a3827d000e191c00695f924f20b240d195fb1e0a0ce40068f050166001c07486450c92) (ReplayFast.packedGroup 6 0x29e22a1c53714a6150c55087b98ede24222a1c987083a50ac48c88970a860cc41fa8a0f0be310442ddc3a50899150e20e861114ce1854507895110ca4a1c51b4537883a1f4429b87e5083a16ec33f80410dc217c42a1861114cd150e0208043343a107437c88eb0a8517ee303841c8be300f402194628b77107401e804300e601d437c94630b7629ac30e8a8f11d6654c7a045bb80821b8429b803d0086518c2dd884d0ec21dec2fd879d0b8217c22fdc761007a010ca3188ff0fe21ee42f3893d31421d0c92885428be300fc02185910be2150a2ddc61114e112269ca84888a6f01c401f804300ea1dbc2fd8938883b14dc37c85bb0eee1dbc4f88abd126a251c52d841d0bda2a524a3c13d11d617ac54a45bb8a6e16ec52d85fd127b01c401f804300ea24e62c895650b2d16ee29b85bb157a2426038803f008601d449c8569121124e601f804314d116ee29b841d152a17b449a85bb13e124d629b8ab711da2a8c3b18999143e0d1c1d1922c91db010402187730cc71b6433148eb8be2628492848b78ad600fc021876f11d5107629b841c915b17d4387c071007e010c03a8591244e173220ec07100de00fc021807300ea10744b085f5319a1c3a20ec56b27d21072455c6d3313914de29b88ab115a605c4aa8537115622b4c0b88b70ad615a44a58603128d22de01f8043116e16442f38537115622b4c0b85950ebe1ddc3b9876f126a25444ad86cd0f72244c46688ed240e251a476d81700e2005c0af85b8916f22ac45698170a6e01c403a85c10b9a5ca449e89393112576c4ad48ad80e200fc0218075115922ae4768569116e22ac52f860314c522ae476874d116e5fd445549438b861dfc3d048ed928622dc29b8071007e010c03a85950b9a601c4764943916e14dc3a097f511db22ac4a148b7916e23b429b803f008628542fa8590942b01c403a85c10b9a601cc318955085624e4c44893c916f00fc021876f116e15ac475c5f30b2d22de3b7853700e200fc0218075116e252cc03842f0b9a16543a688ea916f1dbc19c8537007e010c50a895512a222dc3208763127a291c2b48a698bfe165a523c9470b86157cc068938942b01c401f804300ea601c484c5cd0bfe1642476c53700e201d44ad8a71300e173454288ed0c2e2a42476c03f008615acb6297f4910300fc021931a8e1f17342c8453783ee01c4037824d121261943bb836111da00fc02197510eb616540ea824300e201d42e6859b0eb61d643a78073077207dc00b815f0e0600fc3ec87e12eee59a429b8ff32052220409c8111043620747d68829063e055c1c890888a6f07dc38187b100de0054021821513de0c7418a831f01ba14cc29b86c90e1e43ac108803f007a00cc0208f571fde40cc8209037206a05d407982e7324127be1088f9692cf0d3420783e90ec251749ec887b11266472484c1f7116e23b400b803f007a00542ff85f5038610040f549039206279c1d08a1491db07dc45b807100de00fc01e804300e601d42c883b911da09342e685690b2e1dbc20081f492070e941d389ca91db00fc0218777326a237e3ad8596916f01c401f804300ea5164456c7410e9a1e442e6859491571814309894a911b0b64484485782f2403a429c2a13191213636686d5130d212650489db07462a3a41eca0114d60e8c4ea4825943227ac1d18ab28fd31b544f747c9810e039c71e97628bc71d8c45545bb956e287cba8809306aa291a2bec64111be214c9b845438c0e184453144bfa7821e92259c607149d12264f8860713b511c69aa83eb10ad107630a861314e90ce63b6980086272234ab8424180a6013c36386bd065d07f60fe86210c5229920fec9450c3a25320cbc3bf0331034e25c951e817b06d41ae974c81675534a71964c80cb15f42c4875c80bb166ca72405b800e119ccee4057800e119c25f4013800e119cd01400f80ba001c07780e90166003cb0d8de70e3a23b47038df3051e37fc22c8669002637ac02b8ded023207e402d848b0a8657f202dc28f0b5237fa02bc007051e37fc22c83131bd208142d496bb11f5004e077800f0166586c38e8e0701d2379c4768df3051e37fc3348057009e58f40094057800e191432380411532193c6f84013802600fc05e800f01de02cc0748de711da37ccb0d871d1c0e0a3c6ff8669000e191432399ab1be2193c02b823304822d6a02bcded0e961ae436187590c8a191c6fd83e103fa0bf45ad80d30fc23b8c627401381de003c6f680b301d2379c4768df32c361c74703828f1bfe19a407280070e961ae436187590c8a191ccd58df10c9e004c3f48dfb07c20bf43f08c911a01004e00780ef016603a46f388ed1be637c412880072c361c747038de902260a3c6ff866908b2015c02e803b004a021402d8dfb03fa004c3f588af1076598424586170335016e003871d1c0e37c43278de90eb219143a18233277637dc1c381ff06ce2bda007c0b301ee03940038467032e019497a80951df2016c00787e90671016e00384670d821ac4c7380b8801f03dc0cb80b3000e192c32297271d4e016c3278f2f00ca013c01e8095252e119c97a8ef901ca1d5c3ac812f001e0ce621e8f08801f0b1401e874b0eae191c3248315001e5adc927818b0b71016e07b864b01661914b9381971d4e01944768ebf04a2013c01e8095252e043c003846725ea)))) (q (q (ReplayFast.packedGroup 6 0x1cc03a83bb0006271c55b83a7002e19fc00a92f30912266200bc091156e005c4768aa2802f1ee40488abd07e61da49ab8913119a5c7450f40158082010c330400380e601c41dd84ed000623b454e89030156000c4df8489131d000e1f9876900e601d41d380150c9a1b349ab89151226246498c8873119a225c00b867f0d2e1e7c9aa973f0ca21e9439b8269095e0db49f387190006113c2019538800700cc001803d0c7a3de2001c0ef333e000400180ad28f65cb200bc3a7002a0fcc9ab8913119a4edc1d380ab0afa26ec244898a802b010402180b10cc202c41d383f30dea02ac0388019003601cc03a80150afa0a5c54c877d002e12742e68a7d0b8644cc8d04017815626e4c138a37141e101c22f4015815601c40378017002a036c126895102be3e6a058c0ab0162030e47689b881631da41f9867f00e201d405885cd11da00fc0218a7d0b224e2c2f3875281631da41d3867f0dea02c4c1388ed146e283cb2894012e3502c6055807100de00f400a804301b609342fd854312a2104c12190cd21aa3d8cc8c8fb70e32030c05890ce8bf701cc03a88ed0d2d13b63dc84ed11da2a82276c7b915660e9c0398071077613b22bec78f015600640398295264113b63dc80ab138612244c944eb86925944b0095b0891302ac020833304d64c8c8834427812202ac4e3867f0d02411c4dd441da2c23dcc175910e876f0b4499643398ed6516a184c6db0dea1c8a183c34929a102462448427076e0ccc2be86190ef6615c4928897012227acc3283e30be22862048c57d067202442fd89de81231b6c04883e30b31024621384150dde122430c877b30ae248c43083090c821b441da80910db60b341998307124a225c42c857d01564c8c01f803d008617c422882f105de08fc074841d22b2619427589d10c0207d220ec041008601cc03a841d22de644c275917f015e52d4406441d899a00f402187c70a3e187427684eb083918761ff89d08c3315f449a45fb87fe61922bec48901564c8c2138333082a0b3437783b70f5201041f898750bf61e0c55987af06721b6c54e8aa90da21fdc13586470de615f451f9109221613341e686c88bf7109c2449875076e615c49188592e622acc19c8a9c891312241db84271326619401f804312d2263c3bd98571242233490285c10b8624e44be4489876e264c4c78427082a0ffc4b483e30ef6615c48f888712020ff44b84427876e02ac4e188b70c0e26d220fc3e9083e12221dbc8ed0cbe02ac1db899f12ca26e42139221122a4c649aa867f0bf626d430e8619135e26c4a3289bf303a26ea2fdc0ab12ca267c9108913119a02ac01f80430bea16444df84b38b8248121dbc65f076e261c4b483f326ae24348fe92bb12d90ede32f84b3076e17ec910890d23fa4aec50743b787ea0b3437783b70f524d5c34f8915121a4c648fe92bb2f3a13ac90b89ca8cbf02ac476893d0cbe25944dc89a70ece619c4d0465f876e23b449e86d30dde1c3c4c38a37059a0fbc32f470f876e24f436987670e1e52cc4b8470f8ece19043bb86d3123627dc4408787084a635451846898ef61e82259c7670ed217ea213c0ab0ef626fa1dbc42712ee00f4021946312f60edc30e898089130b44cb04427884e1ddc01f8041267600f402184b3144a518c440848889671b541f782cf32c612ca32fc41f110912ce055803d008626ac9a19463110a1bb44d744899452187451844278fa2109c24489d0884f23b4055876907ee109c4dc93e504d6244c43994c71341109e3b49221121a47f495d9221121a47f4055865f14aa26ac3bd891b084e18445128941149a4a04259465f807a010ca318611140117ee47689de8a871b6402080430cbd14de0b1823a883b00f40208043221a3dc48b582eb0f8e456214cc04905310ede01e804309b217dcb2240ab8a6e02ac4848543083a01c4037803f008601d44fe8865144a24f44e887b914ae0edc2f385eb0b22293c2e698cd03665f3a1dbc34707461d8c916897681571ee42a1890911961a0433f882501560edc20e893d1422219417e43b78eee01c401f804300ea51942e685950eb65d42055c5fb119619fc2a189090d0220941db883d015617d44ed43b780e200fc02180750b221c3c2e69465151502ae4848543119617ec20e877b2856244c43986810cfe1d8c05594651316284413583f706970e8c1a3836a815701cc03883b72856244c46686890d0e1d8c00b8163069602ac2fa8848869725b4908897c815709aca158913119a17bc3b1803f007a00cc020922d1ed2400c3d0904b068e0d2c055816b0b8622b602493a0907b20942fd88ad152120962a18909119614dc03780750ab62094484841d0c22280449e88651451209620e8071008201cc475883d132629c41358549076e209488a483d883a50ac48a8913263221cc308897b07ee485c500883d068e578a475c61113a9232e2fd841d1212150c465861114c625ec45b8a710bde23ac552877704d62752465c5fb1212150c20e88ad130228244328a31127a276c9aa88cb2e3524f61aa975092731dbc9b14909883a1f443dc87e5083a14dc3dc8ab314aa17bc02089391212448a49cc41d0a86263c135893593ce1ddc49e89098c0e17d454745438a8623b454e454391da150a475c77b007e010c3b0942b122623343ce938b0b8216542b585690c0e) (q (ReplayFast.packedGroup 6 0x1344caf85ed24dd2a961f4929e954705241c342b5856a5ef2550d697010e38f254ec5572bed2a660ac922f2d2d26c604d80b893431d34a0c498b8ed609ac4d0898b1296110cc2e886e8ac31eac2b049af87f226c232ac6cd0caa26ba54ac41125652a46c4c92168cab4c5401c803b0ece1952547c119041e0662545c2bf29512a1607882a326223c72421d62f06d2210c41185188007000c9784a7d8006378253cc003339129d600199ae94e3000cbed4a6b80065f5a534c0032e2d1fd600187f494cf000cba74a6380064b7252fc0032805296e00198a694af000c9744a5580065132529c0033161293e00195b6949b000cada41bb800606ea523c0032e710bb600182ec9487000cc344a3f80065e4a51bc0032f65125600184949463000cb9d4a2980064a72512c0032e41287e00192fa9433000cb8f4a1580065b82508c0032de5283e00192ee9413000caeb4a0180064fb24fec00327d527de00194848e93000c3a449f18006512a4f5c00326fd0dbe001836e93cf000c9c049e38006444a4efc0032705276e001937c93ab000c97f48f7800623da4e8c00323e1272e00192bc89af000c26b49c78006483a4e1c003252d2476001891c937f000c92a49bb8006493a018c0030061020e00180829373309c1998bb4936b3e04173911e814b029427349b1800667244b449af8ece4b4a4d5c7b130f908660d3842d3149080e1018219040e41224d3c16f02a51fde0c687f6822b013408a49a187ce63ba4cfc18724311a7e3d3869e9333101c99b49638f023e3a412c769245911de025847688331d9c4b1401588320052051c0a3104902c602680b093271ed455d498f8d9a4a324c5c3eb3351261e3b499c093031b5478f485d882221724bec0fd342d154e26a855292f71064caa451982d614622fdc1132c69177608085fa89c312942ee407189c201c24bbc3f53315010625e804086131f8c1844513885a144a2b9c573314525c6073976292db1b64ad749698eee4fe21c1c7770705259611195bc90071d94401447784a211da4b1c7a7285d16f61fc85bc8cdb1e2c336411b8f56046a4adc7932b3d25563bb921292a31ddc925494b869256c24a3c7a72f8d0c663b5831892831da4b8c493d8f565f1249cc76123f524d6bdd9164924f1044ba0491b807659da428c3e72ba9140e15388508067000c26582c525fd00062788005101202bc000800b006502668228503013256ea30ec21b02d604442d4861d2c192426bc183e907ea2b1a481c90321ce087c7e24903841608247f146a18fe2221c1a495590d420f02480d90b264d23b6001997091d7000c36199d09103013c02a853d110123a612183529197420c7f68201220123263c997c0916f0ff4aec453f8d5e1ad429f4881910229dc309896291632914442cab510ca286a440c6110c2a2512426c6df2a0521260bd81790f4121160348067049920f6262847b0d2d209600182dd2dcd145e55f933d058a154436e84d53046145c0828467000e5e841a140b384a202ca1c3c777070d203604780e903fe2074408883529721fee302819a8fef52bc12647b9962a17bc59147a98d2249b23bac2e91e391d4e9bd80e101ba156c04f86f92dd11c3e308860516b1197e0018d34816312ac05842c9806a0b22328c1f902a9187640b88a9018e002c243446f88b212942374619806a039c3f745fb8a6603722ddd3792b7515f606c8705085223a22a1c0030e0a1e4c24b867d247a61ec14992bd26fe05742df44ed81de5aa2244c1850b5a1732238c8cd10fa1e041d1971b072a19fcbc6445f87d60b3c1a4826b0ed61b4448a8913121a4c6442c88732476485c177990733820dc41e384b1055e05d40d144278ed60fac1678471063210fc464438980061d5490d92c8870b0b3c1f3982886a70f9cab883a72a210d461a383a306710a5e14b90e7087e435214bc44b309909b6001874f0eb65d64c518030818708bc9de40b1807251fa055c77706b20e2203ac181024a5aaa039c17102a901c616d80d7014d010e45e923b116101062d894f1005a127201fc2cf31824d1201ec0030bfa05243bb83852aba1d6c1b74033807613c425693ce80334d14904920a800702ac00180c3000602ac4df80710ece02ac00189a100e6006414a8075134e109c39f88ff2e39000e0018075052e25c2001c297131e000c14b89270065000e03880030082010c3658775109900ce0388761080e0fa4168829700060d8401f803d006601048ff97af1226243448c80b1119a48ec44b8337066a0f041a2873706a20d4cc9a839f089e1e7c3d084b702f649a43fd87f910462114403813504da589c7a6429780ea0a5c203840d13ed0a5e476833300e20fd403a8297146e672c4fb83a5147d0a5e47682cd066601c41fa86d5016247fc9ab8a9c8163000c48689192476225c1e0844d068a0e7cc9a4091868a0f0203ac93d000501c60018777007e010499d87b9148601c41f3899280e31ee455987b91486286403880ab13860b4488e923b112210642dd40718f7202ac4e18333132501be806836922c1006e0ea917c802f3f5c17d912e802b1e2cba540038006279c3dc800313d61d8400a801b1226233400b401b80061ee44f593e512d1005eb8e89ca802b000c4f380030cfe00544ef809113e202ac00c80730d02278c14a904680070244055807100de) (ReplayFast.packedGroup 6 0x4cfa73bd1030892470a73ac64f05ce00521bfc04d06fd39ce22290d89ce304940b14e69830203f4a164137904204da5ecc6dd2f912f3e5ec8bce9ccf5ac42e64e5f91f6521ca7d4785897a1e1272ec03b279d396e0ec85969cab181c3088e549b2b18246ca4e599a8a101467f4e55b22236420bfc12102fd206e35886c10a35149e29394f510361382728c0f30fde1ff440888092d2e15240574e4f84524f0a726d50101713916a1880309a9b11d401844bf8ec20fcc1d384bf23fd27be6a6821513dd35367d6821b2051187625385250c3902b66a680ac8fff05d43ff4e238a56388a71ecfd30a4e45ca4dac5290a4a3f92000c4ad0001107620e938d136938b61d2931e89f3119c27c4e2b88ce63b2239c473006138a62e188028cbf0634085865e87131d641c44e27887e4dc2712c6d532c9000e02780029c47039c30e4e1f84ae09da70ec17702f605f47fc4e1b806e53ca70cc6592de259b270bc10709825aba44fc4e9113d3856457880e9c1b196492d4de7822259ca6d6c87d28dd362e1a4834d18e12fa65f486070c1a2f325f4cbe10c062f5a52bd74514ad2f9e02982bb01052f96a328c6297c7096413e4bd98c0e183464c4bcf9952180c64f48cf8672233c90b42eb85d6193c00a4bc5978a185430786091b592f165e28b590c062d3a5e2c60d0c0e2d125dcc6350c664782435c6b70d5e21aa5d5c6130c1e362a5cdcb891686182c5a74b898c2a18443068b3696eb4c349854ad18c0a2f2a51fc6110c0e185459c4a1d936e28344bd8a8c935f31dc1a38cc09313332c1a38c7e92230c749bd86c891e3157c478486790ce0cf200ac01517b224445d5896783665e4200ac0150c0e2fa2488c0151c1a2fa2446c76907da611a3c4c67f1a391dc627184e500610f161ab827884df09bca7194fa8087064cbc84015802a1f8c0218bab0ee20f145c4835528ae0fe416e94cc878b2f9c1f983c516ea1e24568841304862f9c50e89111126113c1d38be48f131dc40218bab034e5ff45c48043175665341e28b7517ca54e41d38be307662e6c14e840d268d1dc63c48bd900862eac00a89890fae10b45cd8ad10ee2186c5c48bcf0ad226ba3c4c0431756262451f8ad10c264ea45e243c580862eac1e28bd9111a010c5d58989078a2f6451f8ad117361dc4bf78b888ee32f9c207824307e62874c9d891111250f163d5804317560b642158be528b254e45cd879117c62f3c32185c30abe200ca2b8b8880872f941e280430f122dd43b88bd90bd62f9c5dc8ad1300e180c5e747718f122dd4a9089670ee22b423c4cb9b078a010c2f383bd05ea379c5ec95210ad610c4c5a9539312a2f145f18789179d379e1e280430bd617a46f38be6878b10145cd4043802a0f14a908bd90c06010c5e743c595a20f143048bd8878b0f143b8c60f179d0f165f2898912ce2dd416887711c2a2f9c3b087bd128224345c4923b14e2064c1e24e158fc600523b8c3e507d22e243b88be69c271d84bca4bb98812090c2f481951772562cb6f83e317120e9c708d51128f1244644387f112221ef200ace1117562e6c2028be5074a0d349f38be3259a4a6c5e78e1315a210bc5ba86eb287a25ec00a867f07d20cc41848be69c2710141a6815112c6194c43d8be70ec21cfa708d2cd25362f3c216860f15a1383e1fe95469c1b2e6c4328be4922317bc2f58bb917b24b7caab819312222eaa701c34907ca0f02535c4e314d537ee2f7892680871f8c5f38be50bd60fa43b087bd121a48ec0218ad1300e2dd49a28b9a92cf37ec5f3879128b22eac5cd980715a22f944b385ef272a2ee26fdd80715a217cc91386131789379e5dc87e3262537963ae858f1bc3119c0034db9a40a5004a3c44278692109a0dac35d036a0f6a6b9c263073e0e0a6b0c3a30f021e82493c4110f0e0fa41a689272e262434b4d4c2f80220a323e0c2c1058e0e1a29fc53f0e4d106620c86030f8235842fa85ff0bfa179c6e88d731a8a1b4cb4d890d247633fc99a8be08f8310646b085ff0bea1f043018dd08f8335843ad85fd0bea179c3e08d73152e33fc3698a01185e1efc48c889717c2378465491a532660e7c6dc4de18ed20e84c2597f9189a379c5ac4db9aff22d62617c3f517c1230666d8c2f191646545df47c18c061062330c1e1039627f220ccd610ad233d42fa8d610ad236b42fe8d6909a22a242ff8dbf1bca4db42bf855d0bce106464f8661121a22f491d85d70326378469d933517ad19862b488ef17ad106626886d30ad22a243a6855d0ed20d1c98684191b7250dc46089130bae1f040c983e307da27f469d4419868e0d8437e8dbd285610644898db3119a5c6c33f989b0cc137ae11c823d0492058a6f3c42928a137966b085690bea37946d6878d19fd37966b085690c0636f43c08cf49ac335842fa85690c0e18346d44de187f227f26eac68d0cb535862fa85ff1ac215a46e0c60d0c0e36aa6b0c77b0bea15a43ad85fd0c0e18346b0942b121a47f46e08d3110ca33aa6e0cdc10c2a2d126e0c1a72e9a615c61d4d85ab0e164a69ac089033134060739624996700d40789268992303ccb544c4f84261f22350c3ed0d4130d694c922495ef0464106819a95d704c42c94abd823216843284abb846e1a7411a4ab7857a0e0a39ec4bb0a665bb21e1c73d07852a962038aa495674d6cb1598229553))) (q (ReplayFast.packedGroup 6 0x3c9e00384b1094a3c9a937c4090d42224cc9d526d85fa31843be9204a4b30e941d38c62a4ab378c6ab80931a25494e348946487a30d741e88a54a49f1bd4c134341a3ba55548a3433f867e0d04041524b86ae0d641708a54a47b439c31a91caa45f1b74c24522d880e631a90ec895089d37de1a6834918cd37ce366801488bf245422f972e816737dc6f68de91be202cc6f94e8dacaa3a32794cf2921f51dc62fa87709f83063c2114fa79f4e3f024edc05102ba08cc4ed521b851e43aa90cd36905f20bfc7e65165892a59624b8c81112e144ce40384ec8ca304643284fc39636181458b4a3f9f8644ca387c70f147e2d0a000c0f30001178e3be85e29f735de47dc4ec1a846459242bc17310ad3afe0358ec09b171b3475f4bab8c2a2eaa4c4cd8b13112a7637b8a9c957b05ec55e465182da194230cc0470c31484e20a92e286370fa49ed409f813e0c6a886c2312219055e0b581569d1705cc7454e1985823862150c2a12e0d29c637b98f691d71d644754573b30629c226ec4dd0ae50dbe3ad836e859303bc16452118ed2520a907c40d3281290e3bb8a42946f1ecc51b4a198d8e28628fdd167042e42528fcd07b04224292100d0b720b208047e64fa7840a08247d34f259e4a459a39ac53d0e6a150402a8a149b2b28fc6ca51f7881a101c58051f1b31218b431790faa3c3201441a91a18ba2066a8cac7912ca608ccb2c4ed1a2ce417c1c79154987308bc14bc2971da11cd629e87350b550d7e1af8432986730e43088607186530e6626860518712bde0478af6a0af0e3c1c69056a32318bc86351719b8237428b6c7732aa50c6e18d9258a2d72ecc0498ba0a2d3219467b4f779eee13cc27a9190a2cb55b414e83570705456e1fb83eb1a411dc63b885e09c4b2bfc5618afd15de389456d4381870209fa8acc1012789453e0f18a2489b7136c28f4fe99a5a0f9464a40b9a92247bc05c4fc3841208147d549b5936a3fa2076c0ed01f23f4a659c4ab19653ea67d48fc2a267412410d8fc4a25f24448f9512d83aa28927ccc0f101e645d2772cee50fb93a2674490f89dcb1f7c3a794689dc73e647724ea79d4e3b8a7ccc2051f3144561be95aca227284499f510d863e4eb2885c5ef0bd2312a78cd16720be44ac78c900ca2130dcc200510784b60a52881c16b02ea41aa878cafd15860fbc5775031a06245fa875c7430eb21d5c4ef43fb87f667ea753c0f51d4d433620081eea06344ac33491728a2b161c0f185149e2f0e4c1c8918e9e1341f482c838d20d5296652c85e915253a962f48bde86bf57341af825f065130a661685eb18510c5618a92a6944b289478b41f99e1207e47d9820120612ccec89917e83f307ec0fc8faa96573a9459985eb165542ee0d1900c9f5308241028fa8812f025c05c500b89b6029a2f2d3770bc9391621f90ba87030e0487c447389ae11cc80543c5ab8a06d47224381878a0e02860c77f0f021df46774ea980923aa2844c357070d4116bc784309f5b5cdc7d64f5dafa224d4221918c8fff43a474287ff1c6139ce7ae8e72a08715acb9b939531b540ce4e39032a08312f424f47a5898611f23d1c3a119c91cb63d1872d0f4940d6167960a9a9b2174580840b162509ce9cf82731a9940ce3b9993f006140be3818328990732242f58c82a05741848c08393225919ce12e8672a01f2b1c1f68ad6a01700c44e38464a00717ac2f78d6e834705cc0d14ff38dbe57027a8c037007600d47a84f7184ee53dc7b84ea9809a3aa27d6c0292f113b5e29e84bd1f593a6ed0d99fd002937d60038df51d963b5c1758e9a9fe30e3c1c991349f7b0e3c1c990b088ef193c22c847691bf1d1c46f4ef79dee3ef2752c5e90bde2d5a07dd66f29f640ba04ac0fb012a3a94a69437b8b5204641bd4f5d9eba460c224914e9ce7430473990ce9f5b1c047d1c5410a7a137424e4b3d96822cf459f8af12dc62cea7cbd5390e064ec27c7c38d20693d160ff902a9d6312c43278f451d6100160028f8f001700ec3fe880909ea59fc00593ce9f1f2024aa14f799ef245b425291709ef312c4255916897c72f8c13e8f718c961d727b4c2e500293d76223844b22b53d5e3348c6a9e9b014c15b80829e8f18cc8054f45a7a2202279ad69729723d72799c8112d2d3cbe2d094bc8407080c7f190e7040241f2795c0372c313ca68ce84412395215e70e88569e4b0c0c3e44ed99db63b643ae4f1b9e3644aa78fc05301053c6e25a833a9e330e4cb1849ef848627ba78bd0c722c2111c8aa46378c6e45ea787d2532dfe10c2786c21125413c2e15e82c307013b8e7718fb501ce3d82784d08f1f8a08348244f07a18e3c16317917c9def086c8204ef58c7645f2779c75b260a09e41c34de182923784a2940b1827202c44114ee59f6a086c81b4ee381de03a47a34ee1a52a5b92769c63922f53b468aa90c70882459a767d17d0c7645d2766c2c7281d3b0e0c8956a9d8301a41dc4ebfa6ae1d9ca5f4ebd8c122e6275dc9b10136019c5084a2586624ce4224844521a91bee3d886fb2dee2892748c1731d213ae616d93870651378615f933e80571ddc0158de102513a660298e989d630b9c05a4ea9808e3e8a753c0eb01e23d120abc11102ad3a96bfa80de9c370ba470d4ea185d24e1274cca110062095499f4e9182ee05ac8214e8b82da05ec7f84e89a77e) (q (ReplayFast.packedGroup 6 0x181cc885179a2e63f4c8b7852721290a568bc8294a35f1adc998519f9b9e18146d151798f520a728b2d02b071e0e3482950d98ad2165a82bcff120ae41a2349c69326091e0e3bd87870f053ffe3be8d0c9f970be47e54e8b896e12bc8d74c53a1b2314a70ece8b1c393fbe1d38cc6825f15d41ae812e9d2300c44f597868e8b1d043a285b89a132fdc1d38c0e8f071e0c68445ab8b5e16aa3d1d19f24b21e8a70ece91262a05c47f7485790ae38747ff51458f26459218bc0df05c20c5a7ffd0d102ea05e47ff5129a25245e41519144a2530a9c1589128a6032e3c3038b86a07310443c393012b053e3e7c790389f970bfc7e54d79881635e286cc6330c6243629f6c56b0b25449e8938fd0a7d731941d28c9aa33f496464945058a0a16428c2d7ad2309466e8cf863123354fa61d083a719e14f6e13586d105e54f66466920689cb06f427253d18ef60e9c1a4840b2afe543a9e7c40d089d4f160c99428a77f0b3c3d697a6a083098cb7a44a1a08212826b0c7651ac14ef63b095a2a0e7167c2d49072a767013c02a9280a74358244df539f844e15029c3c3a5270d4e3632186eb0ac14de69bc8c67074a32929c3c40d0899105620a841118112aa60c98aa8a70b1d843b48c9aa4f71d84c2544a1a4f612829c1c40d0dd65102952c6d525494e061d9918f26f30e9c9bc537fa91a51f4a3a8bbaa6fb1d8465b87691bc54de665283a119f54dde1d28cbaa54f2eec4328b929ce30b5c953423b847639c411c537182fe552c9b6c74d0b291676202859ca6d3060caa54d79882a35e22cec7610b3945a68b48dc2a6c764146d053558ef6611292bc88b245946ce92b849e8b3b0d342ce9888a0e346cc2d09070a68f35944328ccea68748ec20397d52edd1676bef873f0b3a21ec4b1533b87124eba230c461014940fe81f9334a6731d94abc4aeba8c649e453846ab8ee6196a238c34708e10f0e1e186aa94fb1574575836c94bf29f4214973d0482297a272ca7d017a10a427297a0a66f0e84c2144e5b29a139427182410061293e0de95b9149d4cb68df85a120ed1f9e24087e69bcb1d2c6f2532b8cfe098cb635235a6ae1eec36a8014837706ec91a44e7805e1b6413a86c90dc2139a993c3950502411c33f872ca6470e944bd531f8ec2568ca3e531b85b20d0a280c5012109151616e835b04c105a635c81690a89423635a86bd0e4117ce2f9989ea0534bc4846821d2051431631590c483f707eca6b53159d163a447ff42af854a0abc895530d806a49a441197b706c2100240dc00708ce206a8fbd1f726194c461d383a1161d4c3656f840515b94c2e0a28149076125c6b1894fb081a25c440e5309882610242078c029bcb1d0c3ac87571bc94bfe5638405158904b6040807d02594bee15f8276a5ef2ebc2e18ba697734bdc5dc90faa5ef2ee487f52f587ce5892349c6950d26020a979c089011e3d2a1e9d54707a60b7c0978030861f4dec38b870d061d43c6319908e825b26fc09643f787ee43c2805c2db201543b69ee90ed2c89458e2a886f72d2257c28a8d87322a2438c2259162a3b312c425291d8a1f718c487d413582ee04d2978c211042e40f2722c1132d9a5eda21dc43b21ae391486448d391a6458421e9166a01f039c6fbcaf72b5259924d3c38f134d0fde80783eb07ee2c8a046d679011926be6fb89aea5df479484185a323b949762aa855724b94bb6ae48e1f2e4943168bb863321893a96c6e8ea5163d163e3a6858e811b034c940408b811a022c46e52e9820e025a96ec4c1097611926f9c6d51be54b4e364809b322d4a9e1498328a45734846be886519b1487e35b8328a1ef1d8c3cf4099a54e2d9202bc057013143d687a90f6a3eb180c69d50db8812332a6e0d0db1b81477e1f88bb2813347d404c515fa92e331287ed2e925b942f63738a378daa487a28bc2d73059026628b8a63013107c69238257064a0b8204cd22b01321f94cc34099a456145c04c90dd23821c7c85e915f088610d48d44099a456145c3d987e522021124223824322fa469c4848717021a1c3481d81a9146e02640f850f7a1ee18cc31a91dea1ef43f431890f6a45743d428b92e9217a4ea45cd51bd80fe537285ec7b3035207c49158bab8e164b4a5cdcbab173510ee85e843b087242e285ed76d088a42f287ac62b0c5e18b487a4dc1a37a18cc86e45178a2e37045e281a703e207bc0bf949104694b4e3899171820e26c228bcdc116ea1f9428b4dc1a5a637048b88dbea1b718ac31790daa2e3180c8b852e98c5618bc87f52d3a5a61f9496e52e38822330296ed1010c664792969c5eb25ba4b4c970c3f517514b4e3f292d2a5bb1f941f492d3a37e18e486f52c9820263e2842c70b210914b62a4852ca57b1ad435e8726a54f2c8c4328b10a543001c2338eaf1d8e66d4d0e82708e6b1e443bb87010e694a7e67f80931a894a7668c886519a14a663c995c29ebb0d9c1738b80926b24d47ae90d29aeb001c27a84ef1c0132166428d7491d310244744997afce5d9ca274371a42e265c1b852978ef6102c1a4972b24091d4e0808752a52b064497350858e261b22726c1071c99416683f90850cd24162885c0d32ce2499a614d10b18514a4636e98b906dd1a4626584c70e4919d637986910ce94a36538949125031bdc2a2527d9b9a643c6e84291864a1be414982912761) (ReplayFast.packedGroup 6 0x54c447b40638012000400384670eae1d0cd0a8d50801317fc00487590c8a00ec0318a591bea4cfc70480b480c7002401d80010eb21914325994f267e018c38c95b31c1237e2031c0090eb200ec3258645329e4cfc000874b0eae1d0ca2681cb2fb23cc201dc1df000100260f080018bfe018c00080091bda29e401d80b3335602e638f881b1dfd02ce77e8008807737b4009d9ab05d500060048ded000e119c3a586b90d821d5c3ac8645335602cc1c3986f00021f1c3ec813d343a66d43038ca080030754360875730de0024cd5875901660e1c0318ded000e119c323864b080223ac47c82a701721c7c9e5801300023b646f74001854e1d641c386b90d82003c73d80011c4214ec09691391c71000600780070076394c6f492690002208c07d8e408173001c01d8e971e823b1c950800f1cf612c441f833a81670024cd580631bda07544ef9a2326521e643a586b90fc2001c3f28e971e823b1c00784b100963922058ce970c663cda031c0090e961ae436087590c8a1ac4323864b0e865c9c08281e9267e29e40e980632c4602c438f850d0fb21f2ca488013098e63e494680b91c42172c1fd8235067e3892058c5ff00121914325972703d237b40e9800708ce4f2c0318a790eb24cfca3d96230eb24cfc3228e871d3e38ec7378eaf1dbe003c15589e10345018e00481e90c8a192cb938efa8013191400480630162296470340b180c65904031800914b21ac403186b900121c942869491020e1d6499f81d314f21b043239609285a4a3405c80130b32172c710947b07f638ec7338e5680c705a403181e91d06075435886b900121c94322864b24b6526c13e9611010201e41b080130bfa54ac2ad859b0a4602cc793814104f639ec05840b38e961d44059427b800e00ec79381410fde3cac45284e11c7d05a673a87c70fca018c0f48e8303aa1ac435c80090e4a001c233874b0eb21d4432286470c963a6c1c38e9d1cf61004a2c829d0026292c059812d800e00ec79381410ff2207ca768e6d027102ce710921a816339943ff8e3080c707a474181d50d621ae40048e750f8e1c9400384670e961b0432286491be23a6c3f2986d07660d841fc8063344652a4b08808100f202cc11989db025a05a4a95855b1c8613a405840b3b4465844361800708ce191474d8e83277610c4087902f051e3c9c13d8de92aee38bc71a8e471c6638fc044847680c707540f486b10d720024392874b0eae1d44875828f0b7e54a400940098c8a191c00482c10d2e132c0094009801259043ac933f2c05002673a87190c8e001c23387590e861f1c0f481d528e6004c265806332a60e1c15d952b001267f4cf38e6b03fe1f94200924f2895002674e800701663b6473d800100113b660038e8f1c623a140ba80009ceb1ae43588f231cea1c8c3a1874b0eae1d64d088ed91e0211147784e759eba07a473a95de9ebb3c8c36087570eb26844cc987c1058261bc0f48f318d721d2c3ec99b533724c02791cf310c6a3a5a77fc00708ce1d64322838328f63abcd008c851dbd3bf6161950d00253bee3ac933f252a004a6f6da15002537a66f78ded1bd2003c0d14eed821a131c5074a85a8f62a1252cc7590c8a192c52c827c9dd75854b2049df85861d2c3ab87590ea21d0ca54949913bd39d66f88e7494b351fc87c4a5194b217ac2f78a508fd30fbc3f44ed59dfa3bac2228ed49d971d5c3a1800708ce3542764c3e718ed37e63ac90f91036001c2338ecb1c763a7c6fc9a011eba3b7a762c1d900b53ace32299e900293abe0038e9f0c9e3bfa153ceaf05660a9c7594eaf9dda0a947624e0994f251ea175c0070c8a3c047a08e0905d63aba755c00708ce191477e8ed51e723aaccd38f689d6f131c00384670d82591c96480670dc51ffe00384670226068c3ff4e7b82e605e471c4e75800e119c322945a9c933a5c72481a31cf5381e6fa80b5089237fa542c00700763bec7378ec91bf23a7c7658eb7095e0b9c0258a849bff001c322946e9be31d2c3ab87510c8a1d0c15f83791ee102d600386451bf23a7c73a8efe8163001c01d827b1e461fe440380b1016a0b2473540b19be237a46ff80b11c0d3a0e0078e8301e237baa3fc00708ce1ac432582bf289103e60078e8f01f23a0a791cf23000d51ee5bf94a329593b26743817b1df53a7676499e505523a72a39c6450c96653a721ce432c6d3a4e79686351d2551be73f8e871bde0bac74a4ec9b3ca3b22729c04b0092394aa34c6db2b09517625b970aa8b76874cdc8014a89b1ae4358872334221c9a9fed16b17e542262b593fd27d941b668884051aa93c26784838f20d9026604c8b6885c3645c84482e0852b1adc12d8294a8974c4457683a515f5510658785c3160d50f636c95c0a86f50dc3c0878716cd50de587877b162550c6865839121653c5e8a08f1720f950beca190c8a85b1434af454038e5254ec3934f23894a12bc791522bab3a057a4a7d22b1b0119564a7865512b14db65638ad9158a219456a51278e824db2282c05b0a0906e61e281b900613f2e7e59126a7f315a4b2c87f50b714fbe3bd949d0f413ffe3c08ffea2cb18c48ce5023806e00ec8115139a6f218143d1506d872644da815d165205641b41c89138a66318443038d90a2f345e48ba4beb973a2ebc5bb83b717d54c5690c916722560c0c7e952598c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246420398891c260e94c804de59bd2379468b8d672ffa069c6408bb5074e25dc48c88971ace4b1c667981f184d37a66f68de91a2d37b6216958d07fa557a6f4c7e31bcb359c6678d978ec209945da4d75881e333a6b9c919112e245442c82ef1ae611326b5c6f30d1a63aa6a7c681063134a6c2c8962949754d45254ca3a432459a5e0c6d50f75189e0498c70828f051c3138629178132160d3985497df0d345fb4be7aa725a9c24e4a4b9af2292a5d5c171022253aa57cc7612b49270e36989c29553132c846997695431bdc2a04a8583aa08e209ec6f71f45021609e808494f31ddcb9a4a75a786566487c4a5987e60fd45c34a55939663fc018499f95e2267c5794a53b0962b22525cc13080a30924f8c6d30d9a35aa4f0c40b25c5240648083b58e5e0ed24efc3a11049276e36a86d3176d270e9a1890c93630fe476e486390c64ac24c9c3f9132526ae3c0946c933f519457c49938eee0d5429689f10aba2aa24b4c16b29b1249e9538ba292230274b7c48f9a0e641c2475c5692ff522ee6a580931a0d206e98d851e86474c9419186b8901f04049cd47098296258a000c0010e111ffe00097f68a03000428045ab800216aa18bc001062d1f2e00093688f8700049b844e78002139a187c001061d1e6600097808a2f000428b475d800260b23acc00122e11d5e00090848ea70004969475180022eaa1e8c00107a11d2e000924a8e87000472646ff800244ba37dc0012a951b8e00086fa8d93000475d46c380023c3a360c0011d711ae600089108d6300044d845bb800216ea338c0011325198e00087528c9700044d5406580020192324c0011a9d191e000925e8c8b000452a463b8002294a2e5c0012f41158e00096f68a9f0004c1c453b80024942190c001064114c600096ea8a5b00044b4409b8002026a290c0010a6104ae000812a8a3f0004add45078002519a094c001025113be0008506895f00048f944ad80021b2223bc0010eb90fee2148c5c8753119cb72436f8eee09d4331433f8db227ca19dc6b70d7e1c82193c7012a72615493c86c71a510c3694f8dce85d711d413c42ad805200bc271891c854f249cc7041b9ab8a06e214ac77d07561a143cf428f8002328c4b482fc84fb103c4b1427b99be564467c42739f363ea43cd81699f7e08241028fa4810b021481482052059051e5668623159505063bd8670827b082c814413ba7d24faa096c3e527a103ee2e090c481f347b48d940b9b04643b205ad1630e5102369ad808c8167133c296400780d6001a002c5fd000902c61868294810b07fc978406381ce2a8202dc3e5252d011e3bd8ffe80771bfc7384013895e4762007c0471ca100260788eb0800f09cc945400586b20dba000c7430d621b04003846700020014007805b001207640e281d70f9e4bac28f8a50801f001400086b10e86004c00080050076063c00384670d821b0c3258649001e042c263805b027e07140eb80312c8e4d74ab0400f8002003c01d80050e961ae435887210e4a3f0402d87c302761f92009cec50f9d003e00280090002001c02d81d7001e13d46cb8d74801f000400384670d821ac401d800500b6075c28f81d914f21d0c3e7814914ea67dc1609a150012320c58f915b33d500260028001000e00ec0c7800f1e7212c4009806303b207140eb8e791c0a0024044871f1e5a108c4cf84f101e65ab40fb8e61100a203c08c88351176066c302854e80c7000402d400f800a00043228647342a132cb3a805b03b23b52004c001016a585476a400580120012005c59b32f50016000800708ce001496582ad1385001600086450c96002c33f805b0292003c031800504fa37fa002c0070162003c0318def09ea00ec000805b000a0c9c2cd8eb70dc6148c1478e8c80c718bc058400f800202c4005805b029229d4358874303c61f3c53c8ea5001e320c8ad862f1d0d003e32286470bde17a46e680631b950016058800b0002016c0a4803b031619fc00384670d72191435880851aea1c9497394cf000a57fc6428e84800b35d400384b1001e18ec0a38e011dce05e40024085800202c402d814914ea001c358874303c61f3c53c8ea5010a3a3c74384ef22b6320a042c74300021ac43e7863b28f63be2005c0b1001618bc74a400b8076002cd0a87193425002e01d800100b6062c05880070c8a191c325864901663a547479a1533da132ccfb8be7095a13bc07c9675053e0b047408e851cfe012c53a813f0062021405c8def33fa002ca7783a9177502e600086b10e86078c3e79a0b163d02ce000863b0a4102c6000803b00b602c4322864b016603ec05c814903c609f475540fb80021c7c79e40b9800200ec02d80b11e7202d4b0a95ea816b00040038467334e3aca059c0011d2502c600086450c8e685426596752bd5018e3408dc480771d440008de480273cf4000c00100261d5c3a5803b00da5d64a8c403b9d96004e000800997de015402980510e961d5c32286472eb265ec7568a8314fe2a04340963f2941000600081db0012004c2c2871f0161004e00081db007500262ff800103b6004c000800903ce3bac3228e06802700ec38c8012807700042c2960e80270024358800103ce192c322994f14f2073c35c8759289a1c9c1c185630b0a2a12004c1e5000317fc00480010076018c0f08a79016666ac05c80128167) (q (ReplayFast.packedGroup 6 0x20403e89bf22560afc14f8f19221e00e4025858722de12c493487f9105e20fc6f69709212a073420e4041a2ce210c8638f7301de0afc887803900f2020403e89bf2256094402582c722fe0a7c0fb804120be05b41c98289108e213c3f78831096e12c4b19917b22de161c806404183ee0a7c03c808100fa26fc16382bf221e44ac12880391086431c7b9916715ee3f4c1169095008205ec0b9917b201a161c090916f18b22024425828b29e240c262ccf73011203bcb13967f083a079c8be404183ee0a7c03c808100fa26fc16382bf221e44ac12880391086431c8b38af71fa608b484a80ef22fe010440484ed0c6618d4274917b22ea63e439e852301b25a0cc5f91732062140c3068c588083012c42587fd2a0a0a2c25b91730cca01048bd4af781de44ac025917f010e0c0cb3588151096553c14583930cca40c482f804122f605ecbf4484380f2020403e89bf22560afc0fb88430446071c11281c91fa63dcc20e8f2490872a2c066905f00f2020403e89bf225607dc84a884303b207740f0900d1ee645f40b580891c8617447e9819b045620e48b3882d1bd9210e84a80cd20be0afc8878079010201f44df912b03ee458469a900d10860da420e97b90a32077c1c9881d22fa459c41a822b1fa6174457b4d35a2c2425454582bf221e00e403c808100fa26fc8958251009601ac0fb81db03ae3dcc20e80892cba0524a3d83bd1a6a55a441d845710160f14680822b1fa5386630b96969923079c8064a8b819a417c08c81111c6a425221cd00d0946131c26084bb22f645bc8b9817708b214ac2cf96c0832f42548fd91a0819b060406682291c42060473480cd0452220cab09175032e10e480696c3295245540ba8fd302063dcc04380e5006e044c54594db05ea392440496bf19225ab4680917d09d245bc0f09161083a58d470c881f22fe48ac78d4e498872403406682292d8652a48aa81752df52a2e21c900d019a08a4b6194a922aa05d444181031ee60604ab091751cd23f4c40a88131042201c54596bf042745840f0917c832f14a47e940cd9cd23f4c21c900d030201448b3819703ee088484a8113011e092c7219161077e066441c883b1042205c2fd9155019a14a4295917522e6197c25d89bf2536663c19283dd1495033604794b9019a016418197b722560d84aa041979cd23f4c8b38181261e057c1269561212a043c072810322ea3dcc109808f0a522364a5c917d1026078441b819722c1390e84a808f022607dc12581dd03c23dcc8be80e711b217448ba819b107220ec41088171016545c79a922322f6148c27498f88873393c8b38e4322aa076421c91609c874f0c09080cb22ce071484a82271fa6390cc1a81f703b6075c0ec988122fa3dcc8b085d101ce0efc0ce883b102e590c17a8e47882a5f32721c1210302058a1bfc2b306fd2a2ebdb85fb06d24554545910e9c5f425408991611ee6390c41097b70bf60d848aa83f72a8e38ba721c809107237ba720c0ef01d23dcc71fd4911fa538ee3bb85aa9c7307848b04e35838a4032719c1c71ee538c610881c5212902be27994d5015d2eae82f85a11755381eb878e069c5f45841b0836925f6443a712c4c10cc5388698790949c1305b40b9905f27864032703c5ad08ed142e76d81070a161304702c6b10db25c424ddc2c7137537e616282c1221e0b1c8aa8179032602ec6fc8fd3212a023c80683670bd239126fcc2c5047e37e47b984f522de161c7694df9858a0b1c8a74d958b42419a387cd950e1d37c631a8633233135967b386331f0d35766ae860d1ac9357630386110c2a35bc6ae9229166121fe1438333059a21fa3b8c1b30ee12f965f28c6a951f0efc5474defa5ea34d26f6c1190726054a007c087006a003a6f2c15f27f1365e7e683911f5535d609493069ad321241d6844e9acf500468e4d638f4e4a9242dc6d51782216c1774ccfa77a25da640c05126d5309e0948166976b0fc4b98935306712a9625b9576867b0aa407a833d29f259ba4c0c91510b20cccce582ef1ae60e7c131893d83ce0e1a397c3e905a22a943978733127a495a471c40b0d45174e374864309a61eb436a82cf206a4efc471890d0ba6260253ec68d26425724b634a75977a2eec5c9859d17451aa61fe98e28d47016c2e0834907ca1aa44398765074e29f435149b98c1a15f24b6d2ed2b920af4c274699aee6278a29cc3a107e61da429c844d0d32563c449490b82ce049c53a457d92da35a42be8615165115f64b68d690afa1ddc4858d6707fe6392485c9b90f6e309c6f68ccf176a1e1c1fa92d5121526e69a394811a2d25b64b68d17137235646b349b98afa1ddc1ff946892db15f4bfe8def30422ca46ba8c270736359c6fc8d648afb32047028d6707e615f46b48d9712da2ca40d38bb52442246444b8d63184e26e46f88d649ac7480c6f28d6492db32041f98ccf07425fe444a88930fe24d5c9108d6312da1dcc4f98d648827104cc8c4d979ace345c6accccf1b2e35922bec57d268e345a2bece051ace32045da92211226243443e91fd0c2a2ca46679949257618441408c270afa3562702cc811c0a0e6c6b44e059c0a4b6c68b4e059aca38060968dff8c66016a6fcc76132322ed26fac471112937c69c38cce9bdf090cbfe8b289bdb359c68b8c27199e35946f4c3e905a2447491d889111ae) (ReplayFast.packedGroup 6 0x45ec03084e9073e03e48638159100e207c2768f732a2e453c80641598082018427480f9218e20ac55e40f9823205f40fb80f9105616840aa40f9900e207c41b80c91ee6488c7e9822b00dd03260eb9517201901860078041073e01e404081f700c2431c07c8f73019205620b6d66f201905668638fd30c6a45d42ad85232d2e204c3178a2522fa079c462900c81f3010403090c702da3c12064c73d2a0d018602081f7019a2a2c82f80611fa608ac8b389a71056207c41b806f1ee607740eb91610bf64032037d167019a417c5458193011201bc547821280c301040fb808f01923dcc066905f00c245f40ed900d1c72023c0b785fb06ca207463a8e4510223862030c079010223642e8917500c2403a064c0cd20be05bc0fb81df03ba075c8be9161201a0d942e88e44801f07dc8b980c9212a003c8638041019a417c08c804b02b23dcc0ef917d105620dc2e880f90456459c0ee819d077e45820acc04122e6003c86380c9212a033482f816f032e05648be419781123c320acc0c9212a022401a804122e6003c86380cd20be0464025882f105620dc0b7811501ce3f4c1159167151e38e208ac04d053e0794934404b819a417c0b781f70b520552007c1f7010201e414f804122e6012c064909504e23dcc0ac800f1fa603bc026811522fe0b0488781e501de00d40bc823f073e49a451288232c9a324208ac041047e0e7c14f84ab144a0a5c0f382330511003e077803502f2003c08a9174801f129c0074115809a156c29194b9102a1ff408a819682b309c47b980ef006a03240208179212a012c8b9829f00f202040fb917d02b23f4c77a91750ab6148c0fd94b9102a54146fc917e82b309c47b980c9212a0224020817922e60564786905e82b3010411f839f02b109c61388f0482db08fc0b64271847e01040b6c39f03d22892064c0c900820e7c8b980b520be05bc783905f03ee071c11182251ee63f4c768852b0b522a62064c0b522e6074c7b9816d218e03240f2c4a9032f12948bd858122dd05b67b9905f03ee16a40b682311fa614acb4b8815105a379c0e7900c82db08fc020839f052d02d6020839f019a30e2025c04b016a0334783415984660a5a05ac04b22fa4644020905f02de45cc1cf81f7016a3f4c0b69095044a3b442d4852b02b220bc40b96971c6505b605a804b22fa45cc07ccfd3011e010482f816f1e1902d6020905f02de012c8be84e922e60e7c0fb822b04463b4484a85a90232056441588370c5a45d40378f73018645bc41381d7201901be84a8089032d012e8b9804d00820a7c0fb806f1ee600d405a90c7019a417c0b7804b22ea3e6425392690fde03244178811212a53d408c8fd3134e08ac8b3404b808202d486380cd20be05bc0378f7309d245cc0fb850922de129422c80c9212a046402580e71fa608ac8b389a7275620aa064c041019a417c0b7839f053e07dc11182251fa63b4407386190a5654b205ac06f1ee613a48b98041053e05e4077863522ea142448d916e80df13a48b980410a1a14448ba916f016a01bc86340b5a2e6116402081f7019a417c0b780b5009603b4111837b212902d6292917280df05e407b804b853e246a020c07d00f202048aa89bf057e0b1c895910f22fe094442190c7008202d407c917500de45cc02584e91d9e14448b78b3308b211b4450889b109e2294aa2966105ea148cb098e3c809745d416380b5057e443c03c808100fa26fc8958ecf053e074c84a804b02e60794806404b81ee00e402587ef1022032471f406fa2aa210c86380f922ea03dc1638041016a0afc887803900f2020403e89bf2256012c14f816d0ff220fc77a81d3212a01bc2c690ba80df443c599827103d20794037416d82da05ec0b9905f22f65a1c80640f9a2aa0b1c02080b51086431c15f910f007201e4040807d137e44ac025829f018645bc599828b2bd250b4274850f0baa45f43d486f92c263f4c07482992dae03e422b846d0c7222748bd87f90b6205b482f4299a2fe45cc81884590d16236c236428ba2aa010406181f71086431c29182bf058e45bc05a910f007201e4040807d137e44ac025917f053e4cf404b8e41292242547e994b9102a22643fe966102da05ec8b9905f0f0a45ea061ce170dee142a05ad17f096a12c4255917522de45cc70b845d01690186291855a8083455442190c7058e45fc319917b008212c48b78843218e1604782404183ee0a7c8aa82c700f2020403e89bf2256012c15f910f0072210c8638f7301de0104030840324d21fe4411883b100e18bc8be80c3212a08bc0e78289a0be0a6480640c39ee60224b13841d03ce40340898f112ae60662030d0c700c205b40bd817320be45ec80680c3046604842c3909502fe53c47e9916f0b3645cc8188c590a56385424640419086431c7b980ef057e443c01c8079010201f44df912b04a20b1c8bf829f03ee459c57b8fd300820a2482f822d212a0224319917b05920a2c0b9900d0b0e45bc62c8809100a210441a9709083a079c8be888f032d0b2625a84b1095645d48b791730a6611742d8968c85172bdc7e980ef2256012c3f782c9108e13a431a840d051a45d439e9030851307dc03c808100fa26fc16382bf221e44ac42190c71ee6459c077917f02da0e4c144917b2c9220bc2d08158851305b40a591671ee603bc163917f00f2))) (q (ReplayFast.packedGroup 6 0x9c63b081fa849f27b41f489ce842743940e38f8283f707ec652821303f6548465241fb8c0e32dc0fd8603259a326a0fdcb8b049e31ec0fd8ca504e2321c1448cb70fc632d42f686031936493c57d94712e522ff2144c28b0512634c65a4289851207ec652862115f50a261388c8703f632942f6828b0dae13441278c7b281a31b45fe8787084a2402138c271051232dc145c24f18f60ff4938428984e2093c63d81fb194a1f8c37a8cb50bd60a2457d924f0cdd0a261c589e928e2090c4638bfd05b210ac1c4927307c109c61278c7b03f632941c589e904e232dc3f186f5196a17ac1448afb28e24cec5fe428983f632941278c7b249e10b464d81a70c2e0f6c649874f2ca509c63e8958b0fc9093e1278cb503f632943f18607196d093e1f481fb194a4b0c0fd8ca50bd6093c5fe8271192631b49a2943b11ae32ac48c9475278e321a138c1fb257d093e12781fb194a601c337424f8f6e1f920fdc1fb04272bec2fa98cf0c26324a0fdc1fb196a1f94289982518f6321c1f485ef18da51d4486923b266a2e2a0fdc5f90fc632dc0fd8afb3102183464d41fb8fc6185465b41e58b6e1d142b48c8d27ad07462558669185e122a0cbd0970422418203dc0fd0212155c37b807900f6500c24b853e83232d5458d8093161105f6ac598e308f905b603d807f010237920acc76507e24fca038c09b00e1055e5778b2105fa2b1c58e83a711cd040e0f781f30206093208ad09920c608347eb40f9b1064ab4a32835727a903b6a04948b0f2204a2072cd750b66509a066d92f0f7503263f1915c818702dc80540618e82163a02ec1f71089002e0058ebf1fb9002e02980511f56365c0058061018601747c940c38292018402980511b2e2732030c02100d60d8403082771f9101be222800280c3002c0288fab02de0d9c1b18f931fbe07640f181cd03ce3f147a58fb303f23fb4979865129b220ac2f49132801701447d580551fca168c0058fea80bb52240ab4041854a0e44456400d87e20fcc56b4003801a431c06680030082417c10890948083003486380cd20be000c10d8fd31c624034088821d22ce25f48aa8965063e44ac1c8816f02662074414860f02ad006e0cd96cb0265000e001900d008245ec00690c7019a2eaa001c00d218e000c0c3801b001a431c0ed917d0c6e010600690c7031e000cab0804122fa003486381df1ee6072c84a81db201a07848b0805d22aa17ec411880b103a20d45458f991bdd017600690c7008245f40ef81e10396033482f800303b640340b5924901ca17fc7174041801a431c0c780032ac218b48ba401baac245d2006d5070c6645ec00d905f001a42540019508803718cc8bd823f0036289412184c7001a425478281cf201a0644733401b801a032484a400d8006382400680f701de03a48ba8f731fa6534c061801b0a6645bc806949122e613a4413400d9e0a18cc8bd85850019006e319917b0b0a3c12006c63322f6000c70482431db6403401b81132cde207441188350c5e45f440686351fa645d40278101098e198c2999173001a3dcc044819b0c06045472f8083030a417a007d5492971000e02090c700de010486395070082006c7e9800f0006062c0c89155052e403400d8fd30082431c11890950c5e45f402e873d09d214347b984ed00c2202202ec01b1fa6040402e905f001e07dc76d91730b5223ec63a883106c20d9c427910f2b9209fc13b8e1f22560abc013824f07220a3471b903105ea195c29080de80bb006c7e98041218e08cc00782970c6618d40c1917b000645d200dc05d212a010486380c90082431c02e9095003608bc82f81a9034e03a48b080ed039e074c8068f73010e4aa4a7e80ad07ce0fd43028d4281db010478340c983aa3c1200dc041218e017484a862f0036234a05cc6030275017602e8041218e3c1402090c70b0a01ba02ec041218e4034089880d00b902d640a88212cdd01be319917a80c3208402ec04102da431a025c40304710106066905f001e07dc020917b031e012c7e9804f01fa000c3fa808322ea45cc26185a922de5a2445788330c5a23eca8a404b808245ec066905f001e012c2d4917300aa12f4534404b81760174020917b03ee012c26384c3097a45e2025c00f14d20174066905f212a046400781f700aa45cc2958061105e23ec025900d26164552030c81711525a5ca7a84e11ee645d4061916e80bb38d41118fd300ba45d429480ed044a459c020917b031e033482f800f03ee05ac088861d22e6015425e87f52cae3dccb4b8815104220b44d391552d6652ba02ec22522ce088c7e9804122f6063c066905f001e042c2638f1f010644ac1928303075d010602e9095038a0924020405d819a417c2d0817103ee0464039882b100e207c41b80c91ee6022403794d9033208ac2e88fd322fa34040f083e722c10106112916704463f4c066905f0b421704007900d022218c48ba810b0872020c78f8c8122560c9418189b2801f003c84a804100ba3dcc0e381d1073e289202ec00f212a01041cf806120be01740e5912c80c3003c05a909480bb003c84a81f71e0e088c11281c51fa6459c4b8900c801f003c020808103ee018407c817d218e033482f816f02b2075c0ed8f7322fa022402e80b882fb01842fe8f0482b301f40408e67201903e68bd80f920be0334a9740f98082) (q (ReplayFast.packedGroup 6 0x1b5c167891512262164466837b0f3a1e7c2e0839f2832514c0f08a8486f72e5c677867f0d020dec676425b8eee170c12d83e90ec203643bb8363122623349c58a3b0c0619fc1b1891510b22e6467c89db059e1a0467b837bad8e5fac923871f0649096e17e8b91199e096c33f86811982330c60f92790cb50c7e0d187b701720c7cc0b842f258a1d043a6877916fe25b41c5836306f6244c65f93d918c10e2e6788a3b0c0633ea1bdc363122623341bd8913119a21cc1c58c651476180c633438baf3e347413592070cfe5b1c676437b96fa33145cb43638ec22f049058b92863f068c3db80b902561e9c6018c0f180e2fdc1b1877f0ec20dec20196532a721d346068a3b0c86481c18f8c0886f71a8447f920683471edc05c812b300e300cc038c0f0ec20fa4b5384030f221ec42b49521181217ac70989151226243448c87c510e6233445e923b112e0f0c0d18507068a1fa45b641a3ad4e100c4d1879106c62fdc1e083a72f3e1a9c226844f08720db407a82a9181a068c34195a0825702e4095837b07161094a908c6726f2599c5cc44258f225a9c20187b10a0e0d141d78cfb0ec20fa406686d517310ebe3d887910a0e0d5c2b497592d4e633c52181bb0b0213721c5d52119810dee2f5838b198e0ebc1bd947c875f331c3b096a7080615a43c882f50f4e1c043d889131232233444b83af18c20fcc1d3844d089e03d419a843905fa1094b71864b0ee6330a21cd4652b2219fc2e0872c884b31841d388cd10e627e43a3834501f20db417e926d28be17142b39576875f244c46689150f8a1d842b4975905ea1ddc28380f9142a0bf437595a10cfe1a0466186d9260a12b465d82cb0da64e321c5c5eb2d4e100c4a082d10ad21e442cd85230f620fa41d7947d121a48ec1e083450e6e141c325877318d20e2c6358be52b2219fc2e0931e875f25040fd8507068a631c46b8919291a2e72095c0b906f604aa1c4c3e9197d0dee1fa83e9172104ae05c812b04b60dec3018cf086f717ac203894105a21d84a3e891512262434466923b07820d1439b860318ca05241c4837b0aa21b742fe978b0152676c5cb437b82921ddc48988cd122a0bd42be86d3271a33bc3c7837b264255b4b63838719da034c14c859113022e5a1c4ca710afa1b4c9c68cef0f1e5b3c1bdc67f0d1a0e24676425b8c0632fa095c0b90256548467d8cc119d633e43b090c105a2170c12d868119ee1dcc1bd8b9884b7333c5cc412b85ea02e40db8cc119d60fa467d8761025619fc346938b307a33da095c2f5036e33ec05c8cc107d254e4201878f26420a04095825b0d965c0c8ff8b990176245419988610609096e05c82f5036e3304095878f264255b467d876107d233aca9c84030e0228f43928cf70662498c9ab99cb04ba244c9bc88cd04b504ae17a878f264255b40db8cfb19d6170c1f4953908064f9c3898551147a27c4668946123fe17bc63389170eee1fcc095425b8f1e1dfc2e1938b0f4219fc1cf93212ada2a8a0dbd53927ce1e3c3d884df32d608c40db8aa132ba1c64389875709264c8412d86e287174d5c48a87c50d9a1bac340938d1b165954bd54389a1ee0e7c4aa412b8f1e1ec42a387190e2618fc990980b047e124c29785330eae096c883807d0df608d409586e286f70fd41998ccf2656216a1b3d8e90f790d8e1a48bee864f1ddc5088476863f23c447f42af947633f2067ca3b1b9902e605c85e70e02609c21681a7019e08dc11c817f03da52442a8832717b1033ead3874f085a069c1ed80b90bce1d343a08701304e07649ff40b9885a5ff41d995a70e9e54e41de852303ee0abc05c80cf06f6069cca683db053a07840ee81d92ea6463484d8f7d202202240898199107220ec41688172d2e3f6c73490691fe258ca067c42d055e02e438097fd2b4e1d343a787412a72609c28981a728ee653411b8239053a05fc067831f06c61554b4783671896180c621436787665d4c8a886332172432c17c90b0855f569c3a7842d2a721c04c1384d50aa229c436e9279034e64541ed40b9ab4e1d3c1b380b9300610b4b41871f0e02609c0d3977b30aa08dc11c86c702c64154c84802d01022f9a05cc42d2d060d9c38f80b92ffa0abc1bdd5a70e9e4abc0e4974c855f10b4ad3874f06f6042438083b30ef2609c28981a726fe0d0c1ed81e1122654ac466919b055e04ea1bdc3e307ea0fcc9578b6a86cf02e421687012ffa0eccad387790e9e609c28987b1250e069cc2a83db0d6e1b1c1f18a9d26fe1ac448a8913252621cc466836703c20abc09d8c0716e24e145fc915330e23df21b3d287085a569c3bc874d0e821c04c138513046e05fc1b185470aaa5a3c2ca846706ce0abc61d40b9885a5ff4ad3874d0e9e1d043809539304e144c17a80b9034e6534c2a83db053a1b1c1f181e103ce2a749bf8237122a24649498897063e0d8c2a385552d1e0ecc8a885950c66119c1b39379219642c417c845486cf180cb72857c86c71c04c2a86c7064e64243c28594863f5a0c3d8977b0e3e0d0c193952b0f8502e617a842d2ffa1c04b419539304e144c05c98f1190902e61d9831f01724de218fc2f5226a463418182f91fb6454c067871f068654ac8cd42c99ada2edc9c18cd0855f180c6048c49074a1d84a214299aa565432146c93d07050a2e75181c911f10a26903976b1171) (ReplayFast.packedGroup 6 0x214411880cf074a529c5f885ef08a249dca3a40cf880a0d342298895112621f44438397072a052c140823d065e064c9f140bb817204ac06780bb052206dc19b8ba6836f04ac05c80cf01760a4418f8761074a006438083f512ee612c0f889190806225cb41953908aa08fc09e81b7183104f606c823b00fe01f409e871f27610c7e0db8d168523033c05d876102560e949d480b900325a9cc03840305223054182d84b17450a463b083a50f0207c4a3d83f51752657c48a891312324a4c46688970f42114c2e0863d0ad20ea4a1941f1889a49dc90540bba752033c3d380b9003204ac9268baf1a3e35042f786d509a207c498b96a7300e100c610937f241e245417e8861255a125ca3282810e320c1405d853c83e302e4a6041b78ec20d8c2e1944f11fe1fc44bb920b0461033e05c80cf2d4e594c69c874d1476180c6a140cfa75202e42178c231a422ec406787d708061b5c0958d5300321ec49b98d4309a2483c17e81b701f2180c69c41b7a8f631f46fa9386819f1b5c09580b91aa60e943c087010fb24f9c3ef951b0e9a0bf42018c230dd621fc39c8a3b241e13446a14019836e594c3a795392d4e0e6c05c8331025600640678bb117e22f545f68405074a170c0f88b79050e25ec1f1947b28a63b0414c913c83e354e4b5380d9309e3e5c14895cb2a56462a067c019036e5a0ca9c96a7073602e4198812b0e021ec419980cf1a72308c6a985c301b20cacc278f97312e0e9414882db03e2572ca958751222e0b9c7bd40cfaca61de43a696a702560d3499a8405111221f406783a5072a0a04c278388819f36ec30180ce803306dc095801907ea0c7c99a826511ae1d8448c948d2006179c947431f80320ccc1fa81b7073602e4198831f2a720bf4b2987412d4e04ac3808c191a6e036419595cf064a3e5c1d29701254611fca558d32863f594c3a6812b0716180c51d8d40803306dcb53839b017204ac1188019175e2e9c157c7610b860cd2118ca750af90066095840507d20d340db96530ef25a9c1988231074a00643b0859d0e7e2dc443d80d931560c92118c12b07d206dcb538bd30bde4dfc301890d17ba48ec9e2996a836f0e6c05c812b080610bc11881b7075e0abc53a831f069a16748f483c111ae24642f7937e863f04ac5d78761063e482a157c3af036e08c42178403073602e40958523055e2ebc5d38b6f17461e041d2876124161e44489887d119a513cb8e85c10cfe15a4bda85b9050e579a157c3af036e08c4217812b055e15f45e9801916e10abe1d781b7046210bc201839b017204ac3c883c928764d1400a88d730a224649bf85e7244e0abc2f68b1e87930d345bb876131121cfc2e0887b0ad234a21d7c1b7046210bc201839b017204ac36a8333075e4cd446b891923fe30ac2f7948c875f04ac61083a50ec225dc4898919119a225cc65438b8ec225dc18fc99b122506de2178403073602e409581b70666308c6168c5b069a4cd416786d70f020e9444488d710fa23341ca896302960c7c1c4cc430c064ea4625431f850202e461187ad0f2254842b492ad189616e462b84d10b82190c35686670e5906de118842f08060e6c05c812b17622de45f8834d268a1e041d2888912f621f45f68395036e0a045ef92ad0c062f52118c42f073602e4095823106c60c7c1bdd3a90c062f7a1b1c59b294e0fd41f483378ec229d497b8335b0364e22118c39b0172529c1cd80b928f608c41fa83e9066a2e8a118c39b017251ec1f1842f08060d8c0a48230866b04ac1b0844907c610bc29187b107ea0fa4a158761174e2dbc4b989130f220cdc19a88cd2e3a513c33f85c10b8e12dc2b480f92f6a16e47958ec1050e08a40a48ff486c704ac3c08445017251ec3d8831f17622de45ea8995069a1e4407c850717da2854375828725020e5423f8862863f0f9c1998c2284635244115823103d503e63bb85070ad203e2157cba917b64c8c5ee40fb81f645dc31790c28377180c2be412b8256546c3f1812b302e1d34c0382ae825704ac38087b1063e06ec26a85510dba4d6c538825b0fc602e468583632d4e1e44119837b0a3614742b485810b710dee60886eb1a1e11fc3a986e10ad234142dc85c10bc50d8e6088d0b0dd6343c538847f0dba13545758cf30ea6170c2f186e11a09096e9ad8701157e1f7c99e82c5293106ee1cd825b03750abe09582af19e5096e095879119e64ea412d42af8c060aba0ddc31f02561c043d886252ca6576c2018cc91822343cc928d0b19b21eb416886430dd606ec68287630d021b3c1b18c6f0eee0dec1c4880109a233f42b5996b079211da1c4c8d5119a19ac9c5879d08fe33cc2e0941286f704ac4458889271a233467e938b075e33ca1b1cd672ca106ee6088cd91a1e33243b9837b06c611dc0dd8c6f2ea659443b284eb1112098c46687892d8d06ee36c8c1119920b4450d8357173e1d2c1f386d70052631c0dd888b271a33f21b1c56906c50dee3b983452606141c23b836399e615ac12d431fa7ce1f8c095878f036e33f418f848f24a6125ca3285692cb216d438c818514ad0c7e095860319e5096e3018cfc82571edc095825b0346301c301831f0ad6302218fc6031476302212dc1a3302e1d341c587610f6e10bc06c951b302e1e3c3bc874d0e9e4b1418f8777034602e4380825b197e0e246ac8b9706c6)))) (q (q (ReplayFast.packedGroup 6 0x1a40358203040265e40be806900aa014c027805100d61c7c3f183b101762ab450d89ed0752271455a9753068e44948289131081a1d9475a970d002e15742d387d72eb22a1a05dc06b00d20ec43f18201077a05f40338055009e01b4120855b32ba02ec528824d049e09cc4d2947112dd09ce027805106f5093e127893a848305f438c806900ce01540288551330216dc1ba824d04820cd44a2424f926224dca25994b125d090603580690772013c02882730711080e1dc91a4840310ac120411b849e046c1f28a44829f014c0289077029b44ec1c8918882370fcc12740c1a6f22872022c791066d01060be806700da01040228e6300320154027995d262e01a40338051049a28fc05fc9490c062532022c055009e0114cae93170236194c54386031525011608d9979009e002c034806700aa014c02280512fba29cc4948aad0406257c05f80c1049a286c1218201209243cc1428283029a053c3f34203b2f22ab402a805300a24b3450d8a87090a450c83f83a9072610bc8e3411b80aa014408d87912cb1046e08d997902fa01a40368a810b9a2a0c3b0820325ca298437a831f0bd629ecaab93a325be14ecaad8a2d14fe064c16589d906921b341f684fe863f13a4027800b00aa014c022805100d6451c84191dd0682479424184810e3a20f40b8800323aa03ac1518e5c8407046c0be806700da156c2be80190bde0d8c4a4411b82fa01a42cd82032d02046a101c59b02fa01a4b40805500a2080c83f859f2101080e2d480550c56476a08dc05500a24bba020c203152e0ebc56085eb00a601048a3817d063e2a2408d8055003e0074010804f00a218148a28a770e3a1bdcb80937513910c7e1018603152d046e02a80530cf60d045584041875e2b04101817d0bfa297408d8aa70ece010208dc11b13ea0ebc5608203152e0c7c3b08ab8863f17f452e86d3083217ac0be854727120c7c1e48915156219fc9498ab92dca1df4a358af882370ebc56087690236080c54b83b7079305f42a385fd0d5629742338ee127110ede1d78ac10ed219fc55c85fd14ba4e2448988cd2e36288a18fc05500a61a34c5f411b84060ebc0be831f00832b0454b85eb154e4fc448988cd122a4a4c320892b009e002c2a3806700aa014c028806b00da13a426896e52f62180c2ad846901ce2a249568ab915621a5c3be86810f3e416408d914902de01021d7c203152e0ebc2ff802100d663649e6899d04ee27d4553826b22450ebe2f4931314b90d8e027817d00d20144ab088ca84074ea40be806700da156cc1292df036601a4035806700da25840278051049a10d41014241848221ac2a742bb859a4e320bec17d00aa013c4da853d06c629849668a770576181c53243638c1e180c1b1894487532ab44e2828714350e2e5028a030c2e28321c4c06b00d20ee40278051142e0dee1188f9a866f15a46fe431780a6013c37c832e82fb0c5c02780550a7a014419b817d128a21144f7837b145606cc3048a6486f7014402780550a7a25144f7801f003a0ef40e199830c1e29820bec04f00aa14f419b817d14e60c5ccbe8a6106ea28ac1b1855f0bd6280c49c8a6e86eb007c027842d034e37aa1b1d52114c90cde18b805500a2181419b860b330216dca908a7a866f184c4a69983066b182c4a4431f8bfa297218bc17d0fc90aee2fa9685035222020bec04f00aa14f40be87e314ee01a4033806b00da182c302861315122a5c479896082fb184415d40238bfe0084011806d07fe21340a4817d11be5332170c86503f50aee2ff876f009e015429e86db32061f3c53789d707fa1dec4718a2a8523013c02889ee84bf1bb451b41e5a726137c9ca856b03ca4f0c12dd51d282216442da877301a507060e2951c837f48940e081bf09be1ecc37b86d9095a19c405182dd092229548ac928083e33eec10482051f4106de87381ff214d04f6bbb82051e890346a3284cb255a0aec3c986fd2f8215a44348185010604f429e974501a2256a09ec56910d20614a3287930dfa5f0426592ad0576155c04140f99b76180c6e6409f8d1a411a00cc12b0e021ec400c84d50aa64b149ad85510dba14c453880d5036e1f8c05c809f062e097c09e80f9080251ec11881f104564e7c8154231874a0e840fd41f1a30618d4864413d80324b149ad80d50f621c042a98a710dba06dc3f180b9062e00bc81d9531027a48ba0dbc25b003104f65f392d906e903e6c8b838305c2078c0f39822819f29c493c85fd17b100661cd801902561ec405c80bb019e601c3c881b728f6529c1d280f9027906de0678791300e04ac05d8405017200640f882310522235c91d8919112211341d281b717d50a462029335268a0f22118c0cf04624c5a0f8c0cf262e601c05d8019025607c4118c49728ca1c648ca853c83e307c4aba8c5b076e37720f8cb79076e2fb209ec3e907ce2de42ac8bec819f033c09580bb080a0d3405c8019027a0e94aba823103e246dc1f4837a83e307c42268b791126221c916413d819e04ac05d840501720064a5391e9223a222c46b923b10b22464448844d073e0e840fd813d036e36ec55a8d7d0c061b5c6e682ef035228a41318aa2836f23bc2f398cf200504f605d812b0172529c06791e9223a235c48c823133a62fc2067c12b0176101405c80190e02605c217951b01b21de43c7813d047e) (q (ReplayFast.packedGroup 6 0x244c1f9833e80a30d1c1f9840d2422397c4d5404f8eca2cbc1f993b706d64104596404587e651f2020c3f300471d941a3859b0f021ef4489887310fa0db472f8398803b0d543d8801d0a0e1bd400e86250dba51643d891a52ee612bc9ad95310a5a0d543bb802308c6126433e86752ada0fe4a5840238dba14b4bb992492846008c0008355140215bc25684d704c20de41be830a8047000436e9773095e4d6ca98849f28460a641aa809b0ad628042b7847309de139c13091150a0900762fe801c804300847de943080433e3c81e401f8c6664c200ec791134254aca8691a4802f1bd4256400b8bfa5062000c00b00420004035802304ee01a41d8876f02fa015402986db0ca6166400f871907fa0bf4b6389fb139e25d48828a3880170084000806b004609dc3b785ff003a005c0be8653003e1c643c196c7008221944e6800b0d450106010806b04ee01a41d8805500a6285c0fd89911556441454f400b802e100c208840b246227ea000c001008a27b400b801d0fa205f40348055009e014403583b114360e8420887e5156a02fc0058041213a41ac8cb876510ca257c08c808f148a06642148839138a20b4377964f27dd0176208853907420d1c3c383f30ed21b9c9598f15307640e4490887310fa531c1b6933305520944137404582fa007400b87d10fca0104035806900020eec033805d126e24fc4ab893b07e6104493a814f0a7210dc1e683310089019e20583e900ce22341704067939a285c3b483490ef65c5202ec01d00ba100cadc405d803a000402e80870bce005c3e887e502fa019c03685eb01765f4c96f855a8177013c005806b00d20eec0298a35141a4de49c08539226e10a417d89b6810f17ac2f789dd25be274a02ec06b00d200041dd80170fa21f9402a805300ba07ec4e6877b0ec208c46289137232e1e7c33f8669317e279202ec017009e1f443f2800b00d601a400083bb003a01443b483f30f7a244c4868919119a47f444b805d1482285c05f92bb0852270202ec77b074e481484e906b1e5e113a020c069009e01440fb956103f1000602e80870002005c20183171af10006043805d02fa010438686bd0d76005c3e8817d00aa014c02780010de61be43858433238e45048e98ca30cd226f2020c08700ba007400b87d102fa0154029804f02364dd41978331086a1c74c5f80410176030450d40bb817626543038dfb130a1d744bc40bb809e0144428823f0469010602e89fb00ba2914020801702fa0154029897501761c7448f98bf054d046e043805d003a005c3e88433023602fc4fd411b82361e1c1a681fd138a181c6fd89b725be26b20fed4d107d222c208dca1b134a181c20f8a0d0da614ec4ff40bf80d2014c028806b0fca0ee478b408780ba005c458805d002e021c05f89fb018325bc85e8a12817f1b1c165805d003a005c05f891f110e02ec4ba83e9084102fe20882a72566179c2f585e11519021e02e86bf002e1f4402a8053119219f433c8ebf0e9a1de433f87e5010e02fc4ba8865132102fe00b86c700aa013c1fa814f0c1a1844303970130de360a05dc017110e1fc4b91804111dd021e4b78a05142e170c667405d803a4ed436396a1003a4ed402a804f2e0200749da82d9002e1f44027805126c207f46198235047e484c3038984808329148f585eb2ab628d200ec041003a179c02e8087017647ac9728a270db617a451a95890ede07349f640bba5b6017600e804100ba4b94043c0170fa2021c0d981a70e1d021e020997f002d017652881b3148a17bc51340458df24dd2020c19300ba005c205804111ae24940228653002e102c959802100d609dc3e8817d003e1c644f28aab131a4a2cb998a9a80bb00742f3817d008a63643899502808b005c00e88850c2a17ac02e80170326184400e85ef0c2a1f4402787e5008a535c005405d925e06a44c2404587d20c6c20586d5059e501444588d710b2246417991ff04c635743708a9e808351e4a02896a803b00740208051009e28fc7d380170fa217fc3f2404180ba00760348067003a08fc0e281cb00820114112824c808b015402780510426407c83d91c51fc2021c073811102d616a429594b7018d010600b8045034e104420589fa803b005c00e8041008b104449d4041803a005c3e88041129a06cc05d8435008902ee0be806700da17dc2ec93b30ab5011602a804f00a241ec8e28fe10b5214ac4a492271289007600b81a9034e66140d481932eba100c00e88d7124a005c30392b3151a014c308860d14ca4ab453d401daeba100c00e80418c0e005a00ed4051309005e00b804102fa0074558801f80aa014c38c98be803b005c55c804102fa1f943898719004201ac3b78023133a09dc4fa865d074e239c5534017802e0104cbc817d0e3e1f8c00f801d0176660464080bf085e0114095838a808b046c118804504020304555897b14810806522897b155903063b080c1145a180c51a40c1818217ac1b340bf823601a402a8053009e0c9411d95b905162a1c5168a05150637a44d94045938a26a44e0859d13650076cc0806702fa0154027806d008a0074cae93950ab5007e0be871933021ddc0be806900ce0084035806d2ab60524022801d0032156c1dc8ef3292500760348067003e007412681c3052202fa05dc17d00ce0154027806d32ba60942ad40178082) (ReplayFast.packedGroup 6 0x15e4018444588160b3c1f387d2837306d40dc443987e634749e0920a8867069c52f4425887e0bba08bc1170226175a210c7eb2c59107e61383d3a84e4f0ca8e40df847a08dc07e80de86bb15bc1ae847687931e1c99b43b1868e2ed20f2d7f1071505460f287e302a10abe58c8603163508ee7e186090c26349a0f2c3c904760abc1e982f503ca50ac48c8897122623343b08609076228cc6608a2f074a5c74a2797ff2ff212dc2e382b101e20fd4a9b43b1848650ac48c88971226233448a92930ec217bc3048cc13276513c63b85c10c6215a427c943284770f4c1d882af083e15c41e981510486331c3c8986d0bde1c0c3d89225175e23bc48c8897327607ec11d988b035a0f44389802f0669107e1e983ed8c1235021e9c2af300e13a4590942b122621f4466980716421d843c887b70f6261b45808403289e008c2e08aef0ad2141c2dc83450e110abe15783d307da2c621e9c2af1a6e50ac48c889707a50fb61578d372856244c4668761197e5c7433f83a5122a4a4c2f786d3085e0064a9c8d2505fa1524b6d93b708ce1aac69943d3848632fc20783a51bae113a1e8c57131160c9a157c2af03ca180c3078b1a855f0064157859b03ca530a157c7610b8650ac3058913119a513c65e41578e061ec40138aaf0d810546a8d83d3055e0f440ab815119920e942cd96c32836170ca0791a282a32c8c66481510b36170c12190ff284e41220abc1e507a60f442ff98f50e824f9c17e93cd31b21f341f183ed0c36055a1f6cba91a7a31dc9bc89af1a9d0f4e0f283ec855f1edc0f283d107a60abc1f6cd4107a7180c1e842af9a860abc66043d1a72232fc69b83d11a720794c1585ff1a620ecc2f483a5234d0f461e893911a6d0f469c88cbf28560e9448c88972a362c646eb97f8879307946a183c90032182459143c983ca0f166a186051a5907960f285f527261ad406493a92a422c8c3098d2c83cb54849d481e516420ec63098d2a83cb1edc9d4856b0bea5484a158919112e0ec40f28d25162e1e44b688cbd04e651ec3d197f883cb54849d483b10bea0f142e081e50c262c621e2d42b122623343b08613289e2c021d8c60b0c1e2c5a0d1c3b12a42068a1dbc7612b2e4f920d1cadf0346183c60c43b1834630643018c1a83470edc61281a30736308a0d1c5690762306c0d19879122623341e98c21276e0bf421c83d087630edc61286f52816100c1e28919112e0f241e9844f04860ec21e9cc21074a300a1e4c7b728f615cc0d49926878b3084a1598371829068e1db8c25183a0f1448988cd0346170443e85690ee60f241e8c605182d0f2632583450f223084b5384030b72052c4b18c0283470edc6128c210ec2181460b944f0c12068c56f43c58bd630843b0944516dd0ede1db860718350ede2b88611182e185451d8ade8763548456f43af8c0e33da1d4c409089d0e668de9560872753142359814871737c48688631219d0e2673991510c7a10ea1bdce5f12c50de60c09560860f040437f426987f20942028c76100a105ee3bb8355010e64ca068c7630ef6102c1f28349074e04b402d9733060e55fc068817b112223f4134844d1a3a03d4343953686eb090c204844f0d42224a1b1d1af063e663a0dfc3f3307a481a068c34908160f94cac894a80bb224c2274051874a1cfc1f488932ff1013e24b80d0808b1afc35b8101095d01061a683c08047008c1d1876514a60e8c36985ef2856244c43e88cd1ac2170c02840238082011447f971b240e19fc0118b28808b1fc49108ac8804701040118b2b0bce2b8402298c3052607f2022c0230bce2cac91380410ad62cbcb71805d165a2cd43b9864724ce1aaa011c04107e62b841a383a3008a244c43988cd2e36481c33f8b29009e0e8cc6182810045000600081be864f0004193434180021dc219bc00113250cd60008a54855b000415641b9800206e2192c0011dd90c7e000865e86370004349431780023a42185c00107a50bce000925c80af000402b42ed80020f42171c00125210b860009112859700041e242a9800240ca148c0010cc10a2e00088ec81470004051403d800200f2142c0010a8500ce0008032850700047904273800229aa137c00114d1094e0008a6684a30004531424f8002296a120c0010c8908ee000863a8427000452642038002291a100c00105d907f60008a3083f3000450c417d800228420a7c001141d046e0008a088183000450040bf800227f205dc00113ed026e0008748811700044f5400580020012043c00113cd020e00089d480db000447b406b80022742034c0011395019e00089c680ab000448e4031800200c2029c00101050106a158913119a35842e1804100aa014c5a34055a856244c4668d610b8617bc1a383a3104a2b32020d42b12262334b8d867f0bde0d1c1d1856900a60104a328055104a4edc5694055a856244c466971b0cfe51941f986d30eca2d6c02a879126922d8202ad42b12262334b8d867f28ca2d6c1f98d610b820e8c48691fd10fa17bc01186672b062d84b5385b90806052c4d540418bde0d1c1d186d300a60fcc908942b122621cc3b2836b0caa2334b8d891525261e9c1b08055167a133c91c98ed2bc6254c5ad864328be1ba4bd48041022e116c171808b04a6214c3f64055a856244c466971b0cfe0e8c2f7804105025df2029c7732856))) (q (ReplayFast.packedGroup 6 0xf420b1c14b1b2905762fe851481970f3406541538f621cd20a6c75505d9031e1ac80c6827310b4a1041278d6e0ada090c765069504463b1924080e3158c038410f882214e2076c7b101d90116362804481ef1ed41ae40c98db60322077c04f2b2103a63d6933881cf0e944cb40cb87ae0c2a063c5fd05c503163aa86c8816b01a413640af9e123c5a01bd057006d023e3a3932e8107057c0b28575024e192a02fc6070c222c6c9138b16809b181cc8640398a6a1ae40228520806f44fc82b907b0722463201ac2a105f6219a007c035001e039c86f400f809a003c996804d237e00dc0e58082806f00dc00790770422427a01bc00f011e41da01ac035009a003c83b8039203a4cb4c178e5e806b01348df8f030c6246ec0578035094612a40638662806b01348df86312376040431591c10c66437c007932d20ee00e480e811102d600dc02480b50a4614cc8da80cb090e138422b91b10982142402f95f1006a1fbc36c909f1052031403940cb801e41dc01c901d022205aca7340b58072407400790772da6230c84f40af809a46fc007932d20ee00e480e811102d607dca74807280bf130414f80cb031a014a026c00f20ee017c84f8211009a46ec01c901d0c6a437c0c78e5f0b3616a48da84bd0b99017e02691bb0c6a18b408790de809b00e480e84c7009a427c02f80af01de08fc0f5942d0a1a148ca488fdf01d202d4a5c40ef809a427c05790df001e41dc01c901d022205ac263804d02662074408805f03be3e0484f85fd2cf6148c01a845480bf013401c81ef00be558a057c00f042241da02fc18f098e003c83b8039203a07dc733404d80be02bc02640c583ee003c83b8f032da6259429a86b9043a46aa057c59b001e41dc01c901d2d2a397a02fc04d0b3602ba026c04d03a63e04007907700724074088816b0396437c102805f236a02bc2fe81330e7a20743058f331fbd02be86f800f20ee0814047c0391cbe407202fd0df001e41dc102803908b64072026d699238218bc86f4039811e0134047805f2376042c0c39693001e41dc08c8039018a02bc8d840c5801e41dc2c391bf265a01ca057c08f03ae3e0404481db238200e400790770232478400790772cfe0164078815302aa4584996805f2376023c0079077098e0c9410d814c8073023c22c882b106e023c01c800f20ee046404491a080bf023c0ed91c1001e41dc02f909f0232023c10885d103ae02bc7c0405f838a023a026c1c5213d003e00790df0c6646fc31a91bb098e5a3c00790df05f2003c86f805f01ce013202fc5ad0b66003c86f8f0302f205cc8c4901d0b1211dc1bb83b2809b03bc2d891b5009a16b42d9859b018a003c86f8f030c5e47042c285810b0640748d8902308ee138445388a5103e22743f7813908de0a7c02f83610c9a53dc88f40ef8b6246d400790df094a46c42c0935e81cf03bc07b8f80818b039c09080c50a46003c86f86350c5e18cc8dd91c1237e131ca16965b03d5048600790df05f2039c2918f030b6246d4292852b23763f7c263866281cf031480e8523001e437c31a862f0c6646ec8e091bf098e50b41528f811fbe08b4964889f213d0316007808fa1be18bc31991c10b0a46fa007c00f011e46fc31891ba811f023c8e0800f0c5646fa047c1db1032427c00791bf203a05dc089808f026620840ef8f81018a0de2063c533236903160fb822700223f7a047d1bf010718ac8e0403983ae3e02008c08f102a20e43fd9696801f039c090800f02ba558a007c121098e287c0858075213e039c2d985b10b3606040af822704523f7c8d582a5001e40740ed91c1033e174401c91ab236a462423480331e9a571c8e1913b071a19a467c400f9fbe023c0fb810b098e46d4098801100060bfc07580c5001e2054255882123860c7c16091892c9a447a008d1b5058600cc7858f4d0106571c8c491c322764d441c68f56801f00dc7ef808f053e0134063800f102a00443fe817523120b1c16182b923863f2c281913a824301d484f80e70b6246d42cd91bb02c607dc1138fdf0a4e46c4316812082c73c0c07291bb0c5a160c8e041218b024702087c1cb2381039e0c08163284e3a8c84f81d11f02048480e81f7044e3f7c07382a529722054087829923110a96291852b32ea46d20e8c18103be470431696812375043e410810f02ea04ca065d18905560a9488f4035a9223e0401a8533236a16a429a80491e0604641088155105e118c8c480cb061e000c23480f123560dfc18387112385032e2918533236a16a408c821102aa20bc45484e1236220c4427822b01b246ac1c784690e3a470c15984ab03a2121c246913b08ae199415a80ca88d310fc0014463863e01b48e18003056232ca01cc2bf0071116e2d48e5e85f318cc8df40f781d23f7ca4880f7237614349af42a5a3120a94159913b1c1a470a065d6f52be100e688f82b922760b1c8e1808100da000c01c829f00fa07140eb909f1f0210740788f1d10122104b8491b1019641dc2c3945d237d032e09080cb23560be40af8c4f044e3f7a22cc1db23811156b4b8fde85d716cc28342bd830e014a041c2bd010500be01782ea856f1afc358425b8ad2096a10dc2b70105003e295800e82db05b410a82111f3d05b67d8821b205904962b485b90b7e172424d40f3ab2604940b6849a815f022407980ae88a7) (q (ReplayFast.packedGroup 6 0x113c319920481a3034412a82f907d60d249bc8cfb0672580499a42f981a20954213867f131609ac36883bd2f4604b41988309253d095606883bd1b8609541d39667188e0be4ab88353111223349038da7300e37fc6e342f9880a015a068c01517ba0e6c5f0898312fe0342179d09d0ba2469a12acb5104aa3282160cf772efe464a15ecac306662b6a149d8c32afa0a4c24a427988160c4a12acd3d1b8623a400a423587e23b22116d335161d086e0ec81e10b2507fe07e96d30bc9074e0a494330832164207bc63501ed00aea13816707a600ac0c441b987d21d843d6869b247e47fa0c4d743291649ac866418782a2068a0b5c7912e6e05aa0c1c39f07c6111c21d417f99d60e946d44169960e0e945a5416387f20714086415b82c6419c2cf9064828f0734a8e414388765db421e8443229504e609c8faf0412422a09cc21503fe3eda086c3553289041e703817e8203072c7d640f78c663f9a075cd4d0e0647da070c5490dd222ca066d29d1add02ae72a80aa8197312c3028c36817335143028d2e81572b445f040a59982181c6654087a662467a038c70500e1015e02b8d05010e02aa02bc0cd014a02e467686f50f22601c3f08d0300ae302a052c0cd1616032c67b80a5198602e467686f52816340c201876104860fa400a923506a62434634923b311a15ca065c6091615029658580a501c202e46768571010e341c3c8852d0195038605c8ced0ae22c2caab8cd30bde51d448c88970c2a341c37a8791281614b46818403242a31a205cc0b9019b021c68340cb87e631a205cc60f0c162c2c0958ce081570e6c68340a58c1233da043c0870c2a2c2a043c3af0c222eb467040578ec2100c0958ce1085a330c16883e90de237cc91a872f019a245467b873b128e60946694049874e6044903404587060b1c53c401780262ee40a4835521f2004c00b87290f82543200bc14906aa005c18383552a1a43e200bcbb900270d543da830b010e004c00b80a5008a0434183815b10360f7c02b85d917890116052801700f2004c043830b06aa0114cc783df045a2894acc83611c3a015c007800303a6112473b90ff200241247b382b1096e01240788e1a808b01e40528a25002e004c043830b0e220234022837d144a0d541b08057001e000c22490011f8a566482485191046202c0558f6703a6523a055c0eb1d41011600b8711011a01e40528a25058e1324009808706aa4cfcba1828305e6041c51f841d028e0112052c0a5002f01e41aa993302b6663c26480ab02160d8cca28017070502aec99815b00f2663c35f86b70026021c185805709921ed40d38ee92ee60a0c0f5850d0d610296085956124920d2a046c7b526f604042e580e080f3004c1ae4045883a2b6200bc2c10579004e0098355002e1f5ca1a8045038a6512022c013002e1f5c93082df0d8e5714a1a87130e320d549d7878f0e9a00743bb9469010e0c2c046804500f25c0493c943280f346f403c8031024602ac1dc90f880f34b742ad8079019629e2046c0b9036a24448de8536802f5ff40a4801306aa43e4a989773275e005c8ac80870f1e1bd400e830b0ab647bc1aa90f9267e0afc0d59127011a00bc13a8030802f005c1aa86f5003a1ed41ef86b702b6663c3ac84c9144a5dcc14181ea802f0d5409c994502865582009c355275e0074043830b0eee1ed423b801701ee02fc0609261085a242c8ac801325a1028ea388bd280274ba43bb84770ada1bd41b0871f0e321c4c3ab8563014a14bc6f0814928a6148c2ab8ea9281e387474c89e31d4e15fc05180131ef205a40c190bf1ec23ed481b8e231fed060e319912882d338747958f471fed004e753818302d243a400984491d1646b20c1d1290c6642d20b4cf511e561fbc45281691ea63e4480c82e900c505a63198ffd1ff6167c27040a39c3a086c7d48ee302d20ac425b8f2a802f15dc968821301461c4c2ed8016810f0d543bb82ab010e052418740ab824602ac15f90f882b70d5408683072635032e017944881172fcc1998c5c810f0d543bb807d00ee0d740c182df05ba0b64043808b0f2609540ad818707ae29e498d998f2d720d2c0c4818d01961374b7c8234830f056c1aa8777010e1e4c16c807703720c4476e8383030e0be413c431182b61e4c03b807d0eee0634a58903b04f3663cb5c84dd307d09561aa87770306021c3c982df05ba0b641ae807700fa0954a1a834b296240eccc796b90b7a06ac01884dd0e1d09569fa8183b266060c21b926083070d541ef835d00fa0c2c3da976514f209540a182790df243e40c18311065216ec2db4311813a17742db42798df24ab4c61880f0e3a0ca212ad26106220954923989304f10d76c6987e48697050c76e418183021834a4a430f86aa3a22185c35505ff052417f430785862ada17fd0f933424cfa17cc10d2b010bb663a907c85c70eec973979a856f40841b49120856b05242fe86dd08f64c148b6836f0e3262e403342b38766469a155c5690c95087e1cf8edd289505b60b6821d043e085c7ca42a58d5e487a150d44b0f46187c9bc426da2ca468a116c1cf00ad086e7c68209040a3e2a0e8d9c3338a360200bc7b1002d007e00f90e121c506066268603188905e6200947b001d038607086f7095d05de0bb80eb1edd05de7e880f11e9105d61f2837482e71e1cc3b416b8f66) (ReplayFast.packedGroup 6 0xc1a13cd9030bfe1f4418c827900b6181c068427986320c4c96d804b04f10c4e3e885ff0096181c068805b06250c8e135876b152109e63038c7681a3012c6d481fb1b9e034445b8d4104f202946e44307a5b60c1a188c64106210c6630686030646012c18c836101a10c66329804b0fc60c62191c6df064623943f1804b1b9d0c8e36f88e50fc6016c0258319b20632a2189c09318cd04ce089934b02650c463c6876b0e5500e601c83228307110c00141438876050c0c184410896455a187c60b0c0a36a2185c60f061318246d4430798fe016c6aa42a99a22016c63840eb8db6540c6d1805b192d03266de805b193d012ea90804a80bf0714844404b81920c2402f861500be090c02580eb25be064c2fc975705522e3c63f8999060e3002184c05f048603ac96f81930bf25d5c1848d5517e626641838c5c86134ea4cad43078a2e07f2075d75700be03ac9d4830900b6032418598d307c60c1c121830f1122113c1d086131b4634ac2228ce4861f48ec30a95711aa90c2e6ae8d7e8613032415493a900be18543098c96860f184c5e342a987fe17ca02fc0c931a60ffc14293a931a60ffc3088b43167e017c578428595fe016c5b340eb8be60ff4142840304ce0aa43e3983301d61c0c98442a9b1ea1d34c37428587fa1af420182670fc61f7a133c85d1a9a105c86d4255a39e18cc8734185830a1bea11ac7e502b31e44c36411793c23962074cb670c26368a030c061100102963c98d6a80b70e6c025c04b1c0208d402d92db1752181c025405ba5b6012c11a9259009661d40d183a7046a016c0fb80a52aa20d1c208859b050a0bf437392b32072248472f887302b1018613588a310e60dc2025c06131a60f8c11a86a9009603a41d3876506c2481c12a928b260a1aac13195c908ce045c691836b1a8a2ecc69d84d10dae17a443a977d25260bf427b877d0c62481208bc0612516098c1d3876509d6045c9fe42558cfe1a34023879e822f0b3c04987ad00c208d402d836125164c14131979f10de48ecab884032b920c3467a8cdb18265df426886d712da3434bd38ce88097018435480e9022e024c11a8cff00c223fc43880e9022e0954133847b00b603a4438825500c25e7c131928b098a179c34a826f074e1d941f2836d0262221c1549571059e0f1c0c981ed2922012a154c5e9177d099e03088ff10e203a408b979f04c64a2c1d3876507ca0db4098888704aa016c1b093fd2ae20b3c20183c70326131436f87af0bfe239423d871b0e0e1a54137893503da52bc702411791fe21c412a8467117e241494980610dbe0e9c11a805b0eca35145248bb307e205641b5826304ce4a2c26285ff11ca11ec38d8d230d2a134436b85e904de13dc08b84fd0a9a152c05495771ec90956030876d074e016c3b28361300a3fcc13182552f3e477c1b5427f880650540d14255834e383a074c36125b62622030d2db060e09fcc6983e325b617fc3b7823506c203441d387af00c20aa45d94061a5b64ff4074809304fe1904c6983e304aa17fc11a836101a20e9c02d80611316109c13586d10672233c167867f10ea21649ed8cdb0ac213d437286772b9242bc88c824b04924e82074c23506c203443b785ff04aa634c1f1827f01d2024c68640e98c820e9c3b2877d0d024edc47380e9120a23fc5df855f263221c43678bd727920db4233813121b109fe96d88ba84ab1804c6992db07c6095418393fd046a0d84068827f0126015c030c779074e0ce4467887708ce241c259806084ff0e9c6a5864111ce09fcbcc82fc860f0d844c44255a5b61dbc11a836101a21ebc12a8345069211dc2b491f484ab634c1f192db0ede180411a836101a20e9c3d782551766352c154c641176a239c18c88cf04fe068c17e867f08ce34ec37c957d287e4f5c86c86730b55095611a836101a21eac3b2825505522f5c00a92070efe157cc5442a98126634c1f183a70552119c4678056855309543008bd9055109fe3d5876504fd0aa611a8b7484ff1dfc2af915e84ab024cc6983e325b61dbc30083a706c21ebc2b48be30766015c8b5898b04d6233c85684671cb508d663c805a832b0f941d4412d8c1234c202dc39b25b6017c11a805b074e017cc6983e304aa09fc474812d032a2f8213fc25500be18246a24255b1a60f8c2ff876f00b60e9c02f856b31a2064c0e693ed0b2e1704233812d04aa2254bfc8cca84ab2ecc1b088a3119a485c9028d4b0ef21df46b582fc825b1024708405f8c2a016c096805f25b609fc36f825484ff0e9c1b08b1d04d60ecc21a8d4d2222432cb61827e84ab017c02d812d07e24b6c3b683a7160235344f9921c80bf016c096825480b7090c02d805f04ab4b6c563405f9bfe017a02dc05f00b6090c1d3825531a60ff415482f98c0e2c6a154c05f30ea0e9c02d82550486634c1fe81a30bfe1dbc3bd98d10ad606c40d681cd0b26165c2e08467240a241498c92170c222c7458b86df0f320aa212ac40b2ae5017e121805e80b7090c02d805f80be1aa411acb2501262c4a02fcad916c2262c96d8b2480b7110c12183a70eca0d8430386330c1a184402d93ef0dce08d406885f92eae017a11ac2352eae2f145a998510e1d08d658c82fd0d1a62f202fc05f1631034606892db1a8234f411a839b1a8908d61d3877b175208d44f089af067221cc43b8895120e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd49f292b73076245417e86a710b2123c1ce412198e60d2c5d19221099e244c43988cd02425c6c131867f2de914460dd8d231a2a1bb41a59583123e1fc45d189771a3d0c1637986d90ee6196c51e956d2efa1a3a0ddcd1f060a34641a581bb162a17ac5d188ef07ea246444b8cbb26ee5fe2182c1bb162a4ea43098d14837706eca908d18837706ec1a598070346347c3b08cbb26ee0c12186c30d0a2232a41fc839117c20fd428145118a162f82212c2cf0daa0fcc21289868a170e441f9850b122621cc67f834707420ce46e38be107221b646e789771226373c1c883f31a8e33fa287c26b07e60b3cab88e27130d142e91083908a0b0d1cbe14503891e003a27fc25109a113f65f483f1179d038e16c80e2807b17f436e814928a600f43aa80c7016e1c2c2b181f288a70fa4970421387f2084a11ac7b308a60c9a003c0070469062600381888057001c01540cb800e032a1e2c0070789008e003802281f3001c07c400d800e003227cc00726c513de003937c89eb001c4a744ef800e4952276c00724f913ae003992889cf001cbb044e1800e4c3226bc0071d490fde00383f689a3001ca3d44cf800e456a265c0071fd113160038c2883a3001c0e844c3800e442225ac007190512ce0038b2a8963001c48444af800e67ba256c0070f7112ae00397528953001cbaa44a7800e4dba252c0071ba512660039364892f001c9b04495800e2572249c00712b1123e00387e4891b001c6ed448b800e3322243c00719f912160038cf28907001c6254481800e2ffa23cc007169911ce0038c4288df001c696446d800e3622234c0071681118e0038c9488b7001c5744459800e2c4222bc0071af911560038da08897001c6dd4449800e2d92222c0071aa5110e0038d38887b001c63e443b800e373221bc00716ad109e0038d42883b001c6d54419800e372a209c00716d1102e0038ce68813001c6894401800e2c8a1ffc00718b50ff60038de287d7001c6cf43d3800e30da1e8c00718bd0f360038db6878f001c6df43bb800e355a1dac0071b490ebe0038d808753001c5fa439b800e364a1c8c0071ba10e3e0038400871b001c6374383800e32e21bfc00715f90df60038c9c86ef001c6534375800e2e321b8c0071abd0dbe0038c2c86bf001c6b8435d800e33621a9c00719110d2e0038d208653001c6bd4323800e2ef218cc00716f10c4e0038bde861f001c5ea4307800e2f22178c00715ad0bbe0038bb085c3001c5f642dd800e3712154c00716bd0a360038d9a850b001c6bb4279800e32b2105c0071b61078e0038d48837b07bc0c6810280ab001c3d984ad28f606f416f82dd00a906de00393671b7d05e60db820b042e423a0aed52116e904fe003978482631ddc0a485f5211207ba07dc007294d03ae1d982290eee0fe4076843481c35cdc2b5877705c2361413a9042807f056c2db857c8003001c0758b5500022cc426c8b65007e179caab96d116424bf4a1d8b5c807f001c0008b3101d62d5420682cd16ca1b5419983f511de4a0c48a890d123208fc42c923b112e17dc1789345089a02a459097ed289500060038001167e1bc420682cd16ca1b5419983f50f4e133c47080e116c617bc34f88ef16ba245404f886105024c72000c00701d62d541668b650daa0ccc1fa80fb0152676c178803f0ece21645908b5d122a000497e810791de17bc59840fb81d62d5407d8b310bee608a07dc00701d62d5420682cd16ca1b5419983f50bde51d49418915121a246411f88592476225c1779345089a098c590839f28960d5414697ec81d7001c20682cd16ca1b5419983f50bd6523448689192476225c9a2844d1642512c1aa83f91ae50386003840d16ca1b545b39437076a05ca04cc0070131034607d80eb01c2034400c92271d7a2b12068cb950c2603ac07d80e1158a620406840fb8bea2e6407d8605172903ee07580190c122b12075c0fb173217d45d08107158a03ac5cb80fb1732489c3148b94820f03ac5cb80fb319a2e6207dc607174103ae3068ba081c32e5c3058b950032183c56240d18c0a2e62064c2311a11019e3bb814900ce165a052c00702f1022e121841280c333d43018cfe80b70c3c6c886031b0d001e1cd8006809718145e3400780c2181c003804b17ba016cc818b8680c3001cc818b8f00b62fca003d903063209e41cd8307000e189c0fd4007860e03242ff804b00b603440038467010e634c3b785ff21b2078c0ec93d7039a04fc329805b077a1ebc37b94631afe17a4304828515760eccbaf906d020e0b048c6871f0d3a0d7a003c6530bfe0c1c064805b01a20d24c6985690ede0f9c16787ad000e022c6d184d3014a377c32186e900c237640708d7f22da4c1438c815c81c31b5c2f480e080c31b443b58060814b0d2402d83e70f2635ac052408b860e1eb416783e701920d242ff805b01a2001c02783070692016c1f38ddf011635fc9e380a59bb25d7c467408b860e1eb416783e701920d242ff805b01a2001c2f4860907665d7c04585872325022e1a4805b059e0ef483682a9011662dc3c58e5f1b5a2222045c3b32ebe4042003c6530db6016cc6985690bfe1dbc3d793d7246e086c098813f028a0c8c6ec80a508f611e46ef8d7f0dae17a407080eb0dee43d438c871f0aae4a2c07d80532b92022c360800681c3190c0704307b206) (q (ReplayFast.packedGroup 6 0x2c64bd28b00843f17d40b5420787ea0fa410395211751081e1f483f50c0a00645d241cf8c0a32f2040c52f08c101b6040824b031a26fc13782bf26b601b418f98c5269a4a0415286d901a63fb48f380032246451c8ea82fb0c9e31543068607187a489c62340818496063429e89bb010201b4b8240818a7a12e429e84bd01024c2c2c84027804e09da0e0c3e9138650aa039c3a50b3a01ca0d5d221122a244c486885910e648ec212957082ff48244774111a6ae4f040884167ad4e1ec40a8802b0aa214c418e935882b748840fd40a38146051c24740a382b6112c5e981471b7a028c69b825f146e361c3738db52af615446788dfb0af9056e0ad844b1b5e028c69b81471b7a1d9cc238cf0828f051c5a581672a4236a20b3c147169600643028d86828f0c2430993a91b0d028e22589671b5217ac0b38c41028e028c5a5414792ce36a40a389670032016a0b3c9671b52059c5a5814702d31c0c08e416792ce0c2a0b1c01f28b1056e22583f517a5051e3038dbc8287380c22782d3048a1082039c0733111047600f862481ef0dec28240df83ee006406f40e38bfa463206fd40b01be180c302846c81bf01dca05952101b70e6c305841c819f1dcc53e40af811204ca039c7810ec20fa4202834d0e7e09940dc887b1126258c1ca844f089a047403982470c720a8c418836710d9020e47f807d910e4cd417840798d1a0c1203bc7df0fc2001c00f805d0c162cfc2348b050b3a2c5a02ec479160e2d2c0b48b190ec262241f484050e7e18cc02e4045a5be06c4002403787de174a010d1af19620cea000c001161d007e00f802102fe183c3058603160a4ea458440258bde17ac6684021803e05fc28980193259007e0bf878f0f220aec3d380df003e0a64a95832d284e469401087d70516183c3018af50c16180c5aa8b39019e008a010c17f25ae183c1a180012896000c8358eef057a1694714401f82fe183c00f842b0fae037c0bf80010b860e948d1977324920df41d9400195aa0004573401f81be1e3c3c8874f0e82007c010808302ce49ac03f8077005a0094a3b83e101b61274b8040218e9e008415083db03960702010c01f006e5a0c06f878f0f221d343a7874100420f641ed86c7008a43d4c8481cf2a45011603c871f0766050a010c74f07f20ecc07183e1010a63c4a25802107161c7c3199150806f1d3c9d7947728a2051a00fc0df0e9e01f419f801f0e060b649d7938f28a2072487a871f101e0caa00fc0df00fa0cfc0d581af05160aec3c7801f008a02bcb6181cb02c6072414d8037205617ac52c40458f1e1e443a6874f076654c41fc9457093e5714a1086b70d7e1b1c018846500f21c94b3a8659008902be19f878f015e0a74ae280e383aa051a057c0df051605fc3c78791015e056c1fc80790711007e3a780df01c601f419f878f2ef6491494d976908461c7c01090f5003e03dc1c581cf03aa081c10f433f8516037c0bf878f0f221d3ca2a83db02b60a863a687410435056e1d982a10716566c0ad407d851605fc3c8874f0e8203b4041959924d601f403b9477068645442e1805a81bf1e443a6874f0e8210b400c81a72ffa3b94a3b83db07c20ecc3ea86b705be037c19f839d044e5be4118838a873b069c10d823886fb0fe400b42bb857610b40bf874d0c1e182c301846931ae10da15dc17f05160aec00c84ea867f54ac196968f06861a4215dc28b02fe0aec166c603086d0aee307817e81c7038c9d683e0841711e45838ae3169605a493d417f8f1e1e4415d820b2ffa05fc23c420b8f220aec242844b074a1e3c1e687790e9e0df41a3820b003211b437481a7061e51dc239840d10fd082e3c882bb06fa11e410583f1061d082e3c882bb089612141d287412ff22254187887306a20cfc10542bb859a1e4415d938502760e742678b8530962fe2267c7910576134c1ce82cd270a04ec3c78741068e133c9f2984b122a244c61f8c412632607419f8c3c899f1e4415d84d3073a1444166938502761e3c3bc8bd116e22b3420682870a260e549a784ce8a230b343c882bb270a04ec3a084d32ff2225444987f10f762f0491a86cb17a627cc5c244d387ea0fcc5c242cd8f1e1e44677864319e21e9c1ce80d10a22301c36a8977160e1bac16689150032144c46e8cdd09a633aa288c79105764e141ce80d10116301a15dc74f07f24ebc3c78791003a15f436985ef0a220fd4477800f122a1f5c1ed81b32ffa05fc5a28ae305762d22288c78f0f225ff40bf8acc873b1e443a7842b275e51dc1fc83e3076604ec9c294510366069c0e4926b099e0e7467599230bd6434a267c7bd178217ac5e6439da70a244c48c8873112e5fe45798b450a0a17ac72f906882ff60840bf8cf1090a301c3b0808b172d05fec1083f91d82090c207817f079a11cc143839d029204320bfc17f003a15f20bfc3f90bde133ca3a800f12321f5c44b828b2ff218240bf44cf8bde103cc1083f91d82090c0fb83f5099e0e9428a8511073a0434b6181db281e44d228ad82116e114461438bd0873b0e7485944cf87ea183c5e9439d8fae42da1a5c5f504a106ee15c94a882434f941fa8333268100ae65d8d1f0242346c9bb81bb1a461044a4f82fd0a22123c3038d190f6630d45d685f50afa2c5421a802b31e5048668f834b17461b5409087770376348c3b087870822) (ReplayFast.packedGroup 6 0x499cc7c85fd21b103ee23f9705018e05f405c80fb094a091414282fd07ce0b82142c6e90bc600540f1903f0509091605c83d3048a11bc151c30706661562122c0b907d504fe09f92cd053104fe1d99773031e093412282252f2202e42578607027e109a122d481326666341b1417d817203441f3848a828f00342094143a8160a62074c0e907f207ec5f983fd2872047c5b38919112e07ec1fe99671a2103a60748dcf0bd60ff208fc3fd01d2373c2f580b9091e003c5f988ef122621cc1fc81fb09ee069c0fb83bd1a220eccbaf8505234e42740f081e921aa02be7bf8245015d03a61fe848f0172003c1fc8bf303f6488448a83fd036617d4aab890f0bc235fc26684df0bde368c0748f3b1ac60fea080c6c7315903de15b800e810715a4077407d8d1a027cab696f4801b116422480830b8611e43c8986d080617042b485b902960034200834d12c601f443d4083889203dc154876308b200342008083289d03de07b811f08f103de36c80f7020200340a384370f621e442b485070c8e61b4218860501ea01c4248817c823f051c16640f788920dfc3b2800d08020d240a3843708b2358447f88fd10e221e4151859b0f2261b41fb840301ed0406224800d0802051c21b87ab092612543a0875f0eee1dccc36837f07ee0aa4201864108b21e044018d61052a36e408f856511fe241c16a888710e2225c0a1400d828e10dc2248459074a0a941bf83b30c0611e40b184a908b6007c968986d05621d1c1e58101001a215419997e722960aa444a871513e50ac60a38437089211641d282a506fe180c23c81630952116c15587730552215417842a5828e10dc3bb835505560a8e3018478828f259c9ca8146852b604c88e423585ae0b6c11a4147828e0a5423c82a18bea556c12d979107ee07140e68dc0852b182c9d480f4828f051c9d480f50c1611e20a3c5f50b82100437a940b02d6067c224840306fe064c6dc878108b104060a382f081eb2c14150846902022ce42f580b90f7a244c4668873167e0a54b8e867f08d202e42b48b3f01ea0a8c578877706aa0fe43258502854711a405c8023260a2cec1a88aca82030a5459f810115e215a407a8469280e008c58241018ad203d43bb83550c96040214acb3701ea0a8c00f82950c062ce214acb3f08d202e459b80f50ad614b414a42a397122d0a150c4690ec22cfa14acaf1240e06fc47f8b3b0fe24bf49058b2681eb03d458b41438742050c28240f588d22c140398b3e80d71dfcc2b80b90ec22a54208971d289e0e942f8806b1ad212dc15885a101ea0d3a10fc40d08222dea01dc1310c2a084c01d979103664ff2109c1310c1204c40218615061907fe1cf91a50461010e02186090263051c566813115b2180c0214147828e37cc3698ac902622b6456a87610172010c2f587bd12262334068956f2e39051e0988ad903fe005456a87610172010c2f587bf1232225c48988cd028e1e4449687a704261dcc0678ac305562b4c1d383450efa0a54a2f844f24221e7c3d08567048e2a920ffc1ff15962b542b4821301de2b0cb718ad2842704c456c87910ad214b40688073158d07fe0988ad90c0a010a0a3c13115b2010c20196a70c0a2b2a098c7d10c0e2b3c56c80d102622b0c4468967158d04c69b6810183664fda035c0b92d45010e0718131007701ac0688043028e087c2b8939901a2010c2078243007601ac05c838f21ae10c4309810102a22e8a080d26f0541010e068806b01722b1c080857127322b242f79475121a48ec0219428820301ac563821301a100ee068806b00762b1c109806b00764bfc563823f01a202e42b89399159217bca3a890d123248ec44b94292466064c2b98ac2807701ac1518431054a15c43c8988f311607fcbc881ad00ea0404018858b0b7e12f47e0803b09350a96068806b028d0a8e068806b0432051e3078146843348340e5989484272b342ce8ad4828f2e9c028814680d7084c035821915850a869d48b8284334ea43098b8280d7007ca2c8769036602e4068821932ce2254449887d0fe222e49c487bd0bce01ac37a853b033e15f210cc0d103661bd42fa806b0a76008c00042138366084a098d52101c703440718b8717ba04c456783a10ed202e4bfc8895112623343f8971d23fe48d433f930513b504c65ee80d10dea04c45b98de9023a2ea2098c0191786601c3058bcc81c7034405c80e3175210145ee87611bd216741d2873f16e62f344499807089e090c56740e3affa2b3c5ee80b9074a5fe400e8893176e135c45540b9826202e407182a281730fcc05c80e307ea4c02071c0b902620fcc1fa83e301c62e1c30184d304320a82071c1312ffa038c00f80b907ea0a9456a8acf0ec20cdc3018acc854b04c400f852d01720fd4304860f0ad22f32071c13101c602e41f983f517022edcbfe86091591038e09880e3003a04c407182a386aa0f8c2478149328a005a071c0b907e60fd45c380e30543182456140e387e604c41fa80b9170e17ac0fd83e3281a2dac06883b3074a1034150842d01c50a862479532853b17bc25a40b982620f8c1a5404d809a02e2103c4bb239504c60988453040e0fa41fa8607176504c61f483f516fe081c5d98131319a1854563413187c6185425881a90261081e1fa83e9040e2b1c3098ba5158e4ea43048452808b556c02282fe8537))) (q (ReplayFast.packedGroup 6 0x4be05c92b681770a7405d4129ae52059a093c7010a81043e1ad814c821302e4265410581723c5207fc13105e103de0fb8e5e81e71b1409340e5817247fa06ac361270102f63c5887e8023085400840b58172140a058c5c3076d02be2c180e481331e44092996d01e501be2fa85e10ad61ddc0a4955b0b2e42249324017802e003a031c7912a5500360068098802f018c00b90e7088e463c12a83252479005e00b806307c6072c0e381c523a23e148108f0b00de07dc111822104de3f8c83e84a31c46236410391c680df0f8c0318017038a072c08492491f824ad487c401780de071400b406f80c6439c223918f05864f4c00bc4d100c602e41f1801700de12ac8c7406f87c6018c00b95c501720b0c13b80f706ea5d24082809720761b740fc85ca802f3b74ba3998d002d018e031806f07c6234c873846b239601bc1f188d321ce002431891ce80c7000c0578f8505d201bc1f188d321ce00248e7818d03ee092c0318227044641f485385a102e21dd497c8c3080c73f8c03187c90a5214ac98a91cb238e12ec4df40af80de0f8c46990e70012473c0ef862b23a101be037918e806b00d424780a1803e10b4c364055817251f201ac1a7077a07dc05e8021006a078411581df0452076c08683b300aa427480992f3220604ca01ac0bd06fa01541be83b321aa069c3da80d50c6646748d18585098e00d40f4850d2bd2289437b87170eb1026e41d881703ee026c11992891fb9026e41c882d20d618343284055aebe17d407d403587660ef40fb80af2139008605e8015034e5f8c01a874f07c20f6c35f80b103c217d42fe80550f2a026c0108238813708e41d9873d0cf21c7414b4055876608dc08785b32a15008601080ff235d00d600a80bd2fc6069cca6803503c2092412583dd05960f6c0da85030d6e1afc36382df00421d6c96e8055013611743ad87470bfa35442ad80b52d01026e96e84650a1216042ad809b09f900d605085fd0bea005405e97e30766069cca682390e7a570c087918f21aa391c01a86070c66047c2738047076d043ebaf80fb8c0e4de2050c5f52fc60ecc0d3994d0f6a08e411b8bb90b0604a40c28f29014244e406ac63521a902f600f842d0fb9028637b80d5066901a624683a904d60e0a00ac01501f6069cba6874f0f6a52043ad8747281a10cc214994d01422f8c37c83bd00d25fd424740bb86a617a41bb406989560ecc0fb87db2236463c84e8069234e07840f381e9015f4354057901280d3074426b8411071a09ac02b40158216181c0d38429329a04fc0348769021603eca06948108665d3405080bb002a015c0b98d8c8177069c214994d027e01a408580fb281a0f8c16c80bb017a4b3c1409949269e4d5a05ec331021d02ee3088cde80d3042ca0694810866069cba68429329a02846f980fb0eb61d3c1f182d9017a1ed41de812f18ce2e1c65084110ece4adc0b9828f191e02ec94380690e2e4b02097c60702175034a408433034e5d34214994d01421e9c07d874f068a1be405e8625061a053c085813f15a2050c638812f195d050e37c81a72e9a1d3c31280fb061a10a4ca6948108660d14a0680a1027e2b440a1891310e65d7c1f183390c0a36720a7c59b0c2e157c6f580d919d22f2c64b83111b39050ea0694810866069cba68429329a02846f980fb07c605a4ce187be827f0b6405e87b504824a1c06c87172e0504be186875b0e8e0f8c3b3812f1916654448988cd03f65c74a27867f33221704149821b317504be1d0834503a22092085c57d193e2f5c67a8db30bda277a07dc1a70852653405e834081431d3c3a384290df20b64a1e8a7d0db25d6c27285cb029a028419740eb8e421304b7740ab8c0a339203dcb9b27522f12036c6f70aaa2aa45dc4053a00610ec2f48456806b087c0684009806a131c004951900a6123c385940a80a701b401a84c72a32042c0c789bf064a0c7c00483632efa4b3c02981d9076660d42cd81f706c25f8c1b98a4b1e26408417582ec80a7000cc1a859b03ee014c15f839f0a060ecc1b08013029237845259021068a448463a82e527fa034481c80b9093101b6ab18035831e00d4bb9824c806b00d476187290532092c2e4814e806b002424786f5028500ce19984c480130a640368ecd006603ec4be818f2ee60ecca0795312ed2220c12689bf06c21ddc14f82bf03ee63340a480092cb21d3c3c8994512a2123c1fc800300f6399c82780351eb501ee8038f55006b0b9c05540098b36063c933817d21b207840ef81770012417463a9008801300247338f9d20a6413483a906f1eb2193c17380348013405480b900520363d3c278800880db3b340c787932ee60ecca98824d137e05ec82392aa806700cc0368ecd28c900ce07d897d031e00cc3e8848f0a060774075806d00f61bdc126824f03b2072416382c3057e0ae41b1872326ba1acc8eb813f025e15142d78316827f02942618e3a80db25f4196952b049d00ce37b806d02a604fc24780331fb21c9a036c18f2d02623c036413f827e054e4be83b302a63b5a09fc6f7091e0e4cc0a908d25826632036c0fb12fa063c26395610aa204fc247850303a20784036413f831e0064ab040fb92fa0e7c0c785c107c60ecc3bb813f1d865dccb4e848f11060ee4217842d0fae0b0c15f82b92a563784b6390470292596407d801902fb) (q (ReplayFast.packedGroup 6 0x47f448988cd10fa035457f89330ef603ec576879f152a05cc035867f133d011602280ff0122017400680d5016201dc201842b01662b6a03bc6f500ed02c602280ff0dea001c0838076808b003407f805d0136244c0588045000e041cb53802381221ed4006820b160e0b642988022820f0e9c006805d0136244c04880d5080610ac090847115b9011602e800d01aa011457981292d4e2b6c20180b381f60482058c8cd00ba003406a80fb1285024602e8045001a2bbc59083a701222c643bf80b101fd024600680451642024459280b302a200ac0a7805512260174577800730c6100c2388b0081670114590805d15de0034059867f020e054c58c81bf0c062c7497e8b1a82a7011402e8aef16420e9c0068569029e60dc02a8b1b122623343968d1d0b821df430282fd2b2203d2083c0b30cfe011402e8aef1642003401586d3087212fc3bf877d0b822c6417e85692b2203d430282a1163502ce02281a301222c9402e8aef16420e9c00680d50172041c48a8913123222d443988cd112e481c58c8153163a1904b7182fd317a602c378847f02b600ac4a380b305ee0c04226415b808a0244592800d1642017457780b9020e244c43980d5074e23349038b1902a62c74b7182fd28ca60dc11d414f801a179c2f598871635041e0228b21001a02e49ab947d163a4c14256409180ba00343e880b9071e140a02ec091008a2c84083800d01ca244c466814f001a1d84048805d008a15a4c3f8b00829f041c00680e5122623343b0804501220a6a083c00d0daa03fa048c09100ba003405c83f9020e0074259814f21ba5b0ca0791a4829f01741fc8013001a02e40488107003a12cc31a91b8820f0fe405a800c812309a402ec00d0172024402e40a586aa1ddc155405d820e01140a7805d02a2029202ec4310dea01720a7c045164a17d417c41078bea011400680b901220aba052c5fd005502461fc80130a06007c29682910af6314a022c04501fd006e089801a808b003405c82cf008a0244589911d11ae246447785eb0bde2d649ca8b348123003412f80f50c0e01141de93a903210176b538076808b003402280d50136099448a8913121a2164439923b15da001c287878f019e015a022c00d020e25dc48988cd00a21d8405280450e9e1de43c894412571011600687770172029400786f50f620ef402e86dd008a19240a485fd037a00f202ec00d020e25dc486923b122a4a4c02887770daa2c0c02e856b001a17bc3bb8149275217d407a8e2b0b2d017616783bd001a02e402e8167080602441554107801a02e41678001161e099488e876711ae2d7448c93fb020d02961de838f02d202940a784050dea01dcc67805c829f02941de800d029e056c028805c82b7003405c815b16a9029620180a5029f0ef41c7816902d64ea40a487770ad6165c9ee800d00de064c47a991b11ae24644bb800116ba1e3c34696ce814b0ef4201838f0eee00340a782ab068a64dc46b891912ee0294477414f801a053c5a28b090b3a2d520a7c00d017217aca46890d24764cd40a74167801a02e4259948d121a48ec99a816682d31ddc00682cf077a02e42f385f5291a243491d933500ba100c1e083450556059e584814f8c062c1a097c7611285017637a807716125a9c301805c8003003407f8b63000e07ec0008b21217a2d9c05c816716aa04bc47793570bce17bc5ae816b029d059e00680b902b717ac097948c829f4bf4598412f921a48ec11640a58bd62d52000c00d017200041fc8502800f001c5b1812f001a03fc3b480a50003058c000412f801a03fc910890d24761da436a8b6732d204bc5908403051665ca052cb2104ca2c3a003c007001a03fc910891310e602e40528b5b06a22c32052c6d90ee627cc586400781fe0d8400380a5001a488448988cd0efa347433f83a7076e5b8c486923b10e61da405c848f0b861bd40a78153163a55c4201940a82a75bd43b9826305560d141b5414f801a2c645a390410355001e00680ff2442244c466877d1a3a19fc1d383b72dc6001c2e18b47260a008ca20400782a6003407f9221074e244c3be83b70b825b8c48c88970ed20d8405c896702b6123c003816308060ecc090814f15ca2b743898d4682b74b343874153b0d60e9c00680ff2442244c466877d1a3a19fc1db85c12dc6246444b891525260d8405c81530a8e1544011805716062c24b7284670d55054e1d9814f84da0e2c003823f3399051e2fe8ab2801b00340a38967094d05361ae83a106a504ce1bb83a1090d03ee07d814328965484099414382864ea430493788287184c3d1413f827e5fcc0fd40fb81f6512c30a975e82770f8c2fa84fe81f75d7c07d8bad319a1e8c311813a827f08c47f74133803244e206ac76904e103263b287610901026e4bb815a8043028424781310042100c01a809b023e304c05c8781074a140c1fc83b318022dec8d39221076e246431c996e8137008401a848f034e04c40fb83bd0172140c1fc80c90766469c84e85eb0bde067404d8c49304a30aa04dc0b90806574c123809a804300842478a4f0c0e5f8c5fd841501a90086bf1848f0262047c5bd8c0112ee0e9c48988cd240e311410080210766602428541318266120c28983d10262183423941338262180c2394131a49e0f440d38035033e181c241407394b20dda028c05100e5) (ReplayFast.packedGroup 6 0x412a014c0fd0ffe34fcb4f824d0d6e1b6436e802900fe05141ef847d011d019605084d08073134405084d1000200e4bb883b301f601949e181eb2c5604e2032c13d000100e626880b10002134400f94a507aa0f5c21583b301f600e40408477011a0194a84967d2cbe3e6a032c001005e0192046c4d1003e4b42040c4d10dea007ca5283b301f600e43ec83d7000200bc2c18065871602343ab85011f360204475926a8073134407d83b308560f5c1ea81af0002007c37a94a5007207d4b15874303c900e600093c300ca00e47cd400d8002129c006409d81aa1eea045c1a328e2022c2f587611a8102463899702804b03143d880b301ee5a9c04e8025003a03aa012c0cf01ea024401280f7000233ec668876102025ca4109808b1811040607a809119f6000412180c501ee5a9c20180cf0172015448c8897089e0eac1d68451122e1fcc486923b122a1f145038a0b01661ddc2918cc108620bd4080863f0a9a152ca9b8385068a0aaa080c79101721ec42e0879b0f2e141c2b488eb068a09ec23f81b90e625eaa07bc0f501220004304860f19d502ce0008243019e03d404880c501ee02ccb5340f781f60ecc07a8091019e02e4062800101ee4324a4581970396071c8c39823004903de07d83b3019e02e400080f70bce07840ea806b2116246444b8217089d03de07d83b301ea024406780c501ee434c2f5802519f633ac63393c701ff06fc02b40f781f60ecc04880b90002522c0ee81c93046009403590691232426c44b820f089d03d607a80c527524c5c000860919d503d63078000819f031400093a9019d03ae26a935b0dba1b0a06ec5fd31f5033e3048486818b00bc00086090c26337a059c4030172084c07d9831013502c600f986c814f0e3c8c3409fa1221fdc843409d8c12000204cc60508a90256304843a812300bc247406f8eca1d8c13c406b81aa1ef2031d09320b608347e7405f87f20432022d0691fb6083484d403faeea08141048f42805f548401f802f272a1f5c3c78791003e1d3c3a0856b0dea017c03181650bea633c2ef939327da4f7c35a86c7024603ac10196b902920734130910d0089018e02f85f5007e1d040a293ec80bf000401f802f272a1f5c3c787910e9e1d042b5941b284e0cb414c805f031617d4c6785df2726165cc7c939b211a5ae47cd838701f5017e2b596b52d0242349d2402f80be00fc3c8874f0e8215ac37a85f50292556c6c2859700c64ee41c3806f005e046c13a82570a761e9202fc03f003e548400087910e821ec42fa841f02760ecc07d838f230208748304045800217d409d83b301f6024402f8006807f1ec42b5806b0ee611dc2fa803f036609441e5890e807f0264a9085f5275201ac04e87b10ad61dcc23b86f50fc24b44c45939303fa62cc022843104e6096412e84a1076604ec07d96c70e361c64080809501ba027c7ba832d230e460c279803e813354842fa93a900d61bd4a05819f2e6e011404c409db06e4bf2048c00103120ecc07d942e80d70274048856b272a4ea42fa95212f2204ec9c99737014e1fdc1cc81c900d66184a0b406bad8617d47e0838100d5029ebc881ad0bea5cdca909395013a15ac0539307282e096c0b040a7812217d4a90813b12ce4ea404e838f000207d4a698fb8813b024404e9791039a04ec2fa83b301f643243179186813f0f2c1c7409d838a5e42048c56b04e65a843d8856b0eee11dc1ab85f52e6e046a022c56b0f1e1bd43d8809f0db21a3403e93fb0ee61aac23b8475008a03141938273046a158c19080a6808b1e3c067402380460244022859b02b2123c853907d23a2174404e8119091e00248c7816f29b20554044882b1f0a207c0eb81dd204217ec281409d891e18ac8e7404580460244000823d013a490c05880b301fa18ac30586032a720004124804509d6363c2f780b91ab60c6c6c881111b1902ce07f907a81630244000809d2486008c05980b1014217ac6988ceb00a2028a059c41d0c0a11b438080de8163000483d80f7203e076405c91a8813b008c0488001047a0274b428b7501b208fc05980b10bd6181c1e340b381ea02cc81640f596ea1684081853301ea18b48e441038b524284059c5d10c1a0c3204ec0230122000411e823f20f602745ba80d9016603fe2d085a9239a471407ac4bd2a3102ce05881810c0e0f1c9418be881630c3461d841d24262fa204ed0a50b9e0ab4be9809d0b4216a48e6968d238902760db80b9235207740ec8f83203e02244b4409183ee008c0b680fd23f25a74048862b214502460fb802302da03f4b4e91f9042218ac83c4039a1ea43f43898038811b1c4c0464085a6f64af203ac07530a6502203bc015004101ae95e84e309be1364128848f2a4201ac0c7941b0432040c3c881ad023601dcb2c81252216237c8224077831e057a035c00109be07d40f794d32a123ee202ec09d274e070a022c0190001008e0428237000100363048390800f418484b820d1fa9000602e800d01aa02e407f809b122621cc00381fb00024c445878347298e0ce41318b5d0d1a5bd2003c06b000e011407f802301ea184407f804500d6001c03b800d00ba026c489887301722c4c5a783510f26033c5b04023801a017404d8913119a50dc68e867f28ca008c03bc00d00ba026c9ec891280d70114006805d01fe026c48c8897121a)))) (q (q (ReplayFast.packedGroup 6 0x4ac055800b0bd61e443d880370a0e0d143b087e901a100de005802f006e07ec02880250256318c3028c66806f00dc005802f00d601bcc0380fb00ce014402d8c0880df002c0008025048649ba035c00b0ed20d2401b80b90dea17ac3de8913121a2464a058873117a48ec44b80fb0806261c1b683c32ca2113c22695710679019e0178c49080e518436a80e280b7599c0714037801600dc0fd8051004a04ac631860b18c900de037800b01aa019c01b834901721eb402d85eb31fa182c2af806b19c66214672405b81f6002c06a8067006e00bc02d877f0b860edc071405b80de00bc02d406f8016006407d8175000100de00580a300a200940958349005e337467590c119de00dc068406780ce00943c797f500ce00940958071001600bc03c806f187632646d3840733c501be005806f0bd6384c486923b00ce0094095802f2a261814b288c6280f3180c0338025025601c40378079005e319a03cc0ff001501be0338025025601c403780a280e31e3c3b980b280df0094095802f19f607ec00580b90bd6182c0358a6d1b32117c5e3406780160354017805104ca028cc7e80e28017002c00c802f00020094121834d00f20e94716806700de1e442b4807104fa052c2dc85c106ea0e940ca97671ac101c6121807080df0004012806f00f101c643e88950c1206541bb40678002009403c8e2d00160ef4017806700631ddc3d885692d4e4c5c155864708620d641ab8491006201c406b809080f3000401780948017002c03c8485005e13aa03cc00b005e01e406d40998f0221f4466932680f301e4301800b061e1bd4716957500020ccc06f842f08e501e6005802f01f101be0178e2d00cf033c30d830e807b17f4370847b04ea019a005c02f01d60004c03800b0876121c241985f0625002e03c85fd0dea03ac000940b0806601c2b4879101320d3400583ff0f0200f444480b110fa233406493e100dd00f699a8318801703ac0008079013217f437a940b08064b342b482d1017a4cd488e88d11c060f8c0c983750292002c01e800903dd02f637a940b080622240588605017901be4b1806f2b2902f643e845508c611c406283ea816348ec44885fd0dea502c20187910f621ddc0a4850721b2031c0028e17034a07cc0f683e3047e03f422740798dea03ac000940b0806601c05e807901331814058407981d60004c03802f01961bd4075800100f212acc03940b080602f42b4879105a202641a68403077a1e0406985c10b72052c1cb887b110e4474302810881a70ef4302846302121d9414a407981d60004c0386f52816100c05e85690f221ec4283835701ee01e494c80d32866170408082d101321814146876301ea0a5207bc0eb0002601c37a940b080602f407b81018c0a0f4a07bc0eb00021bd4c03940b080602f407b80fd874a026207bc0eb00021bd4c03940b080602f430282a307d503d61f38306817b1eb4017843b090e120c1cd83a5069a0b4437880f506ee03dc20c80bd062503de3c887b10a0e0d5c01784870f020e6c241802b0ad201e494c82dd01a619043b186cf286662442e0942481eb0e9401783e52ca225ec4448471083103ae01786090c260e6a067c43b1c5a0c4a062c3a30f020312066c019028d03161439994816b1b4c2f78af881671a346ea93dd2d9d02c6095840a813f0c4c16e848302660ec41bb403987c600e204ec60f025900ce01984d6812700ec17740218042068a047d0f1215102362f7802a80e75fe400040658c12109a015c07300ca0ebc0158001005e18241af402b80ca01cc1d780a1005602341f38322811b02342be807300ca0ebc1ae80a10056115c2b483a5005e0d7cc03836f12f60ca4077860506e102360398065075e00bc301835e80e701cc032808f19160234015809319b6042c0009967328e2efa049c07300ca2304047c073011a00ac1fc80b4811b01cc0328d7f0126336a039c02f00e60234015805100a610141a680b917764dfc9049936811b01cc0ff8073005e0234000842d00ee5ff401a840d01aa0ecc8c6812109ad023637a80730102183c2be4081803e02e4c138569000200ec296840f04861b5404e8231306101ce01286f5017201cc3b980810bd6180c2be9827300e0aac0158c0519ae0d147099209245902060178cd080e700bc6688057004a1bd4301857d304e601c015802502563334366872f1809019603289b90c0e01cc49188610102005401089670ad2023407782c880e702040398403002a00849aa92bb19ad01ce0398081002a008437781a72b06094c3038cd080e701cc04081a728aa247c3f880d5010201cc05c808f0f7a179c487408f80e602e45e084d70f79023630386111ab50206493802b010221946ae408180e600ac85e825f19aa3334306857d186a181c06640738fa213d4039835d0f0e0fe41a9814d0646610c1b7801500c901ce3e884f500e61f44247807f86fa052402f40738fa20d4c19183f10a05019630a800080c702e41c183f1075100e603184d10072069c000802f017201fa031c039005e13440d3800107e218240394039807208fc26886f5005e5294aa39771076603ec03280012d864e5c13b80b90052018c1bc80ed0e8e0f7c363812701020fc4309846281030c4c30f830680c702e4000806300ff18241894063800201fc172806280ff000404f8fc7041a) (q (ReplayFast.packedGroup 6 0x4ff2024c00520d9011e0028046808b001455d4043800a391a020c00503a100fe0028a4a807b0014247403b800a123201cc0051a2100de0028d0c806700145104031800a3552017c005081100b600283fc805300141e84027800a0f1a012c0050775007e00283a8803b00141c1400b800a002c00e9521010e0c3430283b50bd6015405c876112262464466889719d20e94028944f009a18cc9e78076803b00143088607003a002c00f9521010e1d8492c8cdf00ee0e94c258bc2803f184424b9881006a13e200ec00502ba002a00bd08318ea409a004c00503ee123c7b3824903c2072c0ed85031ebe3d540048f5b18ea0d841b28369002d0026089824903ee08a41138f851e964bcc1df819910722084b1a8f7f001206ec7c38f6d026a0c0c1b082e3004100663178f88802f3dac9008f7e8027072400b400b8026002cbc88005036606c40e481cb038a140c0fe80e109a1004e002800b0002123c0098903283a5e440054013800a002c2478013062a0214b5081b3035a0172009c00102f20a2c0d6939d010a0172005c0050e1d001e21a8005800e0284003800b005e007400580130dea0064a058403003e02e4002802f004e51d448c8897089e244c46687910f62009439983450e6e0d1c28381fb0c661e82012c00b00261bd400c940b0806007c05c8005005e009ca3a81871226233443e85690f2200946a086051a5603bc17e878b288d00963b0878130b5007e00c800b000a061c0a8848b004a007c42f802903c601f417e938305dd00a600580190dea122c0128005005e1114a0584030026061c33682fd01060f12012c7910f620d141a385070879007e43e800b088a1bd400c848b0f02502c20185690f22004c002818712c60e540a582870b720bf42e080988033002c003802f003e109c302801908dd007e009802f0016001401380b928ea244c466801f0c06010400c8006803f35040978d308027002c003802f0026007609581cf1981004e017800b000e0e946a08019006d001e005802f00020094003839f02860e948d283ec800f0014274800b005e001c0a48013003a009c014401d93620fe402f86988027001c0a48777003a0004121800509d21ec42f38029003e26c4052852d07f2017c3e59773018202fc2bf8013012e515cb2f81f1007e13c477b4029800e009400080050c2600a405c991f28e900a6000800b005e109c237861b0062110a013c5ef0bd2109a003c02507660074000840f04860014274802f0072001c86590c908620f2c014802721a6014c2f785e90176012420e809f0ee60aaa013c0010486009400e840f219610c41e7908b003e0f2c00581e903ce3d8c7fc80890226009c3d8802c8053009400e80010486103c1d98007219610c400f803921920f2c00284e9005e1ec401990d3005200b62bd858308ed00a600380250766000412180392192007420790cb08620f3c845800509d200bc01990d303ce3fe408981e91ec60224005802790ae53b440e88350c120682003c039004a0ecc00e8001081e001427486f5005e1ec49cb80272302452c2188033230e072c014800706f202bc8c24027803a4e5c1d9800103c207240ee803b005a009c82d82112125009e1d981e103ba00749cb803b005a5b0c00284e9005e00cc013402d800a13a4076940906f2220c3b9802d283e0b02013c1dd03c23df40e4909b011203c40ec9011000201148348d3f004e5f84056403b803a0004012840f000a13a4017914d0066463200ec001004a103c12180050016054421582d9304200e40a183b32302432c0f081d9039201d4a3b81152d3e4ad2002c03b003a0004002802b01d6058c066403b803a0004002800b005e019200ec0050dea037c0058005085a006401783c4800b00ac002801d01aa010c050809b1232225c48988cd017203ec01d803c80871bd408e800b005e2ea401dc01d017217ac2fe83b301f6029a00ec019001600bc00e803b01c618145d2403b803a02e4005802f0daa00ec6a0876101ca244c48c88cd112e00f41d28cc0807b00bc0058d41007a250c698403b803a006405c800b0bd623bc4898919119a225c01d803d006e1d844a180418c0a349201ec00b0dea601c13f940a8077006400e800b006e0e940e740378c0a34aa002c02b001600bc0008005006e007404e40378002009420782430172050c22788930fe2026c01d40058002009420782430172002c37a8081000a04fc22788930fe2026c04940058dea009404085690f2200042fe86dd001600bc3d887770292141c01886490b2e010c00280c701163894061400b801600dc0208001004a090c3048051009600ac021826510a21d9c19883330dba00bc6e18c4927f600f40ab93048097002c0208025000202e42f79475121a48ec20d803a8083002c05c802f00b60144202804b0056014ca3a890d2476010403386030146601c8f4406780b6002c05c8051005e012c029802b28ea243491d933501c5012e005805b00a200dc01786dd0bfa012c07182650ece370c01e847b016e136a025c05b0032002c02885eb00ce235c48c88ef0095019e02d80190016014499a804a80b7019c095805b0c06181466e406780b604ac017992b19d5016e0958037001602e401787b10f22141c9669807068a016c6048cdf19f648b40e0876111ae00ac48c82b52469016e37a940b0806) (ReplayFast.packedGroup 5 0xca9080610bd602e4a3e89130c06233448a929300ca1bdc3b081d503ce07a402280130b8212243c2968f0b66513c538987b0b0213740778033005600241938047006e02d442482471c1639f472586830d0a1382009c0051772151c2a8802b003e5b92001c0050172002c291800500ca1854303860d0002000c55f802b0bde004c0ec81dd039207848138f8921560224089819b107220ec416881711f65a5c84182271fd9004e00287610016000c55f802b2712245494986d30bde1dec009910123e23cfc31a8557002e006427d80f3099a1a9428f81832509005e00287610016000c55f802b2712244c46685ef0026440431986890c2a1dec30680170292003200bd101015200040f692050882005c11791d0802700143b0800b00062afc01593891226233430a80010c1a181c032877b03aa079c0f480130d120024424801b011e35948128089074e391200dc00b0c2a00045d680050ec2002c0018abf00564e2430a800100ca181c0ea806d121a47f42f785830b02196c022800b000a5a3c027803500390026002876100564e2448b87f30bde002431f90ff09e2160487740138b8218cc2e390f11aca006c80040038c2a0004306860700ca1dec00580050cfe004c01585ef016a170431986310b8e009c00190fd00c607540f480092002423c00dc0890035000e0028065001618540008013005617bc3bd867f016a18cc31880270e3a000c01286070a46078421f802c804f43ec0f091e280274cf42a884d526b60b1482a400d81f60aca002c013001a00a400980050c0e0ddc243804d000a00540138130805b47441128229045642ac8418fed0c1a637c02c8df68053004c002807f0c0e0132009c00500162eb4cb5800112ce090c20b80070026439a013c3c9062500963b081412415007e2338052803b0a9c02d8cf9020a015a002c03d003e014401d83b3000a00740128773005a00bc1d286d900164f1c93f89f3008222548d397f9006a000200fc03f005a014401d801d0eca001400f80250db200bc013800b0b860a2408780e70002600c014403f80a200ec0028064804b0094028803b8292017c01e837c804b007c01d802f003a01a41a3876b000a0e84a638bb510de21cc014923b112a4cd4012801500e5008e11382230456008c01f801500865f8c01e83b301f60bca01fc227044608ac011803f01b2002a022c0350089018e87e81e70aae1324141871d144900160028062801b0014006406f800a01ea035c005023d01a6002806880cf00140744065800a140a030c00506190176002806080b7001408b4055800a099a029c00503a5014600284ee809b0014276404b800a))) (q (ReplayFast.packedGroup 3 0x600380010c2a001405c800f0006019a003c00300d60ef400a8021000a000c377800b0c0e001c48691fd2b0633ea003c0b933a6037401540038016001405c806500060004121800907f2015400390e703ba0784c11808d23a100261d980fb21aa07740f09823011a0032001c005000602e4032952100c217ac00483f9006a0032004c0050006548403085eb0172019400481d903ba07240f08023204e3e24855800d1fda044c1b081370021002600280b900ca0e3c002800301721ddca9080610bd651f448988cd122a4a4c0058761001244048f886350c661544a27802b00ba5b94233814921b10026005806d000a) (q (ReplayFast.packedGroup 1 0xc0d4806e80075f4c000c0070002000c002800b0c0e350467d8dfb131e00ac9e39168800f001403085eb0002000c018803900920d34025817f326d) (ReplayFast.packedGroup 0 0x3d001600042fa8001244e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39557 : (runProg 6 (evenMask 217) (s39557,get4 s39557 0) p39557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39557 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R Z7081 u64 64),(R u1 Z8 1)⟩,⟨Z710,(R Z4326 u91 91),Z710,Z710⟩,⟨(R (R Z1548 u86 86) u96 96),Z5207,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u78 Z2394 78),Z6006,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u68 Z173 68),Z3579,(R Z7286 u64 64),(R u68 Z173 68)⟩,⟨Z917,Z4604,Z917,Z917⟩,⟨Z1771,Z5354,Z1771,Z1771⟩,⟨Z2668,Z6298,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z367 68),Z3860,(R Z7485 u64 64),(R u68 Z367 68)⟩,⟨Z1143,(R Z4952 u91 91),Z1143,Z1143⟩,⟨Z1952,(R Z5494 u91 91),Z1952,Z1952⟩,⟨(R u117 Z2846 117),(R Z6566 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4158 u86 86),Z7688,(R u68 Z577 68)⟩,⟨Z1335,(R Z5076 u86 86),Z1335,Z1335⟩,⟨(R u106 Z2173 106),Z5707,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3003 57),(R Z6847 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,(R Z7144 u64 64),(R u65 Z26 65)⟩,⟨Z732,(R Z4367 u91 91),Z732,Z732⟩,⟨Z1569,(R Z5232 u124 124),Z1569,Z1569⟩,⟨(R u47 Z2417 47),Z6070,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u65 Z214 65),Z3639,Z7363,(R u65 Z214 65)⟩,⟨(R u4 Z973 4),Z4686,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5391,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6366,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R Z7538 u64 64),(R u65 Z415 65)⟩,⟨Z1174,(R Z4976 u124 124),Z1174,Z1174⟩,⟨Z1976,Z5530,Z1976,Z1976⟩,⟨(R u120 Z2906 120),Z6630,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4194 u91 91),Z7725,(R Z624 u14 14)⟩,⟨(R u32 Z1395 32),(R (R Z5101 u86 86) u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2196 47),(R Z5750 u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3075 u64 64),Z6909,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3491,Z7196,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z766 32),(R Z4412 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1612 32),(R Z5282 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6146,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z296,Z3737,Z7428,Z296⟩,⟨(R u68 Z1012 68),Z4732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z5423 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6430,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4074,(R Z7604 u64 64),(R u106 Z476 106)⟩,⟨(R u120 Z1218 120),Z5010,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2027 u111 111),(R Z5563 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6710 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z645,(R Z4244 u124 124),(R Z7765 u64 64),Z645⟩,⟨Z1469,(R Z5139 u86 86),Z1469,Z1469⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨Z3183,Z6942,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3540,Z7238,(R u4 Z156 4)⟩,⟨Z859,Z4520,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5313 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6218,Z2610,Z2610⟩⟩,⟨⟨Z332,Z3803,Z7455,Z332⟩,⟨(R Z1070 u86 86),Z4925,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1913 117),(R Z5458 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),Z6498,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z541,Z4118,(R Z7651 u64 64),Z541⟩,⟨Z1288,Z5046,Z1288,Z1288⟩,⟨(R u57 Z2097 57),Z5672,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z6781,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4291,(R Z7836 u64 64),(R u78 Z694 78)⟩,⟨Z1499,(R Z5171 u86 86),Z1499,Z1499⟩,⟨(R Z2345 u111 111),Z5868,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3263 u111 111),Z7005,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,Z7108,(R u1 Z13 1)⟩,⟨(R u47 Z714 47),(R Z4338 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u32 Z1556 32),(R Z5214 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z6026 u64 64),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3593,Z7294,(R u1 Z180 1)⟩,⟨Z938,Z4620,Z938,Z938⟩,⟨Z1788,Z5361,Z1788,Z1788⟩,⟨Z2681,Z6314,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z377 68),Z3866,Z7502,(R u68 Z377 68)⟩,⟨Z1153,(R Z4958 u91 91),Z1153,Z1153⟩,⟨Z1961,(R (R Z5500 u91 91) u124 124),Z1961,Z1961⟩,⟨(R u120 Z2891 120),Z6578,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4168 u86 86),(R Z7696 u64 64),(R u68 Z586 68)⟩,⟨Z1339,(R Z5082 u86 86),Z1339,Z1339⟩,⟨(R u106 Z2178 106),Z5723,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3013 57),(R Z6880 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,Z7173,(R u65 Z30 65)⟩,⟨Z737,Z4378,Z737,Z737⟩,⟨Z1593,Z5250,Z1593,Z1593⟩,⟨(R u47 Z2421 47),Z6086,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨Z228,Z3645,(R Z7391 u64 64),Z228⟩,⟨(R u4 Z982 4),(R Z4698 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5396,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6382,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3966,Z7573,(R u65 Z428 65)⟩,⟨Z1178,Z4993,Z1178,Z1178⟩,⟨(R u47 Z1986 47),Z5537,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2910 120),(R Z6650 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u78 Z629 78),Z4200,Z7737,(R u78 Z629 78)⟩,⟨Z1410,(R Z5107 u86 86),Z1410,Z1410⟩,⟨(R u47 Z2207 47),(R Z5793 u124 124),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6915,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,(R Z7201 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z785 78),Z4419,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1620 32),(R Z5289 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z304,Z3775,Z7434,Z304⟩,⟨Z1018,(R Z4909 u86 86),Z1018,Z1018⟩,⟨(R u68 Z1863 68),(R Z5429 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z6450,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4088,(R Z7632 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u57 Z1242 57),Z5024,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2032 48),Z5575,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2935 121),Z6721,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4252,Z7782,(R u78 Z681 78)⟩,⟨Z1473,(R Z5146 u86 86),Z1473,Z1473⟩,⟨(R u106 Z2270 106),(R Z5829 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3205,(R Z6958 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,Z7244,(R u68 Z161 68)⟩,⟨Z879,Z4536,Z879,Z879⟩,⟨Z1724,(R Z5321 u91 91),Z1724,Z1724⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3809,Z7461,(R u4 Z339 4)⟩,⟨Z1090,Z4935,Z1090,Z1090⟩,⟨Z1924,(R Z5463 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6517,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R Z4126 u86 86),Z7660,Z546⟩,⟨Z1305,Z5056,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5679,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),Z6795,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4304 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1504 32),(R Z5182 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u48 Z2350 48),Z5958,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R Z7026 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7124,(R u1 Z17 1)⟩,⟨(R u47 Z718 47),(R Z4350 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u32 Z1560 32),(R Z5220 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6038,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩⟩,⟨⟨(R u1 Z188 1),Z3614,Z7309,(R u1 Z188 1)⟩,⟨Z944,Z4642,Z944,Z944⟩,⟨Z1802,Z5368,Z1802,Z1802⟩,⟨(R u120 Z2699 120),Z6330,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,Z7513,(R u1 Z389 1)⟩,⟨Z1160,(R Z4964 u91 91),Z1160,Z1160⟩,⟨Z1968,(R (R Z5507 u91 91) u124 124),Z1968,Z1968⟩,⟨(R u120 Z2897 120),(R Z6598 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4180 u86 86) u124 124),Z7706,(R u68 Z592 68)⟩,⟨Z1349,(R (R Z5088 u86 86) u91 91),Z1349,Z1349⟩,⟨(R u106 Z2184 106),(R Z5729 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3037 121),Z6896,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R Z7187 u64 64),(R u65 Z34 65)⟩,⟨Z745,Z4390,Z745,Z745⟩,⟨(R (R Z1600 u91 91) u96 96),Z5259,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6110,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨Z251,Z3675,Z7412,Z251⟩,⟨(R u4 Z989 4),Z4708,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5409 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z440,Z4056,Z7581,Z440⟩,⟨Z1182,(R Z4999 u124 124),Z1182,Z1182⟩,⟨Z2007,Z5551,Z2007,Z2007⟩,⟨(R u57 Z2917 57),(R Z6670 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4218,(R Z7747 u64 64),(R u78 Z634 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5113 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6923,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3506,Z7216,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u1 Z814 1),Z4484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5300 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2581,Z6178,Z2581,Z2581⟩⟩,⟨⟨Z317,Z3784,Z7439,Z317⟩,⟨(R u53 Z1038 53),(R Z4915 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R Z5446 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z6470,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z512,Z4098,Z7638,Z512⟩,⟨(R u57 Z1253 57),Z5030,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2059 120),Z5580,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2939 121),Z6740,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4266,(R Z7793 u64 64),(R u78 Z686 78)⟩,⟨Z1478,(R Z5160 u86 86),Z1478,Z1478⟩,⟨(R u47 Z2299 47),Z5837,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3211,Z6972,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3564,Z7250,(R u68 Z165 68)⟩,⟨Z888,Z4546,Z888,Z888⟩,⟨(R Z1738 u42 42),(R Z5326 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,Z6258,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z346 4),Z3835,Z7472,(R u4 Z346 4)⟩,⟨Z1100,Z4941,Z1100,Z1100⟩,⟨Z1937,(R (R Z5478 u91 91) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R Z6530 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4134 u86 86),Z7671,(R u4 Z555 4)⟩,⟨Z1313,(R Z5064 u86 86),Z1313,Z1313⟩,⟨(R u121 Z2121 121),Z5685,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),Z6821,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4310,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1511 32),(R (R Z5190 u86 86) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u106 Z2379 106),Z5974,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3331,Z7048,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,Z7132,(R u65 Z22 65)⟩,⟨Z722,(R Z4362 u91 91),Z722,Z722⟩,⟨Z1564,Z5226,Z1564,Z1564⟩,⟨(R u47 Z2413 47),Z6054,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3620,Z7344,(R u65 Z207 65)⟩,⟨(R Z967 u91 91),Z4674,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,Z5382,Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6350,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,Z7518,(R u1 Z398 1)⟩,⟨Z1166,Z4970,Z1166,Z1166⟩,⟨Z1972,Z5524,Z1972,Z1972⟩,⟨(R u120 Z2902 120),Z6610,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4186 u86 86),Z7718,(R Z620 u14 14)⟩,⟨Z1365,(R (R Z5094 u86 86) u91 91),Z1365,Z1365⟩,⟨(R u106 Z2188 106),(R Z5740 u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3066,Z6905,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,Z7191,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z755 u111 111),Z4400,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1607 32),Z5267,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2467 48),Z6126,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z277 u86 86),Z3690,Z7423,(R Z277 u86 86)⟩,⟨(R u68 Z1004 68),(R Z4728 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5417,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6414,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4062 u91 91),Z7588,(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1193 32),Z5004,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2022,Z5557,Z2022,Z2022⟩,⟨(R u57 Z2925 57),Z6694,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z639,Z4230,Z7755,Z639⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5132 u86 86),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2238 u111 111),Z5810,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3179 u64 64),Z6936,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R Z7226 u64 64),(R u4 Z152 4)⟩,⟨(R u65 Z845 65),Z4508,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6202,Z2602,Z2602⟩⟩,⟨⟨Z327,Z3792,Z7447,Z327⟩,⟨(R u117 Z1064 117),(R Z4920 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5452 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6490 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z518,Z4113,Z7644,Z518⟩,⟨(R u121 Z1271 121),Z5035,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),Z5654,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2943 121),Z6754,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4280,Z7825,(R u78 Z690 78)⟩,⟨Z1495,(R Z5166 u86 86),Z1495,Z1495⟩,⟨Z2330,(R Z5861 u124 124),Z2330,Z2330⟩,⟨(R Z3258 u111 111),Z6987,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3572,Z7260,(R u68 Z169 68)⟩,⟨(R Z913 u86 86),Z4590,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 Z1752 106),Z5335,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,Z6278,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z353 4),Z3841,Z7477,(R u4 Z353 4)⟩,⟨Z1134,Z4947,Z1134,Z1134⟩,⟨Z1946,(R Z5483 u91 91),Z1946,Z1946⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6546,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4144 u86 86),Z7680,(R u4 Z563 4)⟩,⟨Z1325,(R Z5071 u86 86),Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z5697,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,Z6833,Z2999,Z2999⟩⟩,⟨⟨Z706,(R Z4315 u91 91),Z706,Z706⟩,⟨(R u78 Z1532 78),Z5199,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2384 78),Z5990,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3351,Z7071,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7084,(R u1 Z9 1)⟩,⟨Z711,(R Z4328 u91 91),Z711,Z711⟩,⟨Z1553,(R Z5208 u91 91),Z1553,Z1553⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6010,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3581,(R Z7289 u64 64),(R u68 Z174 68)⟩,⟨Z926,(R Z4612 u124 124),Z926,Z926⟩,⟨Z1777,Z5355,Z1777,Z1777⟩,⟨Z2674,Z6302,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R Z7488 u64 64),(R u68 Z371 68)⟩,⟨Z1146,(R Z4954 u91 91),Z1146,Z1146⟩,⟨Z1954,(R (R Z5496 u91 91) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2847 117),(R Z6568 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4159 u86 86),Z7691,(R u68 Z580 68)⟩,⟨Z1336,(R Z5077 u86 86),Z1336,Z1336⟩,⟨(R u106 Z2174 106),Z5717,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3010 57),Z6852,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7151 u64 64),(R u65 Z27 65)⟩,⟨Z733,(R Z4368 u91 91),Z733,Z733⟩,⟨Z1570,Z5233,Z1570,Z1570⟩,⟨(R u47 Z2418 47),Z6074,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3641,Z7365,(R u65 Z218 65)⟩,⟨(R u4 Z976 4),Z4690,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5392,Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6370,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R Z7563 u64 64),(R u65 Z418 65)⟩,⟨Z1175,Z4977,Z1175,Z1175⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R u120 Z2907 120),Z6634,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4195 u91 91),(R Z7726 u64 64),(R u78 Z626 78)⟩,⟨Z1398,(R Z5103 u86 86),Z1398,Z1398⟩,⟨Z2198,(R Z5751 u124 124),Z2198,Z2198⟩,⟨(R Z3077 u64 64),Z6910,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3493,Z7197,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4414,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u32 Z1614 32),Z5283,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6150,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z301,Z3739,Z7429,Z301⟩,⟨(R u68 Z1013 68),(R Z4905 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5425 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6434,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4078,(R Z7617 u64 64),(R u78 Z478 78)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5011,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2028 u111 111),Z5564,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2932 121),Z6714,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z651,Z4246,(R Z7768 u64 64),Z651⟩,⟨Z1470,(R Z5140 u86 86),Z1470,Z1470⟩,⟨(R u48 Z2248 48),(R Z5825 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3196,Z6944,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3543,Z7239,(R u4 Z157 4)⟩,⟨Z864,Z4522,Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5316 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6226,Z2611,Z2611⟩⟩,⟨⟨Z333,Z3805,Z7456,Z333⟩,⟨Z1082,Z4928,Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R Z5459 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),Z6502,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4120,Z7655,(R Z543 u91 91)⟩,⟨Z1299,(R Z5048 u124 124),Z1299,Z1299⟩,⟨(R u57 Z2099 57),Z5674,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2948 57),Z6782,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4294,(R Z7839 u64 64),(R u78 Z695 78)⟩,⟨Z1500,(R Z5178 u86 86),Z1500,Z1500⟩,⟨Z2346,(R Z5872 u124 124),Z2346,Z2346⟩,⟨(R u120 Z3292 120),(R Z7008 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,Z7113,(R u1 Z14 1)⟩,⟨(R u47 Z715 47),(R Z4339 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u32 Z1557 32),(R Z5216 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z6028 u64 64),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3594,Z7296,(R u1 Z181 1)⟩,⟨Z940,Z4630,Z940,Z940⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨(R Z2689 u56 56),Z6318,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z378 68),Z3868,Z7503,(R u68 Z378 68)⟩,⟨Z1154,(R Z4960 u91 91),Z1154,Z1154⟩,⟨Z1963,(R Z5501 u91 91),Z1963,Z1963⟩,⟨(R u120 Z2893 120),Z6582,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4170 u86 86),Z7700,(R u68 Z587 68)⟩,⟨Z1340,(R (R Z5085 u86 86) u124 124),Z1340,Z1340⟩,⟨(R u106 Z2179 106),Z5724,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3014 57),Z6884,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7177,(R u65 Z31 65)⟩,⟨Z739,Z4380,Z739,Z739⟩,⟨Z1594,(R Z5255 u124 124),Z1594,Z1594⟩,⟨(R u48 (R u47 Z2455 47) 48),Z6094,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩⟩,⟨⟨Z244,Z3647,(R Z7394 u64 64),Z244⟩,⟨(R u4 Z984 4),(R Z4700 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z5405 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6386,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3970,(R Z7577 u64 64),(R u65 Z430 65)⟩,⟨Z1179,Z4994,Z1179,Z1179⟩,⟨(R u47 Z1995 47),(R Z5539 u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2911 120),Z6654,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u78 Z631 78),Z4206,(R Z7740 u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1412 32),(R Z5109 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2217,Z5794,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,Z7204,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z786 78),Z4420,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1623 32),Z5290,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6168 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z306,Z3776,Z7435,Z306⟩,⟨Z1023,(R Z4910 u86 86),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5430 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6454,Z2753,Z2753⟩⟩,⟨⟨Z493,Z4090,Z7633,Z493⟩,⟨(R u57 Z1245 57),(R Z5026 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2041 48),Z5576,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2936 121),(R Z6730 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4254 u91 91),(R Z7786 u64 64),(R u78 Z682 78)⟩,⟨Z1474,(R Z5147 u86 86),Z1474,Z1474⟩,⟨(R u106 Z2272 106),Z5830,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3206,Z6961,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,(R Z7247 u64 64),(R u68 Z162 68)⟩,⟨Z882,(R Z4542 u124 124),Z882,Z882⟩,⟨(R Z1734 u42 42),(R Z5322 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z6246,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3823,Z7462,(R u4 Z340 4)⟩,⟨Z1093,Z4936,Z1093,Z1093⟩,⟨Z1931,(R Z5473 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z6518,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4128 u86 86),Z7663,(R u4 Z548 4)⟩,⟨Z1310,(R Z5057 u86 86),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5681,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z6805 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4306,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1505,(R (R Z5184 u86 86) u124 124),Z1505,Z1505⟩,⟨(R u48 Z2351 48),Z5962,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,(R Z7030 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R Z7127 u64 64),(R u1 Z18 1)⟩,⟨Z719,(R Z4352 u91 91),Z719,Z719⟩,⟨(R u32 Z1561 32),(R Z5221 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 (R u47 Z2410 47) 48),Z6042,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3615,Z7332,(R u1 Z192 1)⟩,⟨Z956,Z4644,Z956,Z956⟩,⟨Z1803,(R Z5370 u124 124),Z1803,Z1803⟩,⟨(R u120 Z2704 120),Z6334,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3876,Z7515,(R u1 Z392 1)⟩,⟨Z1161,(R Z4965 u91 91),Z1161,Z1161⟩,⟨Z1969,(R Z5508 u91 91),Z1969,Z1969⟩,⟨(R u120 Z2899 120),(R Z6600 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z599,(R Z4182 u86 86),Z7708,Z599⟩,⟨Z1358,(R (R Z5090 u86 86) u91 91),Z1358,Z1358⟩,⟨(R u106 Z2185 106),Z5730,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3039 121),(R Z6900 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨Z35,Z3430,Z7188,Z35⟩,⟨Z748,Z4391,Z748,Z748⟩,⟨(R (R Z1601 u91 91) u96 96),Z5260,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6114,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3677,Z7414,(R Z253 u14 14)⟩,⟨(R u4 Z990 4),(R Z4722 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5411,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4057,Z7583,(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1184 32),Z5000,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2010,Z5553,Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z6674,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4220,Z7749,(R u78 Z635 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5114 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2225,Z5806,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,Z7217,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z823 1),Z4490,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5301,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2582,Z6182,Z2582,Z2582⟩⟩,⟨⟨Z321,Z3786,Z7440,Z321⟩,⟨(R u53 Z1041 53),(R Z4916 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R Z5448 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z6474,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z514,Z4099,Z7639,Z514⟩,⟨(R u57 Z1254 57),Z5031,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2060,(R Z5584 u124 124),Z2060,Z2060⟩,⟨(R u121 Z2940 121),Z6743,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4268,(R Z7796 u64 64),(R u78 Z687 78)⟩,⟨Z1484,(R (R Z5162 u86 86) u124 124),Z1484,Z1484⟩,⟨Z2302,Z5855,Z2302,Z2302⟩,⟨(R Z3233 u64 64),(R Z6981 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,Z7252,(R u68 Z166 68)⟩,⟨Z894,Z4548,Z894,Z894⟩,⟨(R u106 Z1743 106),Z5328,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,Z6262,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3837,(R Z7473 u64 64),(R u4 Z347 4)⟩,⟨Z1101,Z4943,Z1101,Z1101⟩,⟨Z1939,(R Z5479 u91 91),Z1939,Z1939⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6534,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4135 u86 86),(R Z7672 u64 64),(R u4 Z557 4)⟩,⟨Z1315,(R Z5065 u86 86),Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z5686,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6828 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4311,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1513 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2380 106),Z5978,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3337,Z7053,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,Z7135,(R u65 Z23 65)⟩,⟨(R u47 Z723 47),(R Z4364 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1565,Z5227,Z1565,Z1565⟩,⟨(R u47 Z2414 47),Z6058,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u65 Z208 65),Z3632,Z7349,(R u65 Z208 65)⟩,⟨(R Z968 u91 91),Z4676,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,(R Z5387 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z6354,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3880,(R Z7521 u64 64),(R u1 Z401 1)⟩,⟨Z1167,Z4971,Z1167,Z1167⟩,⟨Z1973,Z5526,Z1973,Z1973⟩,⟨(R u120 Z2903 120),Z6614,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4187 u86 86),Z7719,(R Z621 u14 14)⟩,⟨Z1366,(R (R Z5096 u86 86) u91 91),Z1366,Z1366⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z3072,Z6906,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3446,Z7192,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z756 u111 111),Z4402,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1608 32),Z5277,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2469 48),Z6130,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z281,Z3696,Z7424,Z281⟩,⟨(R u68 Z1006 68),Z4729,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z5419 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6418,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4064 u91 91),(R Z7596 u64 64),(R u106 Z470 106)⟩,⟨(R u32 Z1196 32),Z5006,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2024 u111 111),Z5558,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2927 57),(R Z6697 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z640,Z4234,(R Z7758 u64 64),Z640⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5135 u86 86) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2239,(R Z5814 u124 124),Z2239,Z2239⟩,⟨(R Z3180 u64 64),Z6938,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,Z7227,(R u4 Z153 4)⟩,⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R Z5310 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2607,Z6206,Z2607,Z2607⟩⟩,⟨⟨Z328,Z3794,Z7448,Z328⟩,⟨(R u117 Z1065 117),Z4921,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5453 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6492 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z526,Z4114,Z7646,Z526⟩,⟨(R u121 Z1279 121),Z5042,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),Z5655,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2944 121),(R Z6763 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4282,(R Z7826 u64 64),(R u78 Z691 78)⟩,⟨Z1496,(R Z5167 u86 86),Z1496,Z1496⟩,⟨Z2339,Z5862,Z2339,Z2339⟩,⟨Z3259,Z6988,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3574,Z7261,(R u68 Z170 68)⟩,⟨Z914,Z4592,Z914,Z914⟩,⟨(R u106 Z1755 106),(R Z5337 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,(R Z6290 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R Z7478 u64 64),(R u68 Z361 68)⟩,⟨Z1135,(R Z4949 u124 124),Z1135,Z1135⟩,⟨Z1948,(R (R Z5485 u91 91) u124 124),Z1948,Z1948⟩,⟨(R u117 Z2843 117),Z6550,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4146 u86 86),(R Z7681 u64 64),(R u4 Z564 4)⟩,⟨Z1326,(R Z5072 u86 86),Z1326,Z1326⟩,⟨(R u106 Z2163 106),Z5700,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3000 57),Z6834,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z707,(R Z4316 u91 91),Z707,Z707⟩,⟨Z1533,Z5200,Z1533,Z1533⟩,⟨(R u106 Z2391 106),Z5994,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3372,Z7085,(R u1 Z11 1)⟩,⟨(R u47 Z712 47),(R Z4336 u91 91),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u32 Z1554 32),(R Z5210 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6014,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩⟩,⟨⟨Z175,Z3589,(R Z7292 u64 64),Z175⟩,⟨Z932,Z4614,Z932,Z932⟩,⟨Z1782,Z5357,Z1782,Z1782⟩,⟨Z2675,Z6306,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z372 68),Z3862,Z7490,(R u68 Z372 68)⟩,⟨Z1150,(R Z4955 u91 91),Z1150,Z1150⟩,⟨Z1957,(R Z5497 u91 91),Z1957,Z1957⟩,⟨(R u117 Z2848 117),Z6570,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4160 u86 86),Z7692,(R u68 Z581 68)⟩,⟨Z1337,(R Z5079 u86 86),Z1337,Z1337⟩,⟨(R u106 Z2175 106),Z5719,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3011 57),(R Z6855 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7166 u64 64),(R u65 Z28 65)⟩,⟨Z734,Z4374,Z734,Z734⟩,⟨Z1571,Z5234,Z1571,Z1571⟩,⟨(R u47 Z2419 47),Z6078,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u65 Z219 65),Z3642,Z7366,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),Z4691,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5394 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6374,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,Z7567,(R u65 Z424 65)⟩,⟨Z1176,Z4978,Z1176,Z1176⟩,⟨(R u47 Z1982 47),Z5533,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2908 120),Z6638,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4196 u91 91),Z7728,(R u78 Z627 78)⟩,⟨(R u32 Z1401 32),(R Z5104 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u47 Z2202 47),Z5752,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R Z3078 u64 64),Z6912,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7198,Z88⟩,⟨(R u48 (R u32 Z777 32) 48),Z4416,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u32 Z1617 32),Z5284,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6154,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z302,Z3756,Z7430,Z302⟩,⟨(R u68 Z1015 68),(R (R Z4906 u86 86) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z5426 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4080,Z7625,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1235,Z5021,Z1235,Z1235⟩,⟨(R Z2029 u111 111),Z5565,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2933 121),Z6716,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4248,Z7778,(R u78 Z679 78)⟩,⟨Z1471,(R Z5142 u86 86),Z1471,Z1471⟩,⟨(R u48 Z2259 48),Z5826,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3198,(R Z6945 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,Z7241,(R u4 Z158 4)⟩,⟨Z873,Z4524,Z873,Z873⟩,⟨Z1706,(R Z5318 u91 91),Z1706,Z1706⟩,⟨Z2613,Z6234,Z2613,Z2613⟩⟩,⟨⟨Z334,Z3806,Z7457,Z334⟩,⟨Z1087,Z4931,Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R (R Z5461 u91 91) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z6506,Z2806,Z2806⟩⟩,⟨⟨(R Z544 u91 91),(R Z4122 u86 86),Z7656,(R Z544 u91 91)⟩,⟨Z1300,(R Z5054 u124 124),Z1300,Z1300⟩,⟨(R u57 Z2100 57),(R Z5677 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),Z6789,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4296,(R Z7845 u64 64),(R u78 Z696 78)⟩,⟨(R u32 Z1501 32),(R (R Z5180 u86 86) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2347 u111 111),Z5895,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7021 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R Z7117 u64 64),(R u1 Z15 1)⟩,⟨Z716,(R Z4340 u91 91),Z716,Z716⟩,⟨(R u32 Z1558 32),(R Z5217 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6030,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩⟩,⟨⟨(R u1 Z182 1),Z3596,Z7298,(R u1 Z182 1)⟩,⟨Z941,Z4632,Z941,Z941⟩,⟨Z1790,Z5364,Z1790,Z1790⟩,⟨(R u120 Z2693 120),Z6322,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3873,Z7504,(R u68 Z379 68)⟩,⟨Z1156,(R Z4961 u91 91),Z1156,Z1156⟩,⟨Z1965,(R Z5502 u91 91),Z1965,Z1965⟩,⟨(R u120 Z2895 120),Z6586,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4172 u86 86),Z7701,(R u68 Z589 68)⟩,⟨Z1346,(R Z5086 u86 86),Z1346,Z1346⟩,⟨(R u106 Z2180 106),Z5726,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3015 57),Z6886,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,Z7179,(R u65 Z32 65)⟩,⟨Z742,Z4388,Z742,Z742⟩,⟨Z1595,Z5256,Z1595,Z1595⟩,⟨(R u48 (R u47 Z2456 47) 48),(R Z6098 u64 64),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3649,Z7400,(R Z249 u14 14)⟩,⟨(R u4 Z986 4),Z4704,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5406,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4051 u86 86),Z7578,(R u65 Z431 65)⟩,⟨Z1180,Z4996,Z1180,Z1180⟩,⟨Z2000,Z5540,Z2000,Z2000⟩,⟨(R u57 Z2914 57),Z6658,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4208,Z7743,(R u78 Z632 78)⟩,⟨(R u32 Z1413 32),(R Z5110 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2219,Z5795,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6917,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,Z7205,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z4470,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5291,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2560,Z6170,Z2560,Z2560⟩⟩,⟨⟨Z307,Z3778,Z7436,Z307⟩,⟨(R u53 Z1027 53),(R Z4912 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R Z5443 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6458,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z499,Z4092,Z7634,Z499⟩,⟨(R u57 Z1248 57),Z5027,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2045 48),(R Z5578 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2937 121),Z6734,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4256 u91 91),Z7787,(R u78 Z684 78)⟩,⟨Z1475,(R Z5157 u86 86),Z1475,Z1475⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5835 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3207,(R Z6970 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,Z7248,(R u68 Z163 68)⟩,⟨Z885,(R Z4543 u124 124),Z885,Z885⟩,⟨Z1735,(R (R Z5324 u91 91) u124 124),Z1735,Z1735⟩,⟨Z2635,Z6250,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3830,Z7466,(R u4 Z341 4)⟩,⟨Z1095,(R Z4937 u91 91),Z1095,Z1095⟩,⟨Z1933,(R Z5475 u91 91),Z1933,Z1933⟩,⟨(R u53 Z2820 53),Z6526,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4130 u86 86) u91 91),Z7665,(R u4 Z551 4)⟩,⟨Z1311,(R (R Z5058 u86 86) u91 91),Z1311,Z1311⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5682,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2977 121),(R Z6817 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4308,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1507,(R Z5185 u86 86),Z1507,Z1507⟩,⟨Z2356,Z5966,Z2356,Z2356⟩,⟨Z3325,(R Z7033 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,Z7129,(R u65 Z20 65)⟩,⟨(R u47 Z720 47),(R (R Z4358 u91 91) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u32 Z1562 32),Z5223,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6046,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3616,(R Z7342 u64 64),(R u65 Z202 65)⟩,⟨(R Z964 u91 91),Z4646,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,Z5371,Z1805,Z1805⟩,⟨(R u120 Z2705 120),Z6342,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3877,Z7516,(R u1 Z395 1)⟩,⟨Z1163,Z4967,Z1163,Z1163⟩,⟨Z1970,Z5521,Z1970,Z1970⟩,⟨(R u120 Z2900 120),Z6602,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z615,(R Z4184 u86 86),Z7713,Z615⟩,⟨Z1363,(R (R Z5091 u86 86) u91 91),Z1363,Z1363⟩,⟨(R u106 Z2186 106),Z5731,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6901,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3441,Z7189,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z753 u111 111),Z4392,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5263,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6118,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3684,Z7421,(R Z254 u14 14)⟩,⟨(R u68 Z999 68),(R Z4724 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5415 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6407,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4058,Z7584,(R Z464 u42 42)⟩,⟨(R u32 Z1187 32),Z5001,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2013,Z5554,Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z6682,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z637,Z4222,(R Z7753 u64 64),Z637⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5129 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2236 u111 111),(R Z5808 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6934,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3528,Z7218,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z840 65),(R Z4502 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5302,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2585,Z6186,Z2585,Z2585⟩⟩,⟨⟨Z322,Z3787,(R Z7443 u64 64),Z322⟩,⟨(R u53 Z1043 53),(R (R Z4918 u86 86) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z5449 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),Z6478,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,(R Z4110 u124 124),(R Z7642 u64 64),Z515⟩,⟨(R u121 Z1268 121),(R Z5033 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2062 120),(R Z5585 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2941 121),(R Z6747 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4270,(R Z7814 u64 64),(R u78 Z688 78)⟩,⟨Z1485,(R Z5163 u86 86),Z1485,Z1485⟩,⟨(R u47 Z2308 47),Z5856,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3242,Z6982,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,Z7255,(R u68 Z167 68)⟩,⟨Z899,Z4550,Z899,Z899⟩,⟨(R u106 Z1746 106),Z5329,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z6266,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z351 4),Z3839,Z7474,(R u4 Z351 4)⟩,⟨Z1129,Z4944,Z1129,Z1129⟩,⟨Z1942,(R Z5480 u91 91),Z1942,Z1942⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6538,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4136 u86 86),(R Z7677 u64 64),(R u4 Z560 4)⟩,⟨Z1316,(R Z5067 u86 86),Z1316,Z1316⟩,⟨(R u121 Z2125 121),(R Z5695 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z6829,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4312,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1515 32),(R Z5192 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5982,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z7136 u64 64),(R u65 Z24 65)⟩,⟨(R u47 Z724 47),(R Z4365 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1566,Z5229,Z1566,Z1566⟩,⟨(R u47 Z2415 47),Z6062,(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3633,(R Z7352 u64 64),(R u65 Z212 65)⟩,⟨(R Z969 u91 91),(R Z4682 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨(R u53 Z2723 53),Z6358,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3881,Z7525,(R u1 Z402 1)⟩,⟨Z1169,Z4973,Z1169,Z1169⟩,⟨Z1974,Z5527,Z1974,Z1974⟩,⟨(R u120 Z2904 120),Z6622,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4188 u86 86),(R Z7722 u64 64),(R Z622 u14 14)⟩,⟨Z1367,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1367,Z1367⟩,⟨Z2193,Z5742,Z2193,Z2193⟩,⟨(R Z3073 u64 64),Z6907,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3488,Z7193,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z757 u111 111),Z4404,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1609 32),Z5279,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u48 Z2472 48),Z6138,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z289,Z3733,Z7425,Z289⟩,⟨(R u68 Z1008 68),Z4730,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5420 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6422,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4066,Z7600,(R u78 Z472 78)⟩,⟨(R Z1205 u56 56),Z5007,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2025 u111 111),Z5560,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2928 57),(R Z6698 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z641,Z4236,Z7759,Z641⟩,⟨Z1447,(R Z5136 u86 86),Z1447,Z1447⟩,⟨(R Z2240 u111 111),(R Z5815 u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3181 u64 64),Z6940,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3538,Z7228,(R u4 Z154 4)⟩,⟨(R u65 Z851 65),Z4512,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5311 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6210,Z2608,Z2608⟩⟩,⟨⟨Z329,Z3799,Z7449,Z329⟩,⟨(R u117 Z1067 117),(R Z4922 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z5455 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6493,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z532,Z4115,Z7647,Z532⟩,⟨(R u121 Z1280 121),(R Z5044 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z5660 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z6767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4284,(R Z7829 u64 64),(R u78 Z692 78)⟩,⟨Z1497,(R (R Z5169 u86 86) u124 124),Z1497,Z1497⟩,⟨(R Z2342 u111 111),(R Z5866 u124 124),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3260 u111 111),(R Z6991 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3575,(R Z7264 u64 64),(R u68 Z171 68)⟩,⟨(R Z915 u86 86),Z4598,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1761,Z5338,Z1761,Z1761⟩,⟨Z2665,(R Z6292 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z365 68),Z3858,Z7479,(R u68 Z365 68)⟩,⟨Z1136,Z4950,Z1136,Z1136⟩,⟨Z1949,(R Z5486 u91 91),Z1949,Z1949⟩,⟨(R u117 Z2844 117),Z6554,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4154 u86 86),(R Z7684 u64 64),(R u4 Z566 4)⟩,⟨Z1328,(R (R Z5073 u86 86) u91 91),Z1328,Z1328⟩,⟨(R u106 Z2166 106),(R Z5705 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3001 57),Z6835,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z708,(R Z4322 u91 91),Z708,Z708⟩,⟨(R u78 Z1536 78),(R Z5205 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5998,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R Z7094 u64 64),(R u1 Z12 1)⟩,⟨Z713,(R Z4337 u91 91),Z713,Z713⟩,⟨(R u32 Z1555 32),(R Z5213 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6022,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3591,Z7293,(R u1 Z176 1)⟩,⟨Z935,Z4616,Z935,Z935⟩,⟨Z1787,(R Z5360 u124 124),Z1787,Z1787⟩,⟨Z2680,Z6310,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z373 68),Z3864,Z7501,(R u68 Z373 68)⟩,⟨Z1151,(R Z4957 u91 91),Z1151,Z1151⟩,⟨Z1959,(R Z5498 u91 91),Z1959,Z1959⟩,⟨(R u120 Z2890 120),Z6574,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4166 u86 86),Z7693,(R u68 Z583 68)⟩,⟨Z1338,(R Z5080 u86 86),Z1338,Z1338⟩,⟨(R u106 Z2177 106),(R Z5722 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3012 57),(R Z6877 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R Z7169 u64 64),(R u65 Z29 65)⟩,⟨Z736,Z4376,Z736,Z736⟩,⟨Z1573,Z5249,Z1573,Z1573⟩,⟨(R u47 Z2420 47),Z6082,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨Z225,Z3644,(R Z7369 u64 64),Z225⟩,⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5395,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6378,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3903 u86 86),Z7568,(R u65 Z427 65)⟩,⟨Z1177,Z4991,Z1177,Z1177⟩,⟨Z1984,Z5534,Z1984,Z1984⟩,⟨(R u120 Z2909 120),Z6646,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u78 Z628 78),Z4198,(R Z7729 u64 64),(R u78 Z628 78)⟩,⟨(R u32 Z1407 32),(R Z5106 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2204,Z5790,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6913,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,Z7200,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4418,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u32 Z1618 32),Z5286,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6162,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z303,Z3762,(R Z7433 u64 64),Z303⟩,⟨(R u68 Z1016 68),(R Z4907 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z6446 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4086,(R Z7629 u64 64),(R u106 Z482 106)⟩,⟨(R u57 Z1239 57),Z5023,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z5572,Z2030,Z2030⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4250,(R Z7781 u64 64),(R u78 Z680 78)⟩,⟨Z1472,(R (R Z5145 u86 86) u124 124),Z1472,Z1472⟩,⟨(R u48 Z2261 48),Z5827,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3200,Z6948,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3546,Z7243,(R u68 Z160 68)⟩,⟨Z875,Z4530,Z875,Z875⟩,⟨Z1712,(R Z5319 u91 91),Z1712,Z1712⟩,⟨Z2620,Z6238,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z335 4),Z3808,(R Z7460 u64 64),(R u4 Z335 4)⟩,⟨Z1088,(R Z4934 u124 124),Z1088,Z1088⟩,⟨Z1919,(R Z5462 u91 91),Z1919,Z1919⟩,⟨(R u53 Z2817 53),Z6510,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4125 u86 86),(R Z7659 u64 64),(R Z545 u91 91)⟩,⟨Z1302,(R Z5055 u124 124),Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z5678,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z6792 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4302 u124 124),(R Z7851 u64 64),(R u78 Z697 78)⟩,⟨(R u32 Z1502 32),(R Z5181 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2348,Z5954,Z2348,Z2348⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,Z7123,(R u1 Z16 1)⟩,⟨Z717,(R Z4346 u91 91),Z717,Z717⟩,⟨(R u32 Z1559 32),(R (R Z5219 u91 91) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6034,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3613,(R Z7306 u64 64),(R u1 Z186 1)⟩,⟨Z942,(R Z4638 u124 124),Z942,Z942⟩,⟨Z1799,Z5365,Z1799,Z1799⟩,⟨(R u120 Z2698 120),Z6326,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z387,Z3874,(R Z7511 u64 64),Z387⟩,⟨Z1158,(R (R Z4963 u91 91) u124 124),Z1158,Z1158⟩,⟨Z1966,(R (R Z5506 u91 91) u124 124),Z1966,Z1966⟩,⟨(R u120 Z2896 120),Z6594,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4178 u86 86) u124 124),(R Z7704 u64 64),(R u68 Z590 68)⟩,⟨Z1347,(R Z5087 u86 86),Z1347,Z1347⟩,⟨(R u106 Z2183 106),Z5727,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3036 121),Z6890,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z7182,(R u65 Z33 65)⟩,⟨Z743,Z4389,Z743,Z743⟩,⟨Z1599,Z5257,Z1599,Z1599⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6106,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3651,Z7407,(R Z250 u14 14)⟩,⟨(R u4 Z987 4),Z4706,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z5407,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6398 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z436,(R Z4052 u86 86),Z7579,Z436⟩,⟨Z1181,Z4997,Z1181,Z1181⟩,⟨Z2004,Z5541,Z2004,Z2004⟩,⟨(R u57 Z2916 57),Z6666,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4210,Z7746,(R u78 Z633 78)⟩,⟨Z1418,(R (R Z5112 u86 86) u124 124),Z1418,Z1418⟩,⟨Z2223,(R Z5804 u124 124),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6921,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R Z7214 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z811,Z4482,Z811,Z811⟩,⟨(R (R u32 Z1629 32) u64 64),Z5298,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2576,Z6174,Z2576,Z2576⟩⟩,⟨⟨Z316,Z3780,Z7438,Z316⟩,⟨(R u53 Z1032 53),(R Z4913 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5445 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z6462,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z505,Z4097,Z7637,Z505⟩,⟨(R u57 Z1250 57),Z5028,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2053 u56 56),Z5579,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2938 121),Z6738,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4260,(R Z7790 u64 64),(R u78 Z685 78)⟩,⟨Z1476,(R Z5159 u86 86),Z1476,Z1476⟩,⟨Z2295,(R Z5836 u124 124),Z2295,Z2295⟩,⟨Z3209,Z6971,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3563,Z7249,(R u68 Z164 68)⟩,⟨Z887,(R Z4544 u124 124),Z887,Z887⟩,⟨(R Z1736 u42 42),(R Z5325 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z6254,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z345 4),Z3833,(R Z7467 u64 64),(R u4 Z345 4)⟩,⟨Z1098,Z4938,Z1098,Z1098⟩,⟨Z1935,(R Z5476 u91 91),Z1935,Z1935⟩,⟨(R u53 Z2821 53),(R Z6529 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4132 u86 86) u91 91),(R Z7666 u64 64),(R u4 Z554 4)⟩,⟨Z1312,(R Z5059 u86 86),Z1312,Z1312⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5684 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6819,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4309,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1509,(R Z5186 u86 86),Z1509,Z1509⟩,⟨(R u48 Z2362 48),Z5970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z7038,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,Z7131,(R u65 Z21 65)⟩,⟨(R u47 Z721 47),(R (R Z4360 u91 91) u124 124),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u32 Z1563 32),Z5224,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2412 47),Z6050,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u65 Z206 65),Z3619,Z7343,(R u65 Z206 65)⟩,⟨Z966,Z4648,Z966,Z966⟩,⟨Z1808,Z5372,Z1808,Z1808⟩,⟨(R Z2716 u124 124),(R Z6346 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3878,Z7517,(R u1 Z396 1)⟩,⟨Z1165,Z4968,Z1165,Z1165⟩,⟨Z1971,Z5523,Z1971,Z1971⟩,⟨(R u120 Z2901 120),Z6606,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z619,(R Z4185 u86 86),(R Z7717 u64 64),Z619⟩,⟨Z1364,(R (R Z5093 u86 86) u91 91),Z1364,Z1364⟩,⟨(R u106 Z2187 106),Z5738,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3062,Z6902,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3443,Z7190,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z754 u111 111),Z4398,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5266,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u48 Z2465 48),Z6122,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3689,(R Z7422 u64 64),(R u78 Z263 78)⟩,⟨(R u68 Z1002 68),(R Z4726 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5416 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6410,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4060,(R Z7587 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1190 32),Z5003,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2016,(R Z5556 u124 124),Z2016,Z2016⟩,⟨(R u57 Z2922 57),(R Z6686 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z638,Z4224,Z7754,Z638⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5130 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2237 u111 111),Z5809,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,Z6935,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3530,Z7223,(R u4 Z144 4)⟩,⟨(R u65 Z843 65),Z4506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5305,Z1659,Z1659⟩,⟨Z2599,Z6194,Z2599,Z2599⟩⟩,⟨⟨Z323,Z3789,Z7444,Z323⟩,⟨(R u117 Z1062 117),(R Z4919 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R (R Z5451 u91 91) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z6486,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z517,(R Z4112 u124 124),Z7643,Z517⟩,⟨(R u121 Z1270 121),Z5034,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2066 120),Z5586,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2942 121),Z6749,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4272,(R Z7822 u64 64),(R u78 Z689 78)⟩,⟨Z1487,(R Z5164 u86 86),Z1487,Z1487⟩,⟨Z2320,(R Z5860 u124 124),Z2320,Z2320⟩,⟨Z3244,Z6983,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3570,(R Z7256 u64 64),(R u68 Z168 68)⟩,⟨(R Z911 u86 86),Z4552,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u106 Z1749 106),Z5332,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z6270,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z352 4),Z3840,Z7475,(R u4 Z352 4)⟩,⟨Z1132,Z4946,Z1132,Z1132⟩,⟨Z1945,(R Z5482 u91 91),Z1945,Z1945⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6542,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4142 u86 86),Z7678,(R u4 Z561 4)⟩,⟨Z1317,(R (R Z5070 u86 86) u124 124),Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z5696,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6831,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z705,(R Z4314 u91 91),Z705,Z705⟩,⟨Z1518,(R Z5193 u91 91),Z1518,Z1518⟩,⟨(R u78 Z2383 78),Z5986,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3341,Z7070,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z7141,(R u65 Z25 65)⟩,⟨(R u47 Z725 47),(R Z4366 u91 91),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1568,Z5230,Z1568,Z1568⟩,⟨(R u47 Z2416 47),Z6066,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u65 Z213 65),Z3635,(R Z7361 u64 64),(R u65 Z213 65)⟩,⟨Z970,(R Z4684 u124 124),Z970,Z970⟩,⟨Z1816,Z5389,Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6362,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3882,(R Z7530 u64 64),(R u1 Z405 1)⟩,⟨Z1172,Z4974,Z1172,Z1172⟩,⟨Z1975,(R Z5529 u124 124),Z1975,Z1975⟩,⟨(R u120 Z2905 120),(R Z6626 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z623 u14 14),Z4190,Z7723,(R Z623 u14 14)⟩,⟨Z1394,(R (R Z5100 u86 86) u91 91),Z1394,Z1394⟩,⟨(R u47 Z2194 47),Z5745,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3074 u64 64),Z6908,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3489,Z7194,(R u68 (R u65 Z63 65) 68)⟩,⟨Z758,(R Z4410 u124 124),Z758,Z758⟩,⟨(R u32 Z1611 32),Z5280,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6142,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨Z290,Z3735,Z7427,Z290⟩,⟨(R u68 Z1010 68),Z4731,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5422 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6426,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4068,Z7601,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u120 Z1215 120),(R Z5009 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2026,Z5561,Z2026,Z2026⟩,⟨(R u57 Z2929 57),(R Z6700 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z644,(R Z4242 u124 124),(R Z7762 u64 64),Z644⟩,⟨Z1450,(R Z5137 u86 86),Z1450,Z1450⟩,⟨(R Z2241 u111 111),Z5816,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3182 u64 64),Z6941,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3539,(R Z7237 u64 64),(R u4 Z155 4)⟩,⟨(R u65 Z854 65),Z4518,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z6214,Z2609,Z2609⟩⟩,⟨⟨Z330,Z3801,(R Z7452 u64 64),Z330⟩,⟨(R u117 Z1069 117),Z4923,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),(R Z5456 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),Z6494,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4116,Z7648,(R Z540 u91 91)⟩,⟨(R Z1282 u91 91),Z5045,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z6778 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z693 78),Z4290,Z7833,(R u78 Z693 78)⟩,⟨Z1498,(R Z5170 u86 86),Z1498,Z1498⟩,⟨(R Z2344 u111 111),(R Z5867 u124 124),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7000 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3577,(R Z7277 u64 64),(R u68 Z172 68)⟩,⟨(R Z916 u86 86),Z4600,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2666,Z6294,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R Z7482 u64 64),(R u68 Z366 68)⟩,⟨Z1137,Z4951,Z1137,Z1137⟩,⟨Z1950,(R Z5487 u91 91),Z1950,Z1950⟩,⟨(R u117 Z2845 117),Z6562,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4157 u86 86),(R Z7687 u64 64),(R u68 Z574 68)⟩,⟨Z1331,(R Z5074 u86 86),Z1331,Z1331⟩,⟨(R u106 Z2167 106),(R Z5706 u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3002 57),(R Z6838 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4324 u91 91),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u78 Z1545 78),Z5206,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6002,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3355,Z7077,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39557 ok39557)
